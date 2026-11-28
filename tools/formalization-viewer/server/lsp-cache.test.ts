import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { CacheKeys, defaultJobs, parseArgs, generate, type LeanServerLike } from "./lsp-cache.ts";

test("closure cache keys preserve previous values and read shared imports once", () => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "lsp-key-"));
  try {
    const a = path.join(root, "A.lean"),
      b = path.join(root, "B.lean");
    fs.writeFileSync(a, "import B\n\ndef a := 1\n");
    fs.writeFileSync(b, "def b := 2\n");
    const reads: string[] = [];
    const keys = new CacheKeys(root, "pins", (file) => {
      reads.push(file);
      return fs.readFileSync(file);
    });
    // Captured from the previous implementation before memoization: changing
    // these would invalidate unchanged, expensive Lean elaboration caches.
    assert.equal(keys.key(a), "fa2eda7f8c70cfb721579297434dd0e8ba4fbb51fa3d3d397c101a8e0c4197b3");
    assert.equal(keys.key(b), "38e58732ca0657ebf71dd39d0ccbf90436e781cb4e5c31016ce54baa1e6e0588");
    assert.deepEqual(reads.sort(), [a, b]);
    fs.writeFileSync(b, "def b := 3\n");
    assert.notEqual(new CacheKeys(root, "pins").key(a), keys.key(a));
    fs.writeFileSync(b, "import A\ndef b := 3\n");
    assert.equal(new CacheKeys(root, "pins").key(a), new CacheKeys(root, "pins").key(b));
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
});

test("cache CLI rejects absent values, unknown options and invalid deadlines or jobs", () => {
  for (const option of ["--root", "--project-dir", "--out", "--elab-timeout", "--jobs"]) {
    assert.throws(() => parseArgs([option]), /requires a value/);
    assert.throws(() => parseArgs([option, "--out"]), /requires a value/);
  }
  for (const value of ["NaN", "Infinity", "0", "-1", "2junk"]) {
    assert.throws(() => parseArgs(["--elab-timeout", value]), /positive finite/);
  }
  for (const value of ["0", "-1", "1.5", "NaN", "2junk"]) {
    assert.throws(() => parseArgs(["--jobs", value]), /positive integer/);
  }
  assert.throws(() => parseArgs(["--unknown"]), /Unknown option/);
  assert.equal(parseArgs(["--elab-timeout", "1.5"]).elabTimeout, 1.5);
  assert.equal(parseArgs(["--jobs", "3"]).jobs, 3);
  assert.deepEqual(parseArgs(["--", "--literal-file.lean"]).files, ["--literal-file.lean"]);
  assert.equal(defaultJobs({}, 2, 7 * 1024 ** 3), 1);
  assert.equal(defaultJobs({}, 8, 16 * 1024 ** 3), 4);
  assert.equal(defaultJobs({}, 16, 6 * 1024 ** 3), 2);
  assert.equal(defaultJobs({ BOOKLINK_LSP_JOBS: "6" }, 2, 4 * 1024 ** 3), 6);
  assert.throws(() => defaultJobs({ BOOKLINK_LSP_JOBS: "0" }), /positive integer/);
});

test("cache generation rejects escaping targets before opening a Lean server or writing output", async () => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "cache-target-"));
  try {
    fs.mkdirSync(path.join(root, "book/lean"), { recursive: true });
    const output = path.join(root, "cache");
    await assert.rejects(generate(root, "book", output, [path.join(root, "outside.lean")]), /outside the project/);
    await assert.rejects(generate(root, "..", output, []), /top-level name/);
    await assert.rejects(generate(root, "book", output, [], NaN), /positive and finite/);
    await assert.rejects(
      generate(root, "book", output, [], 10, () => {}, { jobs: 0 }),
      /positive integer/,
    );
    assert.throws(() => parseArgs(["--project-dir", "../outside"]), /top-level project name/);
    assert.equal(fs.existsSync(output), false);
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
});

test("parallel cache generation schedules largest files first, bounds workers, and shuts down cleanly on error", async () => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "cache-parallel-"));
  try {
    const leanDir = path.join(root, "book/lean");
    const outDir = path.join(root, "out");
    fs.mkdirSync(leanDir, { recursive: true });
    fs.writeFileSync(path.join(leanDir, "Small.lean"), "def s := 1\n");
    fs.writeFileSync(path.join(leanDir, "Medium.lean"), "def m := 1\n".repeat(40));
    fs.writeFileSync(path.join(leanDir, "Large.lean"), "def l := 1\n".repeat(200));

    const startedOrder: string[] = [];
    let created = 0;
    let active = 0;
    let maxActive = 0;
    let shutdowns = 0;

    const makeMockServer = (failOn?: string): LeanServerLike => {
      created += 1;
      let nextReqId = 1;
      return {
        async initialize() {},
        async openAndElaborate(uri: string) {
          const name = path.basename(uri);
          startedOrder.push(name);
          active += 1;
          maxActive = Math.max(maxActive, active);
          await new Promise((resolve) => setTimeout(resolve, 15));
          active -= 1;
          if (failOn && name === failOn) throw new Error(`boom:${name}`);
        },
        request() {
          return nextReqId++;
        },
        async takeResponses(ids: Iterable<number>) {
          const ready = new Map();
          for (const id of ids) ready.set(id, { id, result: null });
          return ready;
        },
        diagnosticsFor() {
          return [];
        },
        closeDocument() {},
        async shutdown() {
          shutdowns += 1;
        },
      };
    };

    const first = await generate(root, "book", outDir, null, 60, () => {}, {
      jobs: 2,
      createServer: () => makeMockServer(),
    });
    assert.deepEqual(first.generated, ["lean/Large.lean", "lean/Medium.lean", "lean/Small.lean"]);
    assert.deepEqual(first.reused, []);
    assert.deepEqual(startedOrder, ["Large.lean", "Medium.lean", "Small.lean"]);
    assert.equal(created, 2);
    assert.equal(maxActive, 2);
    assert.equal(shutdowns, 2);

    // Re-running with unchanged files spawns zero servers and reuses all caches.
    created = 0;
    const second = await generate(root, "book", outDir, null, 60, () => {}, {
      jobs: 4,
      createServer: () => makeMockServer(),
    });
    assert.deepEqual(second.generated, []);
    assert.deepEqual(second.reused, ["lean/Large.lean", "lean/Medium.lean", "lean/Small.lean"]);
    assert.equal(created, 0);

    // Worker failure aborts cleanly and shuts down every spawned server.
    fs.rmSync(outDir, { recursive: true, force: true });
    created = 0;
    shutdowns = 0;
    await assert.rejects(
      generate(root, "book", outDir, null, 60, () => {}, {
        jobs: 8,
        createServer: () => makeMockServer("Medium.lean"),
      }),
      /boom:Medium\.lean/,
    );
    assert.equal(created, 3); // capped at stale.length (3), not jobs (8)
    assert.equal(shutdowns, 3);
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
});
