#!/usr/bin/env node
// Generate a static Lean LSP response cache for the formalization viewer.
//
// For each Lean source file the viewer can display, this records what the live
// `lake env lean --server` bridge would answer at the cursor positions the
// viewer can ask about: `$/lean/plainGoal`, `$/lean/plainTermGoal`, and
// `textDocument/hover`, plus the file's final diagnostics. Responses are
// constant across a symbol, so positions are sampled once per token (plus column
// 0 of every line) and adjacent samples with identical answers are merged;
// response payloads are interned into shared tables so the cache stays small.
//
// A cache file is keyed by a hash of the Lean source, its transitive in-project
// imports, and the toolchain pins (lean-toolchain, lake-manifest.json,
// lakefile.*). Files whose key is unchanged are skipped, so editing one chapter
// re-elaborates only that chapter and the files that import it.
//
// Columns are UTF-16 code units (LSP positions); an index of -1 means the live
// server answered null at that position. Lookup is "latest sample at or before
// the requested column".

import { createHash } from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { CliUsageError, optionValue } from "./cli-values.ts";
import { atomicWrite } from "./file-output.ts";
import { walkFiles, isTopLevelName } from "./projects.ts";
import { LeanServer } from "./lean-server.ts";

const CACHE_VERSION = 1;
const IMPORT_RE = /^[ \t]*import\s+([\p{L}\p{N}_.«»]+)/gmu;
const TOOLCHAIN_FILES = ["lean-toolchain", "lake-manifest.json", "lakefile.lean", "lakefile.toml"];
const REQUEST_WINDOW = 256;
const REQUEST_TIMEOUT = 120;
const QUERIES = ["$/lean/plainGoal", "$/lean/plainTermGoal", "textDocument/hover"];
const GIB = 1024 ** 3;
const DEFAULT_MAX_JOBS = 4;

type Logger = (message: string) => void;

export type LeanServerLike = Pick<
  LeanServer,
  "initialize" | "openAndElaborate" | "request" | "takeResponses" | "diagnosticsFor" | "closeDocument" | "shutdown"
>;

export interface GenerateOptions {
  jobs?: number;
  createServer?: (projectRoot: string) => LeanServerLike;
}

export function parseJobs(raw: string, flagName = "--jobs"): number {
  const trimmed = raw.trim();
  if (!/^[1-9]\d*$/.test(trimmed)) {
    throw new CliUsageError(`${flagName} must be a positive integer`);
  }
  const value = Number(trimmed);
  if (!Number.isSafeInteger(value) || value <= 0) {
    throw new CliUsageError(`${flagName} must be a positive integer`);
  }
  return value;
}

// Each `lake env lean --server` worker holds Mathlib oleans in RAM (~1-2 GiB),
// so cap the default worker count by both CPU cores and available memory.
export function defaultJobs(
  env: NodeJS.ProcessEnv = process.env,
  cpus: number = os.availableParallelism(),
  totalMemBytes: number = os.totalmem(),
): number {
  const fromEnv = (env.BOOKLINK_LSP_JOBS ?? "").trim();
  if (fromEnv) return parseJobs(fromEnv, "BOOKLINK_LSP_JOBS");
  const cpuCap = Math.floor(cpus / 2);
  const memCap = Math.floor(totalMemBytes / (3 * GIB));
  return Math.max(1, Math.min(DEFAULT_MAX_JOBS, cpuCap, memCap));
}

function isWordChar(ch: string): boolean {
  return /[\p{L}\p{N}\p{M}\p{Pc}'!?.«»]/u.test(ch);
}

// Sample columns for one line: 0 plus each token start, in UTF-16 units.
export function utf16Columns(line: string): number[] {
  const cps = Array.from(line);
  const prefix = [0];
  for (const ch of cps) prefix.push(prefix[prefix.length - 1] + (ch.codePointAt(0)! > 0xffff ? 2 : 1));
  const cols = new Set<number>([0]);
  let i = 0;
  while (i < cps.length) {
    if (/\s/u.test(cps[i])) {
      i += 1;
      continue;
    }
    cols.add(prefix[i]);
    if (isWordChar(cps[i])) {
      while (i < cps.length && isWordChar(cps[i])) i += 1;
    } else {
      i += 1;
    }
  }
  return [...cols].sort((a, b) => a - b);
}

function fileSha256(p: string): string {
  return createHash("sha256").update(fs.readFileSync(p)).digest("hex");
}

function toolchainHash(root: string): string {
  const digest = createHash("sha256");
  for (const name of TOOLCHAIN_FILES) {
    const p = path.join(root, name);
    if (fs.existsSync(p) && fs.statSync(p).isFile()) {
      digest.update(name);
      digest.update(fileSha256(p));
    }
  }
  return digest.digest("hex");
}

// In-project files imported by `p` (module Foo.Bar -> leanSrc/Foo/Bar.lean).
function projectImports(text: string, leanSrc: string): string[] {
  const deps: string[] = [];
  for (const match of text.matchAll(IMPORT_RE)) {
    const candidate = path.join(leanSrc, ...match[1].split(".")) + ".lean";
    if (fs.existsSync(candidate) && fs.statSync(candidate).isFile()) {
      deps.push(path.resolve(candidate));
    }
  }
  return deps;
}

function stableStringify(value: unknown): string {
  if (value === null || typeof value !== "object") return JSON.stringify(value) ?? "null";
  if (Array.isArray(value)) return `[${value.map(stableStringify).join(",")}]`;
  const obj = value as Record<string, unknown>;
  return `{${Object.keys(obj)
    .sort()
    .map((k) => `${JSON.stringify(k)}:${stableStringify(obj[k])}`)
    .join(",")}}`;
}

// One generation snapshots each file once. Keep the existing closure-key
// encoding so unchanged Lean files reuse their previously generated caches.
export class CacheKeys {
  private readonly snapshots = new Map<string, { hash: string; imports: string[] }>();
  private readonly leanSrc: string;
  private readonly pins: string;
  private readonly readFile: (file: string) => Buffer;

  constructor(leanSrc: string, pins: string, readFile: (file: string) => Buffer = (file) => fs.readFileSync(file)) {
    this.leanSrc = path.resolve(leanSrc);
    this.pins = pins;
    this.readFile = readFile;
  }

  key(file: string): string {
    const closure = new Map<string, string>();
    const queue = [path.resolve(file)];
    while (queue.length) {
      const current = queue.pop()!;
      if (closure.has(current)) continue;
      let snapshot = this.snapshots.get(current);
      if (!snapshot) {
        const bytes = this.readFile(current);
        snapshot = {
          hash: createHash("sha256").update(bytes).digest("hex"),
          imports: projectImports(bytes.toString("utf-8"), this.leanSrc),
        };
        this.snapshots.set(current, snapshot);
      }
      closure.set(current, snapshot.hash);
      queue.push(...snapshot.imports);
    }
    const files = [...closure.entries()]
      .map(([abs, hash]) => [path.relative(this.leanSrc, abs), hash] as [string, string])
      .sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));
    return createHash("sha256")
      .update(stableStringify({ version: CACHE_VERSION, pins: this.pins, files }))
      .digest("hex");
  }
}

// Drop the position-specific `range` from termGoal/hover responses: the viewer
// never reads it, and without it identical answers at different positions dedupe
// into one table entry.
function normalize(slot: number, value: unknown): unknown {
  if (value !== null && typeof value === "object" && (slot === 1 || slot === 2) && "range" in value) {
    const { range: _range, ...rest } = value as Record<string, unknown>;
    return rest;
  }
  return value;
}

function intern(table: unknown[], index: Map<string, number>, value: unknown): number {
  if (value === null || value === undefined) return -1;
  const key = stableStringify(value);
  let i = index.get(key);
  if (i === undefined) {
    i = table.length;
    index.set(key, i);
    table.push(value);
  }
  return i;
}

// Query goal/termGoal/hover at every sample position, pipelined through a
// bounded window of in-flight requests. Returns "line:col" -> [g, t, h].
async function sampleFile(
  server: LeanServerLike,
  uri: string,
  lines: string[],
  tables: [unknown[], unknown[], unknown[]],
  indexes: [Map<string, number>, Map<string, number>, Map<string, number>],
): Promise<Map<string, [number, number, number]>> {
  const work: Array<[number, number, number, string]> = [];
  lines.forEach((line, lineNo) => {
    for (const col of utf16Columns(line)) {
      QUERIES.forEach((method, slot) => work.push([lineNo, col, slot, method]));
    }
  });
  const results = new Map<string, [number, number, number]>();
  const pending = new Map<number, [number, number, number]>();
  let cursor = 0;
  while (cursor < work.length || pending.size) {
    while (cursor < work.length && pending.size < REQUEST_WINDOW) {
      const [lineNo, col, slot, method] = work[cursor++];
      const rid = server.request(method, {
        textDocument: { uri },
        position: { line: lineNo, character: col },
      });
      pending.set(rid, [lineNo, col, slot]);
    }
    const ready = await server.takeResponses([...pending.keys()], REQUEST_TIMEOUT);
    for (const [rid, message] of ready) {
      const [lineNo, col, slot] = pending.get(rid)!;
      pending.delete(rid);
      const ref = intern(tables[slot], indexes[slot], normalize(slot, message.result ?? null));
      const key = `${lineNo}:${col}`;
      const triple = results.get(key) ?? [-1, -1, -1];
      triple[slot] = ref;
      results.set(key, triple);
    }
  }
  return results;
}

function buildCache(
  relPath: string,
  key: string,
  lines: string[],
  samples: Map<string, [number, number, number]>,
  diagnostics: unknown[],
  tables: [unknown[], unknown[], unknown[]],
): Record<string, unknown> {
  const outLines: Record<string, number[][]> = {};
  lines.forEach((line, lineNo) => {
    const row: number[][] = [];
    let previous: string | null = null;
    for (const col of utf16Columns(line)) {
      const refs = samples.get(`${lineNo}:${col}`) ?? [-1, -1, -1];
      const serialized = refs.join(",");
      if (serialized === previous) continue;
      previous = serialized;
      row.push([col, ...refs]);
    }
    if (row.some((sample) => sample.slice(1).some((ref) => ref !== -1))) {
      outLines[String(lineNo)] = row;
    }
  });
  return {
    version: CACHE_VERSION,
    key,
    path: relPath,
    diagnostics,
    goals: tables[0],
    termGoals: tables[1],
    hovers: tables[2],
    lines: outLines,
  };
}

function discoverLeanFiles(leanSrc: string): string[] {
  return [...walkFiles(leanSrc, (name) => !name.startsWith("."))]
    .filter((file) => file.endsWith(".lean"))
    .sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
}

// Generate caches under outDir; returns {generated, reused} file lists. The Lean
// server is only spawned when at least one cache is stale.
export async function generate(
  root: string,
  projectDir: string,
  outDir: string,
  files: string[] | null = null,
  elabTimeout = 1800,
  log: Logger = (m) => process.stdout.write(`${m}\n`),
  options: GenerateOptions = {},
): Promise<{ generated: string[]; reused: string[] }> {
  if (!isTopLevelName(projectDir)) throw new Error("Project directory must be a top-level name");
  if (!Number.isFinite(elabTimeout) || elabTimeout <= 0)
    throw new Error("Elaboration timeout must be positive and finite");
  const jobs = options.jobs ?? defaultJobs();
  if (!Number.isSafeInteger(jobs) || jobs <= 0) throw new Error("Job count must be a positive integer");
  const createServer = options.createServer ?? ((dir: string) => new LeanServer(dir));

  root = path.resolve(root);
  const projectRoot = path.join(root, projectDir);
  const leanSrc = path.join(projectRoot, "lean");
  const targets = files ? files.map((f) => path.resolve(f)) : discoverLeanFiles(leanSrc);
  for (const file of targets) {
    const relative = path.relative(projectRoot, file);
    if (relative === ".." || relative.startsWith(`..${path.sep}`) || path.isAbsolute(relative)) {
      throw new Error(`Lean cache target is outside the project: ${file}`);
    }
  }
  const keys = new CacheKeys(leanSrc, toolchainHash(projectRoot));

  const stale: Array<{ p: string; rel: string; outPath: string; key: string; size: number }> = [];
  const reused: string[] = [];
  for (const p of targets) {
    const rel = path.relative(projectRoot, p);
    const outPath = path.join(outDir, rel + ".json");
    const key = keys.key(p);
    let existingKey: string | null = null;
    if (fs.existsSync(outPath)) {
      try {
        existingKey = JSON.parse(fs.readFileSync(outPath, "utf-8")).key ?? null;
      } catch {
        existingKey = null;
      }
    }
    if (existingKey === key) reused.push(rel);
    else stale.push({ p, rel, outPath, key, size: fs.statSync(p).size });
  }

  reused.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  if (reused.length) log(`lsp-cache: ${reused.length} file(s) up to date`);
  if (!stale.length) return { generated: [], reused };

  // Schedule largest files first (LPT) across a dynamic work queue so outlier
  // modules start immediately and do not dominate tail latency.
  stale.sort((a, b) => b.size - a.size || (a.rel < b.rel ? -1 : a.rel > b.rel ? 1 : 0));
  const workerCount = Math.min(jobs, stale.length);
  if (workerCount > 1) log(`lsp-cache: elaborating ${stale.length} file(s) with ${workerCount} worker(s)`);

  const rootUri = pathToFileURL(projectRoot).href;
  const servers: LeanServerLike[] = [];
  const generated: string[] = [];
  let nextIndex = 0;
  let abortError: unknown = null;

  const runWorker = async (server: LeanServerLike): Promise<void> => {
    await server.initialize(rootUri);
    while (abortError === null && nextIndex < stale.length) {
      const { p, rel, outPath, key } = stale[nextIndex++];
      const uri = pathToFileURL(p).href;
      const text = fs.readFileSync(p, "utf-8");
      const lines = text.split("\n");
      const started = Date.now();
      log(`lsp-cache: elaborating ${rel} (${lines.length} lines)...`);
      try {
        await server.openAndElaborate(uri, text, elabTimeout);
        log(`lsp-cache: sampling ${rel}...`);
        const tables: [unknown[], unknown[], unknown[]] = [[], [], []];
        const indexes: [Map<string, number>, Map<string, number>, Map<string, number>] = [
          new Map(),
          new Map(),
          new Map(),
        ];
        const samples = await sampleFile(server, uri, lines, tables, indexes);
        const diagnostics = server.diagnosticsFor(uri);
        const cache = buildCache(rel, key, lines, samples, diagnostics, tables);
        fs.mkdirSync(path.dirname(outPath), { recursive: true });
        atomicWrite(outPath, JSON.stringify(cache));
        const elapsed = (Date.now() - started) / 1000;
        log(`lsp-cache: wrote ${path.relative(root, outPath)} (${samples.size} samples, ${elapsed.toFixed(1)}s)`);
        generated.push(rel);
      } finally {
        server.closeDocument(uri);
      }
    }
  };

  try {
    for (let i = 0; i < workerCount; i += 1) {
      servers.push(createServer(projectRoot));
    }
    const settled = await Promise.allSettled(
      servers.map((server) =>
        runWorker(server).catch((error) => {
          if (abortError === null) abortError = error;
          throw error;
        }),
      ),
    );
    const firstFailure = settled.find((result) => result.status === "rejected");
    if (firstFailure && firstFailure.status === "rejected") {
      throw firstFailure.reason;
    }
  } finally {
    await Promise.allSettled(servers.map((server) => server.shutdown()));
  }
  generated.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  return { generated, reused };
}

interface CliArgs {
  files: string[];
  root: string;
  projectDir: string;
  out: string | null;
  elabTimeout: number;
  jobs: number;
}

export function parseArgs(argv: string[]): CliArgs {
  const args: CliArgs = {
    files: [],
    root: ".",
    projectDir: "polish-space",
    out: null,
    elabTimeout: 1800,
    jobs: defaultJobs(),
  };
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--root") args.root = optionValue(argv, i++);
    else if (arg === "--project-dir") args.projectDir = optionValue(argv, i++);
    else if (arg === "--out") args.out = optionValue(argv, i++);
    else if (arg === "--elab-timeout") {
      args.elabTimeout = Number(optionValue(argv, i++));
      if (!Number.isFinite(args.elabTimeout) || args.elabTimeout <= 0)
        throw new CliUsageError("--elab-timeout must be a positive finite number");
    } else if (arg === "--jobs") {
      args.jobs = parseJobs(optionValue(argv, i++), "--jobs");
    } else if (arg === "--") {
      args.files.push(...argv.slice(i + 1));
      break;
    } else if (arg.startsWith("--")) throw new CliUsageError(`Unknown option: ${arg}`);
    else args.files.push(arg);
  }
  if (!isTopLevelName(args.projectDir)) throw new CliUsageError("--project-dir must be a top-level project name");
  return args;
}

async function main(): Promise<void> {
  const args = parseArgs(process.argv.slice(2));
  if (args.out === null) {
    process.stderr.write("lsp-cache: --out is required\n");
    process.exit(2);
  }
  const { generated, reused } = await generate(
    args.root,
    args.projectDir,
    args.out,
    args.files.length ? args.files : null,
    args.elabTimeout,
    undefined,
    { jobs: args.jobs },
  );
  process.stdout.write(`lsp-cache: ${generated.length} generated, ${reused.length} reused\n`);
}

if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) {
  void main().catch((error: Error) => {
    process.stderr.write(`lsp-cache: ${error.message}\n`);
    process.exitCode = error instanceof CliUsageError ? 2 : 1;
  });
}
