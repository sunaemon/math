import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";

import {
  loadBookBuildConfig,
  needsChapterDivisionFlag,
  pandocHyperlinkBorderFlags,
  readBookManifest,
} from "./book-build-config.ts";
import { FastPreviewService } from "./fast-preview.ts";
import type { FastPreviewEvent } from "./fast-preview.ts";
import {
  buildSectionMarkdown,
  buildSectionTexFragment,
  chooseEditedSection,
  parseChapterSections,
  parseHeading,
  splitLinesKeepEnds,
} from "./fast-preview-slice.ts";
import type { Manifest } from "./projects.ts";

const MANIFEST: Manifest = {
  mount: "/bk",
  dir: "bk",
  served: { src: ["md", "json"], build: ["pdf", "json"] },
  pdf: "build/bk-debug.pdf",
  sourceMap: "build/bk-sourcemap.json",
  book: "src/bk.md",
  bookManifest: "src/bk.json",
};

async function waitFor(predicate: () => boolean, timeoutMs = 2500): Promise<void> {
  const start = Date.now();
  while (!predicate()) {
    if (Date.now() - start > timeoutMs) throw new Error("timed out waiting for fast-preview condition");
    await new Promise((r) => setTimeout(r, 10));
  }
}

test("parseHeading extracts level, title, id, and unnumbered flag", () => {
  assert.deepEqual(parseHeading("# Preface {#sec:front-matter .unnumbered}\n"), {
    level: 1,
    title: "Preface",
    id: "sec:front-matter",
    unnumbered: true,
  });
  assert.deepEqual(parseHeading("## Baire Category {#sec:baire-category}\n"), {
    level: 2,
    title: "Baire Category",
    id: "sec:baire-category",
    unnumbered: false,
  });
  assert.equal(parseHeading("Not a heading\n"), null);
});

test("chooseEditedSection pinpoints changed section from chapter snapshot diff", () => {
  const doc = [
    "# Chapter One {#sec:ch1}",
    "",
    "Intro paragraph.",
    "",
    "## First Section {#sec:first}",
    "",
    "Body A.",
    "",
    "## Second Section {#sec:second}",
    "",
    "Body B.",
    "",
    "## Third Section {#sec:third}",
    "",
    "Body C.",
    "",
  ].join("\n");
  const oldLines = splitLinesKeepEnds(doc);
  const newLines = splitLinesKeepEnds(doc.replace("Body B.", "Body B modified."));
  const { spans } = parseChapterSections(newLines);
  const chosen = chooseEditedSection(oldLines, newLines, spans);
  assert.equal(chosen.sectionId, "sec:second");
  assert.equal(chosen.numberedOrdinal, 2);
});

test("buildSectionMarkdown inherits chapter-level and global mathmeta declarations", () => {
  const doc = [
    "# Chapter One {#sec:ch1}",
    "",
    "\\begin{mathmeta}",
    "  \\vars{x}{Space}",
    "\\end{mathmeta}",
    "",
    "## First {#sec:first}",
    "",
    "\\begin{mathmeta}",
    "  \\type{Widget}",
    "  \\vars{k}{Nat}",
    "\\end{mathmeta}",
    "",
    "First body.",
    "",
    "## Second {#sec:second}",
    "",
    "Second body.",
    "",
  ].join("\n");
  const lines = splitLinesKeepEnds(doc);
  const { chapterHeading, spans } = parseChapterSections(lines);
  const target = spans.find((sp) => sp.sectionId === "sec:second");
  assert.ok(target);
  const sliced = buildSectionMarkdown("---\ntitle: T\n---", chapterHeading, lines, target);
  assert.ok(sliced.includes("\\vars{x}{Space}"));
  assert.ok(sliced.includes("\\type{Widget}"));
  assert.ok(!sliced.includes("\\vars{k}{Nat}"));
  assert.ok(sliced.includes("## Second {#sec:second}"));
  assert.ok(!sliced.includes("First body."));

  const frag = buildSectionTexFragment(
    "\\chapter{Chapter One}\n\\section{Second}\\label{sec:second}\nSecond body.\n\\phantomsection\\label{refs}\n\\begin{CSLReferences}{1}{0}\\end{CSLReferences}",
    3,
    target,
  );
  assert.ok(frag.includes("\\setcounter{chapter}{3}"));
  assert.ok(frag.includes("\\setcounter{section}{1}"));
  assert.ok(frag.includes("\\section{Second}"));
  assert.ok(!frag.includes("\\chapter{Chapter One}"));
  assert.ok(!frag.includes("CSLReferences"));
});

test("book-build-config enforces shared Pandoc flags and manifest rules", (t) => {
  const cfg = loadBookBuildConfig();
  const borderFlags = pandocHyperlinkBorderFlags(cfg);
  assert.ok(borderFlags.includes("boxlinks=true"));
  assert.ok(borderFlags.includes("hyperrefoptions=pdfborder={0 0 1}"));
  assert.equal(needsChapterDivisionFlag(cfg, "polish-space-book-ja", "---\ndocumentclass: book\n---"), true);
  assert.equal(needsChapterDivisionFlag(cfg, "custom-book", "---\ndocumentclass: ltjsbook\n---"), true);
  assert.equal(needsChapterDivisionFlag(cfg, "polish-space-book", "---\ndocumentclass: book\n---"), false);

  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "manifest-cfg-test-"));
  t.after(() => fs.rmSync(tmp, { recursive: true, force: true }));
  const goodPath = path.join(tmp, "my-book.json");
  fs.writeFileSync(goodPath, JSON.stringify({ source: "bk/src/my-book.md", chapters: ["bk/src/ch1.md"] }));
  assert.deepEqual(readBookManifest(goodPath, cfg), {
    stem: "my-book",
    source: "bk/src/my-book.md",
    chapters: ["bk/src/ch1.md"],
  });

  const mismatchedPath = path.join(tmp, "my-book.json");
  fs.writeFileSync(mismatchedPath, JSON.stringify({ source: "bk/src/other.md", chapters: [] }));
  assert.throws(() => readBookManifest(mismatchedPath, cfg), /source file must be named my-book\.md/);
});

test("FastPreviewService renders section PDF directly via pandoc and FIFO worker", async (t) => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "fast-preview-test-"));
  t.after(() => fs.rmSync(root, { recursive: true, force: true }));

  fs.mkdirSync(path.join(root, "bk", "src"), { recursive: true });
  fs.mkdirSync(path.join(root, "bk", "tex"), { recursive: true });
  fs.mkdirSync(path.join(root, "bk", "build"), { recursive: true });
  fs.mkdirSync(path.join(root, "build", "pandoc"), { recursive: true });
  fs.writeFileSync(path.join(root, "build", "book-filter"), "", { mode: 0o755 });
  fs.writeFileSync(path.join(root, "build", "pandoc", ".templates-stamp"), "");
  fs.writeFileSync(path.join(root, "bk", "tex", "macros.tex"), "% macros v1\n");
  fs.writeFileSync(path.join(root, "bk", "build", "bk-debug.aux"), "\\relax\n\\newlabel{sec:first}{{1.1}{3}}\n");
  fs.writeFileSync(
    path.join(root, "bk", "src", "bk.md"),
    "---\ntitle: Test Book\ndocumentclass: book\nheader-includes:\n  - \\input{bk/tex/macros.tex}\n---\n",
  );
  const initialCh1 = [
    "# Chapter One {#sec:ch1}",
    "",
    "## First Section {#sec:first}",
    "",
    "Alpha.",
    "",
    "## Second Section {#sec:second}",
    "",
    "Beta.",
    "",
  ].join("\n");
  const ch1Path = path.join(root, "bk", "src", "ch1.md");
  fs.writeFileSync(ch1Path, initialCh1);
  fs.writeFileSync(
    path.join(root, "bk", "src", "bk.json"),
    JSON.stringify({ source: "bk/src/bk.md", chapters: ["bk/src/ch1.md"] }),
  );

  const workerStartsLog = path.join(root, "worker-starts.log");
  const fakePandoc = path.join(root, "fake-pandoc");
  fs.writeFileSync(
    fakePandoc,
    `#!/usr/bin/env node
const fs = require("node:fs");
const args = process.argv.slice(2);
const outIdx = args.indexOf("-o");
const outPath = args[outIdx + 1];
const inputPath = args.find((a) => a.endsWith(".md"));
const md = fs.readFileSync(inputPath, "utf8");
if (args.includes("--standalone")) {
  fs.writeFileSync(outPath, "\\\\documentclass{book}\\n\\\\input{bk/tex/macros.tex}\\n\\\\begin{document}\\n\\\\end{document}\\n");
} else {
  const headersPath = process.env.BOOK_FILTER_PREVIEW_HEADERS || "";
  const headers = headersPath && fs.existsSync(headersPath) ? fs.readFileSync(headersPath, "utf8") : "{}";
  fs.writeFileSync(outPath, "\\\\chapter{Chapter One}\\n\\\\section{Second Section}\\\\label{sec:second}\\n% headers=" + headers + "\\n" + md);
}
`,
    { mode: 0o755 },
  );

  const fakeLualatex = path.join(root, "fake-lualatex");
  fs.writeFileSync(
    fakeLualatex,
    `#!/usr/bin/env node
const fs = require("node:fs");
const path = require("node:path");
const hostTexPath = process.argv[process.argv.length - 1];
const hostTex = fs.readFileSync(hostTexPath, "utf8");
fs.appendFileSync(${JSON.stringify(workerStartsLog)}, path.dirname(hostTexPath) + "\\n");
const m = /d\\.serve\\(("[^"]+"),\\s*("[^"]+"),\\s*("[^"]+")/.exec(hostTex);
if (!m) process.exit(2);
const readyPath = JSON.parse(m[1]);
const reqFifo = JSON.parse(m[2]);
const respFifo = JSON.parse(m[3]);
const auxContent = fs.readFileSync(path.join(path.dirname(hostTexPath), "live_preview.aux"), "utf8");
fs.writeFileSync(readyPath, "READY\\tfd=4\\tpath=live_preview.pdf\\n");
const reqFd = fs.openSync(reqFifo, "r");
const respFd = fs.openSync(respFifo, "w");
let leftover = "";
const buf = Buffer.alloc(4096);
while (true) {
  const n = fs.readSync(reqFd, buf, 0, buf.length, null);
  if (n <= 0) break;
  leftover += buf.subarray(0, n).toString("utf8");
  let nl;
  while ((nl = leftover.indexOf("\\n")) >= 0) {
    const line = leftover.slice(0, nl).trim();
    leftover = leftover.slice(nl + 1);
    if (!line) continue;
    if (line === "QUIT") {
      fs.closeSync(reqFd);
      fs.closeSync(respFd);
      process.exit(0);
    }
    const [cmd, fragPath, outPdfPath, darkFlag] = line.split("\\t");
    if (cmd === "RENDER") {
      const frag = fs.readFileSync(fragPath, "utf8");
      fs.writeFileSync(outPdfPath, "%PDF-1.5\\n% dark=" + darkFlag + "\\n" + auxContent + frag + "\\n%%EOF\\n");
      fs.writeSync(respFd, "OK\\t0\\n");
    }
  }
}
`,
    { mode: 0o755 },
  );

  const savedEnv = { ...process.env };
  delete process.env.BOOKLINK_FAST_PREVIEW_DEBOUNCE_MS;
  Object.assign(process.env, {
    BOOKLINK_FAST_PREVIEW: "1",
    BOOKLINK_FAST_PREVIEW_SKIP_MAKE: "1",
    BOOKLINK_FAST_PREVIEW_PANDOC: fakePandoc,
    BOOKLINK_FAST_PREVIEW_LUALATEX: fakeLualatex,
  });

  const events: FastPreviewEvent[] = [];
  const logs: string[] = [];
  const service = new FastPreviewService(
    root,
    [MANIFEST],
    (m) => logs.push(m),
    (ev) => events.push(ev),
  );

  try {
    // Without an active selection, edits are ignored.
    service.notify("bk/src/ch1.md");
    await new Promise((r) => setTimeout(r, 40));
    assert.equal(events.length, 0);

    // Selecting a dark preview warms the FIFO worker and coalesces synchronous burst
    // notifications in the same tick via default 0ms microtask scheduling.
    service.setSelection("tab1", "bk/build/bk-preview-ch1-dark.pdf");
    await waitFor(() => fs.existsSync(workerStartsLog));

    fs.writeFileSync(ch1Path, initialCh1.replace("Beta.", "Beta updated."));
    service.notify("bk/src/ch1.md");
    service.notify("bk/src/ch1.md");
    await waitFor(() => events.length === 1);
    await new Promise((r) => setTimeout(r, 30));

    assert.equal(events.length, 1);
    assert.equal(events[0].dir, "bk");
    assert.equal(events[0].state, "fast-preview");
    assert.equal(events[0].pdf, "bk/build/bk-preview-_fast-dark.pdf");
    assert.equal(events[0].chapter, "ch1");
    assert.equal(events[0].sectionId, "sec:second");
    assert.equal(events[0].sectionTitle, "Second Section");
    assert.equal(events[0].dark, true);

    const renderedPdf = fs.readFileSync(path.join(root, events[0].pdf), "utf8");
    assert.ok(renderedPdf.includes("% dark=1"));
    assert.ok(renderedPdf.includes("\\newlabel{sec:first}{{1.1}{3}}"));
    assert.ok(renderedPdf.includes("Beta updated."));
    assert.ok(renderedPdf.includes('"sec:second":"number"'));

    // Modifying macros.tex invalidates the warm worker so the next save spawns a fresh worker.
    fs.writeFileSync(path.join(root, "bk", "tex", "macros.tex"), "% macros v2\n");
    service.notify("bk/tex/macros.tex");
    await new Promise((r) => setTimeout(r, 30));
    fs.writeFileSync(ch1Path, initialCh1.replace("Beta.", "Beta v2."));
    service.notify("bk/src/ch1.md");
    await waitFor(() => events.length === 2);
    const starts = fs.readFileSync(workerStartsLog, "utf8").trim().split("\n");
    assert.equal(starts.length, 2);
  } finally {
    await service.shutdown();
    process.env = savedEnv;
  }
});
