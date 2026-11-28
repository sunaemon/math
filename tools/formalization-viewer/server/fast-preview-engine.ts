// In-process Node/TypeScript single-section live preview engine.
//
// Directly runs Pandoc + `build/book-filter` on a single-section Markdown slice
// and communicates over POSIX FIFOs with per-book resident post-preamble
// `LuaLaTeX` `fork()` workers (`tools/warm_latex_daemon.lua`), with no
// intermediate resident Python process.

import { execFile, execFileSync, spawn } from "node:child_process";
import type { ChildProcess } from "node:child_process";
import crypto from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";

import {
  formatFastPreviewPdfPath,
  loadBookBuildConfig,
  needsChapterDivisionFlag,
  pandocHyperlinkBorderFlags,
  readBookManifest,
} from "./book-build-config.ts";
import type { BookBuildConfig } from "./book-build-config.ts";
import {
  buildSectionMarkdown,
  buildSectionTexFragment,
  chooseEditedSection,
  ensureBooklinkHighlightPreamble,
  hasCitations,
  parseChapterSections,
  parseHeading,
  splitLinesKeepEnds,
} from "./fast-preview-slice.ts";
import { terminate } from "./process-group.ts";
import type { Manifest } from "./projects.ts";

export interface FastSectionRenderResult {
  dir: string;
  pdf: string;
  chapter: string;
  chapterNumber: number;
  sectionIndex: number;
  sectionNumber: number;
  sectionId: string | null;
  sectionTitle: string;
  dark: boolean;
  pandocMs: number;
  latexMs: number;
  elapsedMs: number;
}

interface ChapterMeta {
  relPath: string;
  slug: string;
  chapterNumber: number;
  unnumbered: boolean;
}

interface BookContext {
  dirName: string;
  stem: string;
  masterMd: string;
  bookManifest: string;
  debugTex: string;
  buildDir: string;
  workDir: string;
  isJapanese: boolean;
  chapters: string[];
  chapterByRel: Map<string, ChapterMeta>;
  chapterByReal: Map<string, ChapterMeta>;
  snapshots: Map<string, string[]>;
  headerMtimes: Map<string, number>;
  headersJsonPath: string | null;
}

const NEWLABEL_RE = /^\\newlabel\{[^{}]+\}\{.*\}\s*$/;
const FONT_SIZES = [
  "\\normalsize",
  "\\tiny",
  "\\scriptsize",
  "\\footnotesize",
  "\\small",
  "\\large",
  "\\Large",
  "\\LARGE",
  "\\huge",
  "\\Huge",
] as const;

function whichSync(binary: string): string | null {
  const pathEnv = process.env.PATH ?? "";
  for (const dir of pathEnv.split(path.delimiter)) {
    if (!dir) continue;
    const candidate = path.join(dir, binary);
    try {
      fs.accessSync(candidate, fs.constants.X_OK);
      if (fs.statSync(candidate).isFile()) return candidate;
    } catch {
      continue;
    }
  }
  return null;
}

function resolveLualatexBin(root: string): { lualatexBin: string; texBinDir: string } {
  const override = process.env.BOOKLINK_FAST_PREVIEW_LUALATEX;
  if (override) {
    return { lualatexBin: override, texBinDir: path.dirname(override) };
  }
  const provider = process.env.TEX_PROVIDER ?? "repo";
  if (provider === "system") {
    const found = whichSync("lualatex");
    if (!found) throw new Error("lualatex not found on PATH (TEX_PROVIDER=system)");
    return { lualatexBin: found, texBinDir: path.dirname(found) };
  }
  const sys = os.platform();
  const arch = os.arch();
  let plat = "";
  if (sys === "darwin") plat = "universal-darwin";
  else if (sys === "linux" && arch === "arm64") plat = "aarch64-linux";
  else if (sys === "linux" && arch === "x64") plat = "x86_64-linux";

  const tlRoot = path.join(root, ".texlive", "texlive", "bin");
  if (plat) {
    const candidate = path.join(tlRoot, plat, "lualatex");
    if (fs.existsSync(candidate)) {
      return { lualatexBin: candidate, texBinDir: path.dirname(candidate) };
    }
  }
  try {
    const dirs = fs.readdirSync(tlRoot).sort();
    for (const d of dirs) {
      const candidate = path.join(tlRoot, d, "lualatex");
      if (fs.existsSync(candidate)) {
        return { lualatexBin: candidate, texBinDir: path.dirname(candidate) };
      }
    }
  } catch {
    // Fall back to PATH lookup below.
  }
  const found = whichSync("lualatex");
  if (found) return { lualatexBin: found, texBinDir: path.dirname(found) };
  throw new Error("TeX Live lualatex binary not found under .texlive/ or on PATH");
}

function resolvePandocBin(root: string): string {
  const override = process.env.BOOKLINK_FAST_PREVIEW_PANDOC;
  if (override) return override;

  const home = os.homedir();
  if (home) {
    const installsDir = path.join(home, ".local", "share", "mise", "installs", "pandoc");
    try {
      const versions = fs.readdirSync(installsDir).sort().reverse();
      for (const ver of versions) {
        const candidate = path.join(installsDir, ver, "bin", "pandoc");
        try {
          fs.accessSync(candidate, fs.constants.X_OK);
          return candidate;
        } catch {
          continue;
        }
      }
    } catch {
      // Continue to PATH / mise lookup.
    }
  }

  const found = whichSync("pandoc");
  if (found && !found.replace(/\\/g, "/").includes("/shims/")) {
    return found;
  }

  const miseCandidates = [
    process.env.MISE,
    whichSync("mise"),
    "/opt/homebrew/bin/mise",
    "/usr/local/bin/mise",
    home ? path.join(home, ".local", "bin", "mise") : "",
  ];
  for (const mise of miseCandidates) {
    if (!mise || mise.includes("/shims/") || !fs.existsSync(mise)) continue;
    try {
      const out = execFileSync(mise, ["which", "pandoc"], {
        cwd: root,
        env: { ...process.env, MISE_TRUSTED_CONFIG_PATHS: root, MISE_YES: "1" },
        encoding: "utf8",
        stdio: ["ignore", "pipe", "ignore"],
      }).trim();
      if (out) return out;
    } catch {
      continue;
    }
  }

  if (found) return found;
  throw new Error("pandoc binary not found on PATH or via mise");
}

function runCommand(
  cmd: string,
  args: string[],
  options: { cwd: string; env?: NodeJS.ProcessEnv },
): Promise<{ code: number; stdout: string; stderr: string }> {
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, args, {
      cwd: options.cwd,
      env: options.env ?? process.env,
      stdio: ["ignore", "pipe", "pipe"],
    });
    let stdout = "";
    let stderr = "";
    child.stdout.setEncoding("utf8");
    child.stderr.setEncoding("utf8");
    child.stdout.on("data", (chunk: string) => {
      stdout += chunk;
    });
    child.stderr.on("data", (chunk: string) => {
      stderr += chunk;
    });
    child.on("error", reject);
    child.on("close", (code) => {
      resolve({ code: code ?? 1, stdout, stderr });
    });
  });
}

function mkfifoAsync(paths: string[]): Promise<void> {
  return new Promise((resolve, reject) => {
    execFile("mkfifo", paths, (err) => {
      if (err) reject(err);
      else resolve();
    });
  });
}

function sleep(ms: number): Promise<void> {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

class WarmLatexWorker {
  readonly inputStamp: string;
  private readonly workerDir: string;
  private readonly proc: ChildProcess;
  private readonly reqHandle: fs.promises.FileHandle;
  private readonly respHandle: fs.promises.FileHandle;
  private readonly respStream: fs.ReadStream;
  private respBuf = "";
  private readonly lineQueue: string[] = [];
  private lineWaiter: { resolve: (line: string) => void; reject: (err: Error) => void } | null = null;
  private renderQueue: Promise<unknown> = Promise.resolve();
  private closed = false;

  private constructor(
    inputStamp: string,
    workerDir: string,
    proc: ChildProcess,
    reqHandle: fs.promises.FileHandle,
    respHandle: fs.promises.FileHandle,
    respStream: fs.ReadStream,
  ) {
    this.inputStamp = inputStamp;
    this.workerDir = workerDir;
    this.proc = proc;
    this.reqHandle = reqHandle;
    this.respHandle = respHandle;
    this.respStream = respStream;

    this.respStream.on("data", (chunk: string | Buffer) => {
      this.respBuf += typeof chunk === "string" ? chunk : chunk.toString("utf8");
      let nl: number;
      while ((nl = this.respBuf.indexOf("\n")) >= 0) {
        const line = this.respBuf.slice(0, nl).trim();
        this.respBuf = this.respBuf.slice(nl + 1);
        if (this.lineWaiter) {
          const waiter = this.lineWaiter;
          this.lineWaiter = null;
          waiter.resolve(line);
        } else {
          this.lineQueue.push(line);
        }
      }
    });
    const failWaiter = (reason: string) => {
      if (this.lineWaiter) {
        const waiter = this.lineWaiter;
        this.lineWaiter = null;
        waiter.reject(new Error(reason));
      }
    };
    this.respStream.on("end", () => failWaiter("warm LuaLaTeX worker closed response pipe unexpectedly"));
    this.respStream.on("error", (err) => failWaiter(err.message));
    this.proc.on("close", (code, sig) => failWaiter(`warm LuaLaTeX worker exited (${sig ?? code})`));
  }

  static async start(params: {
    root: string;
    lualatexBin: string;
    texBinDir: string;
    texmfVarDir: string;
    daemonLua: string;
    ctx: BookContext;
    preamble: string;
    labelsTex: string;
    inputStamp: string;
  }): Promise<WarmLatexWorker> {
    const workerDir = fs.mkdtempSync(path.join(os.tmpdir(), `warm-tex-${params.ctx.stem}-`));
    const reqFifo = path.join(workerDir, "req.fifo");
    const respFifo = path.join(workerDir, "resp.fifo");
    const readyFile = path.join(workerDir, "ready.txt");

    let proc: ChildProcess | null = null;
    let reqHandle: fs.promises.FileHandle | null = null;
    let respHandle: fs.promises.FileHandle | null = null;

    try {
      await mkfifoAsync([reqFifo, respFifo]);
      fs.writeFileSync(path.join(workerDir, "live_preview.aux"), `\\relax\n${params.labelsTex}`, "utf8");

      const sample = params.ctx.isJapanese ? "あA" : "A";
      const sizeBoxes = FONT_SIZES.map(
        (sz) =>
          `\\hbox{${sz} ${sample}\\textbf{${sample}}\\textit{${sample}}` +
          `{\\sffamily ${sample}\\textbf{${sample}}}{\\ttfamily a}}`,
      ).join("");
      const mathBox =
        "\\hbox{$\\alpha \\in \\R \\IncludedIn \\PowerSet{\\NN} " +
        "\\sum_{i=0}^\\infty x_i \\mathcal{B} \\mathbb{Q} \\mathfrak{M} \\mathbf{1}$}";
      const warmupVbox = `\\setbox0=\\vbox{${sizeBoxes}${mathBox}}\\setbox0=\\hbox{}`;

      const cleanPreamble = ensureBooklinkHighlightPreamble(params.preamble);
      const luaCall =
        `local d = dofile(${JSON.stringify(params.daemonLua)}); ` +
        `d.serve(${JSON.stringify(readyFile)}, ${JSON.stringify(reqFifo)}, ${JSON.stringify(respFifo)}, 'live_preview.pdf')`;
      const hostTex = path.join(workerDir, "warm_host.tex");
      fs.writeFileSync(
        hostTex,
        `${cleanPreamble}\n\\nofiles\n\\begin{document}\n${warmupVbox}\n\\directlua{${luaCall}}\n`,
        "utf8",
      );

      const env: NodeJS.ProcessEnv = {
        ...process.env,
        PATH: `${params.texBinDir}${path.delimiter}${process.env.PATH ?? ""}`,
        TEXMFVAR: process.env.TEXMFVAR || params.texmfVarDir,
      };

      proc = spawn(
        params.lualatexBin,
        [
          "--shell-escape",
          "-interaction=nonstopmode",
          "-halt-on-error",
          `-output-directory=${workerDir}`,
          "-jobname=live_preview",
          hostTex,
        ],
        {
          cwd: params.root,
          env,
          stdio: ["ignore", "pipe", "pipe"],
          detached: true,
        },
      );

      let outBuf = "";
      let errBuf = "";
      proc.stdout?.setEncoding("utf8");
      proc.stderr?.setEncoding("utf8");
      proc.stdout?.on("data", (c: string) => {
        outBuf = (outBuf + c).slice(-1600);
      });
      proc.stderr?.on("data", (c: string) => {
        errBuf = (errBuf + c).slice(-1600);
      });

      const deadline = Date.now() + 25_000;
      while (!fs.existsSync(readyFile)) {
        if (proc.exitCode !== null || proc.signalCode !== null) {
          throw new Error(
            `warm LuaLaTeX worker for ${params.ctx.stem} exited (${proc.signalCode ?? proc.exitCode}):\n${outBuf.slice(-800)}\n${errBuf.slice(-800)}`,
          );
        }
        if (Date.now() > deadline) {
          throw new Error(`timed out waiting for warm LuaLaTeX worker for ${params.ctx.stem}`);
        }
        await sleep(10);
      }

      const readyLine = fs.readFileSync(readyFile, "utf8").trim();
      if (readyLine.includes("fd=nil")) {
        throw new Error(`warm LuaLaTeX worker failed to locate open PDF fd (${readyLine})`);
      }

      // Open persistent FIFO ends in exact order matching warm_latex_daemon.lua:
      // daemon opens req_fifo ("r") first, then resp_fifo ("w") second.
      reqHandle = await fs.promises.open(reqFifo, "w");
      respHandle = await fs.promises.open(respFifo, "r");
      const respStream = respHandle.createReadStream({ encoding: "utf8", autoClose: false });

      return new WarmLatexWorker(params.inputStamp, workerDir, proc, reqHandle, respHandle, respStream);
    } catch (err) {
      await reqHandle?.close().catch(() => {});
      await respHandle?.close().catch(() => {});
      if (proc && proc.exitCode === null && proc.signalCode === null) {
        await terminate(proc);
      }
      fs.rmSync(workerDir, { recursive: true, force: true });
      throw err;
    }
  }

  alive(): boolean {
    return !this.closed && this.proc.exitCode === null && this.proc.signalCode === null;
  }

  private nextLine(): Promise<string> {
    if (this.lineQueue.length > 0) {
      return Promise.resolve(this.lineQueue.shift()!);
    }
    if (!this.alive()) {
      return Promise.reject(new Error("warm LuaLaTeX worker is not running"));
    }
    return new Promise<string>((resolve, reject) => {
      this.lineWaiter = { resolve, reject };
    });
  }

  render(fragTex: string, outPdf: string, dark: boolean): Promise<number> {
    const task = this.renderQueue.then(async () => {
      if (!this.alive()) {
        throw new Error("warm LuaLaTeX worker is not running");
      }
      const darkFlag = dark ? "1" : "0";
      const linePromise = this.nextLine();
      await this.reqHandle.write(`RENDER\t${fragTex}\t${outPdf}\t${darkFlag}\n`);
      const resp = await linePromise;
      if (!resp) {
        throw new Error("warm LuaLaTeX worker closed response pipe unexpectedly");
      }
      const parts = resp.split("\t");
      if (parts[0] !== "OK") {
        throw new Error(`warm LuaLaTeX worker error: ${resp}`);
      }
      return parts.length > 1 ? Number.parseInt(parts[1], 10) : 1;
    });
    this.renderQueue = task.catch(() => {});
    return task;
  }

  async close(): Promise<void> {
    if (this.closed) return;
    this.closed = true;
    try {
      await this.reqHandle.write("QUIT\n");
    } catch {
      // Ignore broken pipe if worker already exited.
    }
    this.respStream.destroy();
    await this.reqHandle.close().catch(() => {});
    await this.respHandle.close().catch(() => {});
    if (this.proc.exitCode === null && this.proc.signalCode === null) {
      await terminate(this.proc);
    }
    fs.rmSync(this.workerDir, { recursive: true, force: true });
  }
}

export class FastPreviewEngine {
  private readonly root: string;
  private readonly config: BookBuildConfig;
  private readonly filterBin: string;
  private readonly pandocDataDir: string;
  private readonly pandocTemplateStamp: string;
  private readonly daemonLua: string;
  private readonly texmfVarDir: string;
  private readonly cacheRoot: string;
  private readonly contexts = new Map<string, BookContext>();
  private readonly workers = new Map<string, WarmLatexWorker>();
  private readonly warming = new Map<string, Promise<WarmLatexWorker>>();
  private resolvedBins: { pandocBin: string; lualatexBin: string; texBinDir: string } | null = null;

  constructor(root: string, manifests: Manifest[]) {
    this.root = fs.realpathSync(root);
    this.config = loadBookBuildConfig(this.root);
    this.filterBin = path.join(this.root, this.config.paths.bookFilterBin);
    this.pandocDataDir = path.join(this.root, this.config.paths.pandocDataDir);
    this.pandocTemplateStamp = path.join(this.root, this.config.paths.pandocTemplateStamp);
    this.daemonLua = path.join(this.root, this.config.paths.warmLatexDaemonLua);
    this.texmfVarDir = path.join(this.root, this.config.paths.texmfVarDir);
    this.cacheRoot = path.join(this.root, this.config.paths.fastPreviewCacheDir);

    for (const meta of manifests) {
      this.registerManifest(meta);
    }
  }

  private registerManifest(meta: Manifest): void {
    const dirName = meta.dir;
    const bookRel = typeof meta.book === "string" ? meta.book : "";
    const bookManifestRel = typeof meta.bookManifest === "string" ? meta.bookManifest : "";
    const pdfRel = typeof meta.pdf === "string" ? meta.pdf : "";
    if (!bookRel || !bookManifestRel || !pdfRel.endsWith(this.config.manifest.debugPdfSuffix)) {
      return;
    }
    const masterMd = path.join(this.root, dirName, bookRel);
    const bookManifest = path.join(this.root, dirName, bookManifestRel);
    if (!fs.existsSync(masterMd) || !fs.existsSync(bookManifest)) {
      return;
    }
    let resolved;
    try {
      resolved = readBookManifest(bookManifest, this.config);
    } catch {
      return;
    }
    const masterText = fs.readFileSync(masterMd, "utf8");
    const isJapanese = needsChapterDivisionFlag(this.config, resolved.stem, masterText);
    const workDir = path.join(this.cacheRoot, resolved.stem);
    fs.mkdirSync(workDir, { recursive: true });
    const ctx: BookContext = {
      dirName,
      stem: resolved.stem,
      masterMd,
      bookManifest,
      debugTex: path.join(this.root, dirName, "build", `${resolved.stem}${this.config.manifest.debugTexSuffix}`),
      buildDir: path.join(this.root, dirName, "build"),
      workDir,
      isJapanese,
      chapters: [],
      chapterByRel: new Map(),
      chapterByReal: new Map(),
      snapshots: new Map(),
      headerMtimes: new Map(),
      headersJsonPath: null,
    };
    this.refreshChapters(ctx);
    this.contexts.set(dirName, ctx);
  }

  private getBins(): { pandocBin: string; lualatexBin: string; texBinDir: string } {
    if (!this.resolvedBins) {
      const pandocBin = resolvePandocBin(this.root);
      const { lualatexBin, texBinDir } = resolveLualatexBin(this.root);
      this.resolvedBins = { pandocBin, lualatexBin, texBinDir };
    }
    return this.resolvedBins;
  }

  private refreshChapters(ctx: BookContext): void {
    let resolved;
    try {
      resolved = readBookManifest(ctx.bookManifest, this.config);
    } catch {
      return;
    }
    const chapters = resolved.chapters;
    if (
      chapters.length === ctx.chapters.length &&
      chapters.every((c, idx) => c === ctx.chapters[idx]) &&
      ctx.chapterByRel.size > 0
    ) {
      return;
    }
    ctx.chapters = chapters;
    ctx.chapterByRel.clear();
    ctx.chapterByReal.clear();
    let chNum = 0;
    for (const rel of chapters) {
      const chPath = path.join(this.root, rel);
      let unnumbered = false;
      if (fs.existsSync(chPath)) {
        try {
          const content = fs.readFileSync(chPath, "utf8");
          const lines = splitLinesKeepEnds(content);
          for (let i = 0; i < Math.min(30, lines.length); i += 1) {
            const parsed = parseHeading(lines[i]);
            if (parsed && parsed.level === 1) {
              unnumbered = parsed.unnumbered;
              break;
            }
          }
          if (!ctx.snapshots.has(rel)) {
            ctx.snapshots.set(rel, lines);
          }
        } catch {
          // Ignore unreadable chapter during discovery.
        }
      }
      if (!unnumbered) chNum += 1;
      const meta: ChapterMeta = {
        relPath: rel,
        slug: path.basename(rel, path.extname(rel)),
        chapterNumber: unnumbered ? 0 : chNum,
        unnumbered,
      };
      ctx.chapterByRel.set(rel, meta);
      try {
        const realRel = path.relative(this.root, fs.realpathSync(chPath)).split(path.sep).join("/");
        if (!realRel.startsWith("..")) {
          ctx.chapterByReal.set(realRel, meta);
        }
      } catch {
        // Broken symlink or missing file.
      }
    }
  }

  private refreshHeadersJson(ctx: BookContext): string {
    let changed = false;
    for (const rel of ctx.chapters) {
      const chPath = path.join(this.root, rel);
      try {
        const mtime = fs.statSync(chPath).mtimeMs;
        if (ctx.headerMtimes.get(rel) !== mtime) {
          changed = true;
          break;
        }
      } catch {
        continue;
      }
    }

    const outPath = path.join(ctx.workDir, "headers.json");
    if (!changed && ctx.headersJsonPath && fs.existsSync(outPath)) {
      return outPath;
    }

    const headers: Record<string, "title" | "number"> = {};
    const newMtimes = new Map<string, number>();
    for (const rel of ctx.chapters) {
      const chPath = path.join(this.root, rel);
      let st: fs.Stats;
      let text: string;
      try {
        st = fs.statSync(chPath);
        text = fs.readFileSync(chPath, "utf8");
      } catch {
        continue;
      }
      newMtimes.set(rel, st.mtimeMs);
      let inFence = false;
      for (const line of text.split(/\r?\n/)) {
        if (line.trimStart().startsWith("```")) {
          inFence = !inFence;
          continue;
        }
        if (inFence) continue;
        const parsed = parseHeading(line);
        if (parsed && parsed.id) {
          headers[parsed.id] = parsed.unnumbered ? "title" : "number";
        }
      }
    }

    fs.mkdirSync(ctx.workDir, { recursive: true });
    fs.writeFileSync(outPath, JSON.stringify(headers), "utf8");
    ctx.headerMtimes = newMtimes;
    ctx.headersJsonPath = outPath;
    return outPath;
  }

  private collectAuxLabels(ctx: BookContext): string {
    const candidates = [
      path.join(ctx.buildDir, `${ctx.stem}-debug.aux`),
      path.join(ctx.buildDir, `${ctx.stem}-preview-master.aux`),
    ];
    const linesOut: string[] = [];
    const seen = new Set<string>();
    for (const aux of candidates) {
      if (!fs.existsSync(aux)) continue;
      try {
        for (const ln of fs.readFileSync(aux, "utf8").split(/\r?\n/)) {
          if (NEWLABEL_RE.test(ln) && !seen.has(ln)) {
            seen.add(ln);
            linesOut.push(ln);
          }
        }
      } catch {
        continue;
      }
      if (linesOut.length > 0) break;
    }
    return linesOut.length > 0 ? `${linesOut.join("\n")}\n` : "";
  }

  private preambleDependencyPaths(ctx: BookContext): string[] {
    const deps = [ctx.masterMd];
    if (fs.existsSync(this.daemonLua)) deps.push(this.daemonLua);
    if (fs.existsSync(this.pandocTemplateStamp)) deps.push(this.pandocTemplateStamp);
    const texDir = path.join(this.root, ctx.dirName, "tex");
    try {
      for (const name of fs.readdirSync(texDir).sort()) {
        if (!name.endsWith(".tex")) continue;
        const full = path.join(texDir, name);
        if (fs.statSync(full).isFile()) deps.push(full);
      }
    } catch {
      // Optional tex/ directory.
    }
    return deps;
  }

  private computeWorkerStamp(ctx: BookContext, labelsTex: string): string {
    const hash = crypto.createHash("sha256");
    hash.update("warm-latex-worker-v1\0");
    hash.update(labelsTex);
    hash.update("\0");
    for (const dep of this.preambleDependencyPaths(ctx)) {
      try {
        const resolved = fs.realpathSync(dep);
        hash.update(resolved);
        hash.update("\0");
        const fileHash = crypto.createHash("sha256").update(fs.readFileSync(resolved)).digest();
        hash.update(fileHash);
        hash.update("\0");
      } catch {
        continue;
      }
    }
    return hash.digest("hex");
  }

  private async extractOrGeneratePreamble(ctx: BookContext): Promise<string> {
    if (fs.existsSync(ctx.debugTex)) {
      const debugMtime = fs.statSync(ctx.debugTex).mtimeMs;
      const depsFresh = this.preambleDependencyPaths(ctx).every((dep) => {
        try {
          return fs.statSync(fs.realpathSync(dep)).mtimeMs <= debugMtime;
        } catch {
          return true;
        }
      });
      if (depsFresh) {
        const tex = fs.readFileSync(ctx.debugTex, "utf8");
        const splitIdx = tex.indexOf("\\begin{document}");
        if (splitIdx >= 0) return tex.slice(0, splitIdx);
      }
    }

    const { pandocBin } = this.getBins();
    fs.mkdirSync(ctx.workDir, { recursive: true });
    const emptyMd = path.join(ctx.workDir, "empty_preamble.md");
    const emptyTex = path.join(ctx.workDir, "empty_preamble.tex");
    fs.writeFileSync(emptyMd, `${fs.readFileSync(ctx.masterMd, "utf8")}\n\n# Placeholder\n`, "utf8");
    const args = [
      `--data-dir=${this.pandocDataDir}`,
      emptyMd,
      "-f",
      "markdown",
      this.config.pandoc.chapterDivisionFlag,
      ...pandocHyperlinkBorderFlags(this.config),
      "--standalone",
      "-o",
      emptyTex,
    ];
    const res = await runCommand(pandocBin, args, { cwd: this.root });
    if (res.code !== 0) {
      throw new Error(`failed to generate preamble via pandoc (${res.code}): ${res.stderr.trim()}`);
    }
    const tex = fs.readFileSync(emptyTex, "utf8");
    const splitIdx = tex.indexOf("\\begin{document}");
    return splitIdx >= 0 ? tex.slice(0, splitIdx) : tex;
  }

  private async ensureFilterAndTemplates(): Promise<void> {
    if (process.env.BOOKLINK_FAST_PREVIEW_SKIP_MAKE === "1") return;
    const needTargets: string[] = [];

    if (!fs.existsSync(this.filterBin)) {
      needTargets.push(this.config.paths.bookFilterBin);
    } else {
      const fMtime = fs.statSync(this.filterBin).mtimeMs;
      const hsInputs: string[] = [];
      const cabalFile = path.join(this.root, "math-project.cabal");
      if (fs.existsSync(cabalFile)) hsInputs.push(cabalFile);
      const bfDir = path.join(this.root, "tools", "book-filter");
      try {
        for (const name of fs.readdirSync(bfDir)) {
          if (name.endsWith(".hs")) hsInputs.push(path.join(bfDir, name));
        }
      } catch {
        // Optional in minimal test roots.
      }
      if (hsInputs.some((p) => fs.statSync(p).mtimeMs > fMtime)) {
        needTargets.push(this.config.paths.bookFilterBin);
      }
    }

    if (!fs.existsSync(this.pandocTemplateStamp)) {
      needTargets.push(this.config.paths.pandocTemplateStamp);
    } else {
      const tMtime = fs.statSync(this.pandocTemplateStamp).mtimeMs;
      const tplInputs: string[] = [];
      const miseToml = path.join(this.root, "mise.toml");
      if (fs.existsSync(miseToml)) tplInputs.push(miseToml);
      const tplDir = path.join(this.root, "tools", "pandoc", "templates");
      try {
        for (const name of fs.readdirSync(tplDir)) {
          const full = path.join(tplDir, name);
          if (fs.statSync(full).isFile()) tplInputs.push(full);
        }
      } catch {
        // Optional in minimal test roots.
      }
      if (tplInputs.some((p) => fs.statSync(p).mtimeMs > tMtime)) {
        needTargets.push(this.config.paths.pandocTemplateStamp);
      }
    }

    if (needTargets.length > 0) {
      const res = await runCommand("make", ["--no-print-directory", ...needTargets], { cwd: this.root });
      if (res.code !== 0) {
        throw new Error(`make ${needTargets.join(" ")} failed (${res.code}): ${res.stderr.trim()}`);
      }
    }
  }

  async ensureWorker(dirName: string): Promise<WarmLatexWorker> {
    const ctx = this.contexts.get(dirName);
    if (!ctx) throw new Error(`unknown book project '${dirName}'`);

    const inflight = this.warming.get(dirName);
    if (inflight) return inflight;

    const task = (async () => {
      await this.ensureFilterAndTemplates();
      const labelsTex = this.collectAuxLabels(ctx);
      const stamp = this.computeWorkerStamp(ctx, labelsTex);
      const existing = this.workers.get(dirName);
      if (existing && existing.alive() && existing.inputStamp === stamp) {
        return existing;
      }
      if (existing) {
        this.workers.delete(dirName);
        await existing.close();
      }
      const { lualatexBin, texBinDir } = this.getBins();
      const preamble = await this.extractOrGeneratePreamble(ctx);
      const daemonLua = fs.existsSync(this.daemonLua)
        ? this.daemonLua
        : path.resolve(import.meta.dirname, "..", "..", "warm_latex_daemon.lua");
      const worker = await WarmLatexWorker.start({
        root: this.root,
        lualatexBin,
        texBinDir,
        texmfVarDir: this.texmfVarDir,
        daemonLua,
        ctx,
        preamble,
        labelsTex,
        inputStamp: stamp,
      });
      this.workers.set(dirName, worker);
      return worker;
    })();

    this.warming.set(dirName, task);
    try {
      return await task;
    } finally {
      if (this.warming.get(dirName) === task) {
        this.warming.delete(dirName);
      }
    }
  }

  async invalidateWorker(dirName: string): Promise<void> {
    const worker = this.workers.get(dirName);
    if (worker) {
      this.workers.delete(dirName);
      await worker.close();
    }
  }

  private resolveChapter(ctx: BookContext, sourceRel: string): ChapterMeta | null {
    this.refreshChapters(ctx);
    const norm = sourceRel.replace(/^\/+/, "");
    const direct = ctx.chapterByRel.get(norm) ?? ctx.chapterByReal.get(norm);
    if (direct) return direct;
    try {
      const realRel = path
        .relative(this.root, fs.realpathSync(path.join(this.root, norm)))
        .split(path.sep)
        .join("/");
      const byReal = ctx.chapterByReal.get(realRel);
      if (byReal) return byReal;
    } catch {
      // Fall back to slug match below.
    }
    const slug = path.basename(norm, path.extname(norm));
    for (const meta of ctx.chapterByRel.values()) {
      if (meta.slug === slug) return meta;
    }
    return null;
  }

  async renderSection(
    dirName: string,
    sourceRel: string,
    dark = false,
    sectionHint: string | null = null,
  ): Promise<FastSectionRenderResult> {
    const tStart = performance.now();
    const ctx = this.contexts.get(dirName);
    if (!ctx) throw new Error(`unknown book project '${dirName}'`);

    const chMeta = this.resolveChapter(ctx, sourceRel);
    if (!chMeta) throw new Error(`source '${sourceRel}' is not a chapter of '${dirName}'`);

    const chFile = path.join(this.root, chMeta.relPath);
    const newLines = splitLinesKeepEnds(fs.readFileSync(chFile, "utf8"));
    const oldLines = ctx.snapshots.get(chMeta.relPath);
    ctx.snapshots.set(chMeta.relPath, newLines);

    const { chapterHeading, spans } = parseChapterSections(newLines);
    const target = chooseEditedSection(oldLines, newLines, spans, sectionHint);

    await this.ensureFilterAndTemplates();
    const { pandocBin, texBinDir } = this.getBins();
    const headersJson = this.refreshHeadersJson(ctx);
    const masterYaml = fs.readFileSync(ctx.masterMd, "utf8");
    const sliceMdText = buildSectionMarkdown(masterYaml, chapterHeading, newLines, target);
    const sectionOnlyText = newLines.slice(target.startLine, target.endLine).join("");
    const withCiteproc = hasCitations(sectionOnlyText);

    fs.mkdirSync(ctx.workDir, { recursive: true });
    const sliceMdPath = path.join(ctx.workDir, "slice.md");
    const rawTexPath = path.join(ctx.workDir, "slice_raw.tex");
    const fragTexPath = path.join(ctx.workDir, "slice_frag.tex");
    fs.writeFileSync(sliceMdPath, sliceMdText, "utf8");

    const tPandoc0 = performance.now();
    const env: NodeJS.ProcessEnv = {
      ...process.env,
      PATH: `${path.dirname(pandocBin)}${path.delimiter}${texBinDir}${path.delimiter}${process.env.PATH ?? ""}`,
      BOOK_FILTER_PREVIEW_HEADERS: headersJson,
      DEPENDENCY_GRAPH_CACHE: path.join(ctx.buildDir, `${ctx.stem}-dependency-graph-layout.cache`),
    };
    const pandocArgs = [
      `--data-dir=${this.pandocDataDir}`,
      sliceMdPath,
      "-f",
      "markdown",
      "--filter",
      this.filterBin,
      ...(withCiteproc ? ["--citeproc"] : []),
      this.config.pandoc.chapterDivisionFlag,
      ...pandocHyperlinkBorderFlags(this.config),
      "-t",
      "latex",
      "-o",
      rawTexPath,
    ];
    const pRes = await runCommand(pandocBin, pandocArgs, { cwd: this.root, env });
    if (pRes.code !== 0) {
      throw new Error(`pandoc/book-filter failed (${pRes.code}): ${pRes.stderr.trim()}`);
    }
    const pandocMs = performance.now() - tPandoc0;

    const rawBodyTex = fs.readFileSync(rawTexPath, "utf8");
    const fragTex = buildSectionTexFragment(rawBodyTex, chMeta.chapterNumber, target);
    fs.writeFileSync(fragTexPath, fragTex, "utf8");

    const worker = await this.ensureWorker(dirName);
    fs.mkdirSync(ctx.buildDir, { recursive: true });
    const relPdf = formatFastPreviewPdfPath(this.config, dirName, ctx.stem, dark);
    const finalPdf = path.join(this.root, relPdf);
    const tmpPdf = path.join(ctx.workDir, `render_out${dark ? "-dark.pdf" : ".pdf"}`);
    fs.rmSync(tmpPdf, { force: true });

    const tTex0 = performance.now();
    const status = await worker.render(fragTexPath, tmpPdf, dark);
    const latexMs = performance.now() - tTex0;

    let size = 0;
    try {
      size = fs.statSync(tmpPdf).size;
    } catch {
      size = 0;
    }
    if (status !== 0 || size < 16) {
      throw new Error(`warm LuaLaTeX fork child failed with status ${status}`);
    }
    const pdfBuf = fs.readFileSync(tmpPdf);
    const tail = pdfBuf.subarray(Math.max(0, pdfBuf.length - 64)).toString("latin1");
    if (!tail.includes("%%EOF")) {
      throw new Error("warm LuaLaTeX fork child produced truncated PDF (missing %%EOF)");
    }

    fs.renameSync(tmpPdf, finalPdf);
    const elapsedMs = performance.now() - tStart;

    return {
      dir: dirName,
      pdf: relPdf,
      chapter: chMeta.slug,
      chapterNumber: chMeta.chapterNumber,
      sectionIndex: target.index,
      sectionNumber: target.numberedOrdinal,
      sectionId: target.sectionId,
      sectionTitle: target.title,
      dark,
      pandocMs: Math.round(pandocMs * 10) / 10,
      latexMs: Math.round(latexMs * 10) / 10,
      elapsedMs: Math.round(elapsedMs * 10) / 10,
    };
  }

  async close(): Promise<void> {
    const closing: Promise<void>[] = [];
    for (const dirName of this.workers.keys()) {
      closing.push(this.invalidateWorker(dirName));
    }
    await Promise.allSettled(closing);
  }
}
