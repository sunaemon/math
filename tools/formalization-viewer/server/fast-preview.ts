// Instant single-section live preview service for the formalization viewer.
//
// Directly coordinates file-watch Markdown save events with the in-process
// TypeScript `FastPreviewEngine` (`pandoc --filter build/book-filter` + FIFO
// dispatch to resident post-preamble `LuaLaTeX` `fork()` workers via
// `tools/warm_latex_daemon.lua`), producing `<dir>/build/<stem>-preview-_fast[-dark].pdf`
// in ~100-150 ms while `BookBuilder` asynchronously reconciles the full
// chapter/book PDF and sourcemap in the background.

import fs from "node:fs";
import path from "node:path";

import { loadBookBuildConfig } from "./book-build-config.ts";
import { FastPreviewEngine } from "./fast-preview-engine.ts";
import type { Manifest } from "./projects.ts";

export interface FastPreviewEvent {
  dir: string;
  state: "fast-preview";
  pdf: string;
  chapter: string;
  sectionId: string | null;
  sectionTitle: string;
  dark: boolean;
  elapsedMs: number;
}

interface FastJob {
  dir: string;
  buildPrefix: string;
  masterMd: string;
  triggers: string[];
  texInputs: string[];
}

interface PendingEdit {
  job: FastJob;
  source: string;
}

function triggerPrefixes(root: string, dir: string, sub: string): string[] {
  const prefixes = new Set<string>([`${dir}/${sub}/`]);
  const top = path.join(root, dir, sub);
  const add = (absolute: string, isDir: boolean): void => {
    const rel = path.relative(root, absolute);
    if (rel === "" || rel.startsWith("..") || path.isAbsolute(rel)) return;
    prefixes.add(isDir ? `${rel}/` : rel);
  };
  try {
    add(fs.realpathSync(top), true);
  } catch {
    return [...prefixes];
  }
  const stack = [top];
  while (stack.length) {
    const current = stack.pop()!;
    let entries: fs.Dirent[];
    try {
      entries = fs.readdirSync(current, { withFileTypes: true });
    } catch {
      continue;
    }
    for (const entry of entries) {
      const full = path.join(current, entry.name);
      if (entry.isSymbolicLink()) {
        try {
          const real = fs.realpathSync(full);
          add(real, fs.statSync(real).isDirectory());
        } catch {
          continue;
        }
      } else if (entry.isDirectory()) {
        stack.push(full);
      }
    }
  }
  return [...prefixes];
}

function fastJobFor(root: string, meta: Manifest, debugPdfSuffix: string): FastJob | null {
  const book = typeof meta.book === "string" ? meta.book : "";
  const bookManifest = typeof meta.bookManifest === "string" ? meta.bookManifest : "";
  const pdf = typeof meta.pdf === "string" ? meta.pdf : "";
  if (!book || !bookManifest || !pdf.endsWith(debugPdfSuffix)) return null;
  const triggers: string[] = [];
  for (const [sub, exts] of Object.entries(meta.served ?? {})) {
    if (sub === "build" || sub.startsWith("build/")) continue;
    if (Array.isArray(exts) && exts.includes("md")) {
      triggers.push(...triggerPrefixes(root, meta.dir, sub));
    }
  }
  if (triggers.length === 0) return null;
  return {
    dir: meta.dir,
    buildPrefix: `${meta.dir}/`,
    masterMd: `${meta.dir}/${book.replace(/^\/+/, "")}`,
    triggers,
    texInputs: triggerPrefixes(root, meta.dir, "tex"),
  };
}

export class FastPreviewService {
  private readonly root: string;
  private readonly enabled: boolean;
  private readonly debounceMs: number;
  private readonly jobs: FastJob[];
  private readonly engine: FastPreviewEngine;
  private readonly log: (msg: string) => void;
  private readonly onPreview: (event: FastPreviewEvent) => void;
  private readonly selections = new Map<string, string>();
  private readonly warmed = new Set<string>();
  private readonly pendingEdits = new Map<string, PendingEdit>();
  private timer: ReturnType<typeof setTimeout> | null = null;
  private microtaskQueued = false;
  private rendering = false;
  private shuttingDown = false;

  constructor(
    root: string,
    manifests: Manifest[],
    log: (msg: string) => void = (m) => process.stderr.write(`${m}\n`),
    onPreview: (event: FastPreviewEvent) => void = () => {},
  ) {
    this.root = fs.realpathSync(root);
    this.log = log;
    this.onPreview = onPreview;
    const autoBuildOn = (process.env.BOOKLINK_AUTOBUILD ?? "1") !== "0";
    const fastOn = (process.env.BOOKLINK_FAST_PREVIEW ?? "1") !== "0";
    this.enabled = autoBuildOn && fastOn;
    // FileWatcher (`watchexec --debounce 20ms`) already coalesces multi-write file
    // saves before emitting events, so default to 0ms (microtask coalescing across
    // synchronous symlink-alias notifications) instead of double-debouncing.
    const ms = Number.parseInt(process.env.BOOKLINK_FAST_PREVIEW_DEBOUNCE_MS ?? "", 10);
    this.debounceMs = Number.isFinite(ms) && ms >= 0 ? ms : 0;
    const cfg = loadBookBuildConfig(this.root);
    this.jobs = manifests
      .map((m) => fastJobFor(this.root, m, cfg.manifest.debugPdfSuffix))
      .filter((j): j is FastJob => j !== null);
    this.engine = new FastPreviewEngine(this.root, manifests);
  }

  setSelection(session: string, pdf: string): void {
    if (!this.enabled || !pdf) return;
    this.selections.set(session, pdf);
    const job = this.jobs.find((j) => pdf.startsWith(j.buildPrefix));
    if (job && !this.warmed.has(job.dir)) {
      this.warmed.add(job.dir);
      void this.engine.ensureWorker(job.dir).catch((err: Error) => {
        this.warmed.delete(job.dir);
        this.log(`fast-preview: warm failed for ${job.dir}: ${err.message}`);
      });
    }
  }

  clearSelection(session: string): void {
    this.selections.delete(session);
  }

  notify(rel: string): void {
    if (!this.enabled || this.shuttingDown) return;
    const isTexInput = /\.(?:tex|bib|csl)$/.test(rel);
    for (const job of this.jobs) {
      if (rel === job.masterMd || (isTexInput && job.texInputs.some((t) => rel.startsWith(t)))) {
        this.warmed.delete(job.dir);
        void this.engine.invalidateWorker(job.dir).catch(() => {});
      }
    }
    if (!rel.endsWith(".md")) return;
    for (const job of this.jobs) {
      if (rel === job.masterMd) continue;
      if (!job.triggers.some((t) => rel.startsWith(t))) continue;
      // Render only for books currently open in at least one viewer tab.
      const activeSels = [...this.selections.values()].filter((p) => p.startsWith(job.buildPrefix));
      if (activeSels.length === 0) continue;
      this.pendingEdits.set(job.dir, { job, source: rel });
    }
    if (this.pendingEdits.size > 0) this.schedule();
  }

  private schedule(): void {
    if (this.debounceMs <= 0) {
      if (this.microtaskQueued || this.rendering) return;
      this.microtaskQueued = true;
      queueMicrotask(() => {
        this.microtaskQueued = false;
        void this.drain();
      });
      return;
    }
    if (this.timer) clearTimeout(this.timer);
    this.timer = setTimeout(() => {
      this.timer = null;
      void this.drain();
    }, this.debounceMs);
  }

  private async drain(): Promise<void> {
    if (this.rendering || this.shuttingDown) return;
    this.rendering = true;
    try {
      while (this.pendingEdits.size > 0 && !this.shuttingDown) {
        const firstKey = this.pendingEdits.keys().next().value;
        if (firstKey === undefined) break;
        const edit = this.pendingEdits.get(firstKey)!;
        this.pendingEdits.delete(firstKey);

        const sels = [...this.selections.values()].filter((p) => p.startsWith(edit.job.buildPrefix));
        if (sels.length === 0) continue;
        // Skip only when every tab on this book explicitly selected the unannotated release PDF.
        const wantsAnnotatedOrPreview = sels.some((p) => p.includes("-debug") || p.includes("-preview-"));
        if (!wantsAnnotatedOrPreview) continue;

        const darkModes = new Set<boolean>(sels.map((p) => p.endsWith("-dark.pdf")));
        for (const dark of darkModes) {
          if (this.shuttingDown) break;
          try {
            const res = await this.engine.renderSection(edit.job.dir, edit.source, dark);
            this.log(
              `fast-preview: ${edit.job.dir} ${res.chapter}#${res.sectionId ?? "intro"} -> ${res.pdf} (${res.elapsedMs} ms)`,
            );
            this.onPreview({
              dir: edit.job.dir,
              state: "fast-preview",
              pdf: res.pdf,
              chapter: res.chapter,
              sectionId: res.sectionId,
              sectionTitle: res.sectionTitle,
              dark: res.dark,
              elapsedMs: res.elapsedMs,
            });
          } catch (err) {
            this.log(`fast-preview: ${edit.job.dir} error: ${(err as Error).message}`);
          }
        }
      }
    } finally {
      this.rendering = false;
      if (this.pendingEdits.size > 0 && !this.shuttingDown) this.schedule();
    }
  }

  async shutdown(): Promise<void> {
    this.shuttingDown = true;
    if (this.timer) clearTimeout(this.timer);
    this.timer = null;
    this.pendingEdits.clear();
    this.selections.clear();
    this.warmed.clear();
    await this.engine.close();
  }
}
