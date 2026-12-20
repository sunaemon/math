// Shared Pandoc and book-manifest configuration reader (Single Source of Truth
// shared with Makefile, tools/book_manifest.py, tools/books_mk.py, and
// tools/enable_booklink_highlight.py via tools/book-build-config.json).

import fs from "node:fs";
import path from "node:path";

export interface BookBuildConfig {
  paths: {
    pandocDataDir: string;
    pandocTemplateStamp: string;
    bookFilterBin: string;
    fastPreviewCacheDir: string;
    texmfVarDir: string;
    warmLatexDaemonLua: string;
  };
  manifest: {
    glob: string;
    stemPattern: string;
    sourceTemplate: string;
    debugPdfSuffix: string;
    debugTexSuffix: string;
    fastPreviewPdfTemplate: string;
  };
  pandoc: {
    chapterDivisionFlag: string;
    chapterDivisionDocumentClasses: string[];
    chapterDivisionStemSuffixes: string[];
    boxlinks: boolean;
    hyperrefBorderOptions: string[];
  };
}

export interface ResolvedBookManifest {
  stem: string;
  source: string;
  chapters: string[];
}

const FALLBACK_CONFIG_PATH = path.resolve(import.meta.dirname, "..", "..", "book-build-config.json");
const DOCUMENTCLASS_RE = /^documentclass:\s*['"]?([A-Za-z0-9_-]+)['"]?\s*$/m;

export function loadBookBuildConfig(root?: string): BookBuildConfig {
  const candidate = root ? path.join(root, "tools", "book-build-config.json") : FALLBACK_CONFIG_PATH;
  const configPath = fs.existsSync(candidate) ? candidate : FALLBACK_CONFIG_PATH;
  return JSON.parse(fs.readFileSync(configPath, "utf8")) as BookBuildConfig;
}

export function pandocHyperlinkBorderFlags(config: BookBuildConfig): string[] {
  const flags: string[] = [];
  if (config.pandoc.boxlinks) {
    flags.push("-V", "boxlinks=true");
  }
  for (const opt of config.pandoc.hyperrefBorderOptions) {
    flags.push("-V", `hyperrefoptions=${opt}`);
  }
  return flags;
}

export function needsChapterDivisionFlag(config: BookBuildConfig, stem: string, masterText: string): boolean {
  for (const suffix of config.pandoc.chapterDivisionStemSuffixes) {
    if (stem.endsWith(suffix)) return true;
  }
  const match = DOCUMENTCLASS_RE.exec(masterText);
  if (match && config.pandoc.chapterDivisionDocumentClasses.includes(match[1])) {
    return true;
  }
  return false;
}

export function formatFastPreviewPdfPath(
  config: BookBuildConfig,
  dirName: string,
  stem: string,
  dark: boolean,
): string {
  const suffix = dark ? "-dark.pdf" : ".pdf";
  return config.manifest.fastPreviewPdfTemplate
    .replace("{dir}", dirName)
    .replace("{stem}", stem)
    .replace("{suffix}", suffix);
}

export function readBookManifest(
  manifestPath: string,
  config: BookBuildConfig = loadBookBuildConfig(),
): ResolvedBookManifest {
  const stem = path.basename(manifestPath, path.extname(manifestPath));
  const stemRe = new RegExp(config.manifest.stemPattern);
  if (!stemRe.test(stem)) {
    throw new Error(`book stem must match ${config.manifest.stemPattern}: ${manifestPath}`);
  }

  let rawText: string;
  try {
    rawText = fs.readFileSync(manifestPath, "utf8");
  } catch (err) {
    throw new Error(`manifest does not exist: ${manifestPath} (${(err as Error).message})`);
  }

  let data: unknown;
  try {
    data = JSON.parse(rawText);
  } catch (err) {
    throw new Error(`invalid JSON in ${manifestPath}: ${(err as Error).message}`);
  }

  if (data === null || typeof data !== "object" || Array.isArray(data)) {
    throw new Error("manifest root must be an object");
  }
  const record = data as Record<string, unknown>;
  if (typeof record.source !== "string") {
    throw new Error("source must be a string");
  }
  if (!Array.isArray(record.chapters) || !record.chapters.every((item): item is string => typeof item === "string")) {
    throw new Error("chapters must be a list of strings");
  }
  const sourceStem = path.basename(record.source, path.extname(record.source));
  if (sourceStem !== stem || path.extname(record.source) !== ".md") {
    throw new Error(`${manifestPath}: source file must be named ${stem}.md, got ${record.source}`);
  }

  return {
    stem,
    source: record.source,
    chapters: [...record.chapters],
  };
}
