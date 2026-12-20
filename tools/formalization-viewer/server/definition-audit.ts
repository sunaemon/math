#!/usr/bin/env node
// Deterministic inventory/validation; no PDF builds or source edits.
import { createHash } from "node:crypto";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import type { DefinitionRegistry } from "../src/definition-registry.ts";
import { bookDefinitionRegistry } from "./definitions.ts";
import { bookInputFiles, inputStamp } from "./input-stamp.ts";
import type { Manifest } from "./projects.ts";
import { macrosTexPath } from "./repo-version.ts";

const serverDir = path.dirname(fileURLToPath(import.meta.url));
const codeFiles = [
  path.join(serverDir, "definition-audit.ts"),
  path.join(serverDir, "definitions.ts"),
  path.join(serverDir, "definition-source.ts"),
  path.join(serverDir, "mathml.ts"),
  path.join(serverDir, "repo-version.ts"),
  path.join(serverDir, "../src/definition-registry.ts"),
];

function bookAuditStamp(root: string, file: string, project: Manifest): string | null {
  const inputs = bookInputFiles(root, project);
  if (!inputs) return null;
  const auxFiles = [
    path.join(root, project.dir, "build", path.basename(String(project.pdf ?? ""), ".pdf") + ".aux"),
    ...inputs.chapters.map((chapter) => path.join(root, project.dir, "build", path.basename(chapter, ".md") + ".aux")),
  ];
  const raw = inputStamp([
    file,
    inputs.manifest,
    ...inputs.chapters,
    macrosTexPath(root, project.dir),
    ...auxFiles,
    ...codeFiles,
  ]);
  return createHash("sha256").update(`definition-audit-v1\0${project.dir}\0${raw}`).digest("hex");
}

const useCache = process.env.VALIDATE_CACHE !== "0";
const root = process.cwd();
const cacheDir = path.join(root, "build/tool-cache/definitions");
if (useCache) fs.mkdirSync(cacheDir, { recursive: true });
fs.mkdirSync(path.join(root, "build/validation"), { recursive: true });
const directory = fs.mkdtempSync(path.join(root, "build/validation/definitions-"));
const reports = [];
for (const dir of fs.readdirSync(root).sort()) {
  const file = path.join(root, dir, "manifest.json");
  if (!fs.existsSync(file)) continue;
  const project = JSON.parse(fs.readFileSync(file, "utf8")) as Manifest;
  if (typeof project.bookManifest !== "string") continue;
  project.dir ??= dir;
  const stamp = useCache ? bookAuditStamp(root, file, project) : null;
  const cacheFile = path.join(cacheDir, `${dir}.json`);
  let registry: DefinitionRegistry | null = null;
  if (stamp && fs.existsSync(cacheFile)) {
    try {
      const cached = JSON.parse(fs.readFileSync(cacheFile, "utf8")) as {
        stamp?: string;
        registry?: DefinitionRegistry;
      };
      if (cached.stamp === stamp && cached.registry && Array.isArray(cached.registry.diagnostics)) {
        registry = cached.registry;
      }
    } catch {
      registry = null;
    }
  }
  if (!registry) {
    registry = bookDefinitionRegistry(root, project);
    if (stamp && registry.diagnostics.length === 0) {
      const tmp = `${cacheFile}.${process.pid}.tmp`;
      fs.writeFileSync(tmp, JSON.stringify({ stamp, registry }));
      fs.renameSync(tmp, cacheFile);
    }
  }
  const records = Object.values(registry.entries);
  const report = {
    book: dir,
    counts: Object.fromEntries(
      ["term", "notation", "section"].map((kind) => [kind, records.filter((e) => e.kind === kind).length]),
    ),
    diagnostics: registry.diagnostics,
  };
  fs.writeFileSync(path.join(directory, dir + ".json"), JSON.stringify(registry, null, 2) + "\n");
  reports.push(report);
  console.log(
    `${registry.diagnostics.length ? "FAIL" : "PASS"}: ${dir}; ${registry.diagnostics.length} definition diagnostic(s)`,
  );
}
const report = { passed: reports.length > 0 && reports.every((r) => !r.diagnostics.length), books: reports };
fs.writeFileSync(path.join(directory, "report.json"), JSON.stringify(report, null, 2) + "\n");
console.log(`Report: ${path.join(directory, "report.json")}`);
if (!report.passed) process.exitCode = 1;
