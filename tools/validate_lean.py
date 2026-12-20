#!/usr/bin/env python3
"""Run incremental Lake builds and summarize only this invocation's diagnostics.

Use make validate-lean LEAN_PROJECTS=polish-space
LEAN_MODULES=PolishSpaceBook.Module for an iteration, omitting LEAN_MODULES
for the complete project's default targets. No cache download is requested.
Successful warning-free runs are cached against the exact source, configuration,
and compiled .olean/.ilean stamps; pass --no-cache or VALIDATE_CACHE=0 to force.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
import time
import tomllib
from pathlib import Path

import latex_lock

CACHE_SCHEMA = 1


def _atomic_write_json(path: Path, payload: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    tmp = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as stream:
            json.dump(payload, stream, ensure_ascii=False, separators=(",", ":"))
        tmp.chmod(0o644)
        tmp.replace(path)
    finally:
        tmp.unlink(missing_ok=True)


def _file_sha256(path: Path, memo: dict[str, dict]) -> str:
    key = str(path.resolve())
    stat = path.stat()
    stamp = [stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns]
    entry = memo.get(key)
    if isinstance(entry, dict) and entry.get("stamp") == stamp and isinstance(entry.get("sha256"), str):
        return entry["sha256"]
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    memo[key] = {"stamp": stamp, "sha256": digest}
    return digest


def project_validation_fingerprint(project: Path, modules: list[str], memo: dict[str, dict]) -> str | None:
    """Return a content+artifact fingerprint if compiled outputs exist, else None."""
    lib_root = project / ".lake" / "build" / "lib" / "lean"
    if not lib_root.is_dir():
        return None
    lakefile = project / "lakefile.toml"
    if not lakefile.is_file():
        return None
    config = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    dedup_modules = list(dict.fromkeys(modules))

    digest = hashlib.sha256(f"validate-lean-v{CACHE_SCHEMA}\0".encode())
    digest.update(Path(__file__).read_bytes() + b"\0")
    digest.update(json.dumps(dedup_modules).encode() + b"\0")

    for name in ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"):
        cfg = project / name
        if cfg.is_file():
            digest.update(name.encode() + b"\0" + _file_sha256(cfg, memo).encode() + b"\0")

    lean_sources: list[tuple[Path, Path]] = []
    for lib in config.get("lean_lib", []):
        src_dir = project / lib.get("srcDir", ".")
        if not src_dir.is_dir():
            continue
        for src in sorted(src_dir.rglob("*.lean")):
            if src.is_file():
                rel = src.relative_to(src_dir).with_suffix("")
                lean_sources.append((src, rel))

    if not lean_sources:
        return None

    for src, rel in lean_sources:
        olean = (lib_root / rel).with_suffix(".olean")
        if not olean.is_file() and not dedup_modules:
            return None
        digest.update(str(rel).encode() + b"\0" + _file_sha256(src, memo).encode() + b"\0")

    for mod in dedup_modules:
        rel = Path(*mod.split("."))
        if not (lib_root / rel).with_suffix(".olean").is_file():
            return None

    artifact_entries: list[tuple[str, int, int, int]] = []
    stack = [str(lib_root)]
    while stack:
        with os.scandir(stack.pop()) as children:
            for entry in children:
                if entry.is_dir(follow_symlinks=False):
                    stack.append(entry.path)
                elif entry.name.endswith((".olean", ".ilean", ".olean.private", ".olean.server")):
                    st = entry.stat()
                    artifact_entries.append((entry.path, st.st_size, st.st_mtime_ns, st.st_ctime_ns))
    if not artifact_entries:
        return None
    for item in sorted(artifact_entries):
        digest.update(repr(item).encode() + b"\0")
    return digest.hexdigest()


def select_projects(root: Path, names: list[str], modules: list[str]) -> list[Path]:
    available = {path.parent.name: path.parent for path in root.glob("*/lakefile.toml")}
    unknown = set(names) - available.keys()
    if unknown:
        raise ValueError(f"unknown Lean projects: {', '.join(sorted(unknown))}")
    projects = [available[name] for name in dict.fromkeys(names)] if names else list(available.values())
    if not projects:
        raise ValueError("no Lean projects found")
    if modules and len(projects) != 1:
        raise ValueError("module checks require exactly one LEAN_PROJECTS entry")
    for module in modules:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", module):
            raise ValueError(f"invalid module name: {module}")
        project = projects[0]
        config = tomllib.loads((project / "lakefile.toml").read_text())
        source = Path(*module.split(".")).with_suffix(".lean")
        if not any((project / lib.get("srcDir", ".") / source).is_file() for lib in config.get("lean_lib", [])):
            raise ValueError(f"module source not found in {project}: {module}")
    return projects


def run_build(project: Path, modules: list[str], directory: Path) -> dict:
    log = directory / f"{project.name}.lean-build.log"
    command = ["lake", "build", *dict.fromkeys(modules)]
    print(f"Checking {project}: {', '.join(modules) if modules else 'default targets'}", flush=True)
    started = time.monotonic()
    with log.open("w") as output:
        result = subprocess.run(command, cwd=project, stdout=output, stderr=subprocess.STDOUT, check=False)
    issues = []
    for number, line in enumerate(log.read_text(errors="replace").splitlines(), 1):
        # Lake replays cached Lean warnings as well as reporting new ones.
        if re.search(r"\b(?:warning|error):|^⚠", line, re.IGNORECASE):
            issues.append({"file": str(log), "line": number, "text": line})
    return {
        "command": command,
        "cwd": str(project),
        "exit_code": result.returncode,
        "seconds": round(time.monotonic() - started, 2),
        "log": str(log),
        "issues": issues,
        "passed": result.returncode == 0 and not issues,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", action="append", default=[])
    parser.add_argument("--module", action="append", default=[])
    parser.add_argument("--no-cache", action="store_true", help="bypass the validation stamp cache")
    args = parser.parse_args(argv)
    try:
        projects = select_projects(Path("."), args.project, args.module)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    use_cache = not args.no_cache and os.environ.get("VALIDATE_CACHE", "1") != "0"
    cache_dir = Path("build/tool-cache/validate-lean")
    memo_path = cache_dir / "file-digests.json"
    stamps_path = cache_dir / "passed.json"

    lock = Path("build/.lean-validation.lock")
    latex_lock.acquire_lock(lock, ["validate-lean"])
    try:
        memo: dict[str, dict] = {}
        stamps: dict[str, str] = {}
        if use_cache:
            try:
                loaded_memo = json.loads(memo_path.read_text(encoding="utf-8"))
                if isinstance(loaded_memo, dict):
                    memo = loaded_memo
            except (OSError, ValueError):
                pass
            try:
                loaded_stamps = json.loads(stamps_path.read_text(encoding="utf-8"))
                if isinstance(loaded_stamps, dict):
                    stamps = loaded_stamps
            except (OSError, ValueError):
                pass

        output = Path("build/validation")
        output.mkdir(parents=True, exist_ok=True)
        directory = Path(tempfile.mkdtemp(prefix="lean-", dir=output))
        report = {"phase": "lean", "passed": False, "commands": [], "issues": []}
        try:
            for project in projects:
                cache_key = f"{project.resolve()}::{','.join(dict.fromkeys(args.module))}"
                before_fp = project_validation_fingerprint(project, args.module, memo) if use_cache else None
                if use_cache and before_fp is not None and stamps.get(cache_key) == before_fp:
                    log = directory / f"{project.name}.lean-build.log"
                    log.write_text("Cached warning-free Lake validation reused.\n", encoding="utf-8")
                    target_desc = ", ".join(args.module) if args.module else "default targets"
                    print(f"Checking {project}: {target_desc} (cached)", flush=True)
                    result = {
                        "command": ["lake", "build", *dict.fromkeys(args.module)],
                        "cwd": str(project),
                        "exit_code": 0,
                        "seconds": 0.0,
                        "log": str(log),
                        "issues": [],
                        "passed": True,
                        "cached": True,
                    }
                else:
                    result = run_build(project, args.module, directory)
                    if use_cache and result["passed"]:
                        after_fp = project_validation_fingerprint(project, args.module, memo)
                        if after_fp is not None:
                            stamps[cache_key] = after_fp
                report["commands"].append(result)
                report["issues"].extend(result["issues"])
            report["passed"] = all(result["passed"] for result in report["commands"])
            if use_cache:
                try:
                    _atomic_write_json(memo_path, memo)
                    _atomic_write_json(stamps_path, stamps)
                except OSError:
                    pass
        except OSError as error:
            report["issues"].append({"text": str(error)})
        path = directory / "report.json"
        path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
        seconds = sum(result["seconds"] for result in report["commands"])
        cached_note = " (cached)" if report["commands"] and all(c.get("cached") for c in report["commands"]) else ""
        print(
            f"{'PASS' if report['passed'] else 'FAIL'}: lean; {seconds:.2f}s{cached_note}; "
            f"{len(report['issues'])} diagnostic(s)"
        )
        for issue in report["issues"][:12]:
            print(f"  {issue.get('file', '')}:{issue.get('line', '')}: {issue['text']}")
        for result in report["commands"]:
            if result["exit_code"]:
                print(f"  lake exited {result['exit_code']}: {result['log']}")
                print("\n".join(Path(result["log"]).read_text(errors="replace").splitlines()[-12:]))
        print(f"Report: {path}")
        return 0 if report["passed"] else 1
    finally:
        latex_lock.release_lock(lock)


if __name__ == "__main__":
    raise SystemExit(main())
