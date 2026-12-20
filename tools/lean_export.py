"""Shared Lean evidence transport for chapter checks and legacy clients.

BOOK_LEAN_EXPORT is the current wire prefix. SORT_PILOT remains accepted only
for clients which have not migrated; no sort vocabulary is imported here.
"""

import json
import os
import re
import shutil
import subprocess
import tempfile
from contextlib import contextmanager
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PREFIXES = ("BOOK_LEAN_EXPORT ", "SORT_PILOT ")


_CACHE = None
_BATCH_EXECUTOR = None


@contextmanager
def cached_probes(cache):
    global _CACHE
    previous = _CACHE
    _CACHE = cache
    try:
        yield cache
    finally:
        _CACHE = previous


DEFAULT_PROJECT = "polish-space"


@contextmanager
def parallel_exports(pool):
    global _BATCH_EXECUTOR
    previous_batch = _BATCH_EXECUTOR
    previous_single = export_uncached
    pool_project = getattr(pool, "project", None)

    def _matches_pool(project: str) -> bool:
        return not isinstance(pool_project, str) or pool_project == project

    def pooled_single(source: str, *, project: str = DEFAULT_PROJECT) -> dict:
        if os.environ.get("BOOK_LEAN_EXPORT_BACKEND", "auto") != "auto" or not _matches_pool(project):
            return previous_single(source, project=project)
        return pool.export_one(source)

    def pooled_batch(sources: list[str], *, project: str = DEFAULT_PROJECT):
        if os.environ.get("BOOK_LEAN_EXPORT_BACKEND", "auto") != "auto" or not _matches_pool(project):
            return _sequential_uncached(sources, previous_single, project=project)
        return pool.export_many(sources)

    globals()["export_uncached"] = pooled_single
    _BATCH_EXECUTOR = pooled_batch
    try:
        yield pool
    finally:
        globals()["export_uncached"] = previous_single
        _BATCH_EXECUTOR = previous_batch


def cache_active():
    return _CACHE is not None


def active_cache():
    return _CACHE


def cache_provenance():
    return dict(_CACHE.last) if _CACHE is not None and _CACHE.last else None


def _sequential_uncached(sources: list[str], runner=None, *, project: str = DEFAULT_PROJECT):
    fn = export_uncached if runner is None else runner
    results = []
    for source in sources:
        try:
            results.append(fn(source, project=project))
        except ValueError as error:
            results.append(error)
    return results


def export_many_uncached(sources: list[str], *, project: str = DEFAULT_PROJECT):
    if not sources:
        return []
    if _BATCH_EXECUTOR is not None and os.environ.get("BOOK_LEAN_EXPORT_BACKEND", "auto") == "auto":
        return _BATCH_EXECUTOR(sources, project=project)
    return _sequential_uncached(sources, project=project)


def export_many(sources: list[str], *, project: str = DEFAULT_PROJECT):
    if not sources:
        return []
    if _CACHE is None:
        return [(res, None) for res in export_many_uncached(sources, project=project)]
    outcomes = [None] * len(sources)
    miss_indices = []
    miss_sources = []
    for idx, source in enumerate(sources):
        hit, origin = _CACHE.lookup(source)
        if hit is not None:
            outcomes[idx] = (hit, dict(origin))
        else:
            miss_indices.append(idx)
            miss_sources.append(source)
    if miss_sources:
        executed = export_many_uncached(miss_sources, project=project)
        for idx, source, result in zip(miss_indices, miss_sources, executed, strict=True):
            if isinstance(result, ValueError):
                outcomes[idx] = (result, None)
            else:
                origin = _CACHE.store(source, result)
                outcomes[idx] = (result, dict(origin))
    return outcomes


def export(source: str, *, project: str = DEFAULT_PROJECT) -> dict:
    if _CACHE is not None:
        return _CACHE.run(source, lambda: export_uncached(source, project=project))
    return export_uncached(source, project=project)


def export_uncached(source: str, *, project: str = DEFAULT_PROJECT) -> dict:
    backend = os.environ.get("BOOK_LEAN_EXPORT_BACKEND", "auto")
    if backend not in {"auto", "server", "subprocess"}:
        raise ValueError("Unknown BOOK_LEAN_EXPORT_BACKEND")
    from lean_export_server import export_if_running, resolve_project

    canonical_project, project_dir = resolve_project(project)
    if backend != "subprocess":
        try:
            result = export_if_running(source, project=canonical_project)
        except PermissionError as error:
            if backend == "server":
                raise RuntimeError("This sandbox cannot access the Lean export daemon socket") from error
            result = None
        if result is not None:
            return result
        if backend == "server":
            raise RuntimeError("Lean export daemon is not running; start tools/lean_export_server.py serve")
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    with tempfile.TemporaryDirectory(prefix="book-lean-export-") as directory:
        path = Path(directory) / "Export.lean"
        path.write_text(source)
        result = subprocess.run(
            [lake, "env", "lean", str(path)], cwd=project_dir, capture_output=True, text=True, check=False
        )
    return parse_export_result(result)


def parse_export_result(result) -> dict:
    if result.returncode or re.search(r"\bwarning:", result.stdout + result.stderr):
        diagnostics = "\n".join(
            line for line in (result.stdout + result.stderr).splitlines() if not line.startswith(PREFIXES)
        )
        if re.search(
            r"object file .* of module .* does not exist|Imports are out of date and must be rebuilt", diagnostics
        ):
            raise RuntimeError(
                "Lean dependency unavailable; finish the Lake build before inspecting expressions:\n" + diagnostics
            )
        raise ValueError("Lean adapter/export failed:\n" + diagnostics)
    records = {}
    for line in result.stdout.splitlines():
        if line.startswith(PREFIXES):
            record = json.loads(line.split(" ", 1)[1])
            records[record["declaration"]] = record
    if not records:
        raise ValueError("Lean produced no evidence")
    return records
