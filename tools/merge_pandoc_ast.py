"""Stateless Pandoc JSON AST combiner + streaming book-filter pipeline.

GNU Make builds each chapter's Pandoc JSON AST (`build/pandoc-ast/<input>.json`) as a
first-class target in the Makefile dependency graph (`make -j` parallelizes chapter
parsing and rebuilds only edited chapters). This script merges those pre-parsed JSON
ASTs in order—preserving left-biased metadata precedence and Pandoc's cross-chapter
auto-identifier deduplication—and streams the combined AST through `build/book-filter`
into `pandoc -f json`.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shlex
import subprocess
import tempfile
from pathlib import Path
from typing import Any

EXPLICIT_HEADER_ID_RE = re.compile(r"^(#{1,6})\s+.*?\{[^{}]*#([^\s{}]+)[^{}]*\}\s*$")
FENCE_RE = re.compile(r"^\s*(`{3,}|~{3,})")


def collect_explicit_header_ids(md_path: Path | None) -> set[str]:
    """Return header identifiers explicitly written as `{#id}` in `md_path`."""
    if md_path is None or not md_path.is_file():
        return set()
    explicit: set[str] = set()
    fence_char = ""
    fence_len = 0
    for line in md_path.read_text(encoding="utf-8", errors="replace").splitlines():
        fm = FENCE_RE.match(line)
        if fm:
            token = fm.group(1)
            if not fence_char:
                fence_char = token[0]
                fence_len = len(token)
                continue
            if token[0] == fence_char and len(token) >= fence_len:
                fence_char = ""
                fence_len = 0
                continue
        if fence_char:
            continue
        hm = EXPLICIT_HEADER_ID_RE.match(line)
        if hm:
            explicit.add(hm.group(2))
    return explicit


def _dedup_auto_header_ids(blocks: list[Any], seen_ids: set[str], explicit_ids: set[str]) -> None:
    """Replicate Pandoc's cross-file `uniqueIdent` on auto-generated Header IDs.

    Explicit `{#id}` attributes are left untouched so `book-filter` continues to
    reject accidental duplicate explicit section anchors across chapters.
    """
    for block in blocks:
        if not isinstance(block, dict):
            continue
        t = block.get("t")
        c = block.get("c")
        if t == "Header" and isinstance(c, list) and len(c) == 3 and isinstance(c[1], list) and len(c[1]) >= 1:
            ident = c[1][0]
            if isinstance(ident, str) and ident:
                if ident not in explicit_ids and ident in seen_ids:
                    suffix = 1
                    while f"{ident}-{suffix}" in seen_ids:
                        suffix += 1
                    ident = f"{ident}-{suffix}"
                    c[1][0] = ident
                seen_ids.add(ident)
        elif t in ("Div", "BlockQuote") and isinstance(c, list):
            inner = c[1] if t == "Div" and len(c) == 2 else c
            if isinstance(inner, list):
                _dedup_auto_header_ids(inner, seen_ids, explicit_ids)


def source_for_ast_path(ast_path: Path) -> Path | None:
    """Infer original `.md` path from `build/pandoc-ast/<rel.md>.json` when present."""
    s = ast_path.as_posix()
    marker = "pandoc-ast/"
    idx = s.find(marker)
    if idx >= 0 and s.endswith(".json"):
        candidate = Path(s[idx + len(marker) : -len(".json")])
        if candidate.is_file():
            return candidate
    return None


def extract_metadata_args(writer_args: list[str]) -> tuple[list[str], list[str]]:
    """Split reader-phase `--metadata-file` flags out of `writer_args` so filters see them."""
    meta_file_args: list[str] = []
    remaining: list[str] = []
    i = 0
    while i < len(writer_args):
        arg = writer_args[i]
        if arg.startswith("--metadata-file="):
            meta_file_args.append(arg)
        elif arg == "--metadata-file" and i + 1 < len(writer_args):
            meta_file_args.extend([arg, writer_args[i + 1]])
            i += 1
        else:
            remaining.append(arg)
        i += 1
    return meta_file_args, remaining


def merge_ast_files(
    ast_paths: list[Path],
    md_sources: list[Path | None] | None = None,
    fallback_meta: dict[str, Any] | None = None,
) -> bytes:
    if not ast_paths:
        raise ValueError("at least one Pandoc AST JSON file is required")
    sources = md_sources if md_sources is not None else [source_for_ast_path(p) for p in ast_paths]
    api: Any = None
    merged_meta: dict[str, Any] = {}
    all_blocks: list[Any] = []
    seen_ids: set[str] = set()

    if len(ast_paths) != len(sources):
        raise ValueError("ast_paths and md_sources must have equal length")
    for ast_path, md_src in zip(ast_paths, sources):
        doc = json.loads(ast_path.read_bytes())
        if api is None:
            api = doc["pandoc-api-version"]
        meta = doc.get("meta")
        if isinstance(meta, dict):
            # Pandoc's `Meta` Semigroup (`M.union`) is left-biased.
            for k, v in meta.items():
                merged_meta.setdefault(k, v)
        blocks = doc.get("blocks", [])
        if isinstance(blocks, list) and blocks:
            _dedup_auto_header_ids(blocks, seen_ids, collect_explicit_header_ids(md_src))
            all_blocks.extend(blocks)

    if fallback_meta:
        # In Pandoc, document YAML metadata blocks take precedence over `--metadata-file`.
        for k, v in fallback_meta.items():
            merged_meta.setdefault(k, v)

    combined = {"pandoc-api-version": api, "meta": merged_meta, "blocks": all_blocks}
    return json.dumps(combined, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pandoc", default="pandoc", help="Pandoc executable")
    parser.add_argument("--data-dir", type=Path, help="Pandoc --data-dir path")
    parser.add_argument("--writer-format", default="latex")
    parser.add_argument("--filter", dest="filter_bin", type=Path, help="Pandoc JSON filter executable")
    parser.add_argument("--ast", dest="asts", type=Path, action="append", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("writer_args", nargs=argparse.REMAINDER, help="Extra Pandoc writer args after --")
    args = parser.parse_args(argv)

    writer_args = list(args.writer_args)
    if writer_args and writer_args[0] == "--":
        writer_args = writer_args[1:]

    pandoc_cmd = shlex.split(args.pandoc)
    if args.data_dir is not None and not any(arg.startswith("--data-dir") for arg in pandoc_cmd):
        pandoc_cmd.append(f"--data-dir={args.data_dir}")

    meta_file_args, writer_args = extract_metadata_args(writer_args)
    fallback_meta: dict[str, Any] | None = None
    if meta_file_args:
        meta_res = subprocess.run(
            [*pandoc_cmd, "-f", "markdown", "-t", "json", *meta_file_args],
            input=b"",
            capture_output=True,
            check=False,
        )
        if meta_res.returncode != 0:
            os.write(2, meta_res.stderr)
            return meta_res.returncode
        parsed_meta = json.loads(meta_res.stdout).get("meta")
        if isinstance(parsed_meta, dict):
            fallback_meta = parsed_meta

    merged_json = merge_ast_files(args.asts, fallback_meta=fallback_meta)

    args.out.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{args.out.name}.", dir=args.out.parent)
    os.close(fd)
    tmp_out = Path(tmp_name)

    writer_cmd = [*pandoc_cmd, "-f", "json", "-t", args.writer_format, *writer_args, "-o", str(tmp_out)]

    try:
        if args.filter_bin is not None:
            filter_proc = subprocess.Popen(
                [str(args.filter_bin.resolve()), args.writer_format],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
            )
            assert filter_proc.stdin is not None and filter_proc.stdout is not None
            writer_proc = subprocess.Popen(writer_cmd, stdin=filter_proc.stdout)
            filter_proc.stdout.close()
            try:
                filter_proc.stdin.write(merged_json)
            except BrokenPipeError:
                pass
            finally:
                filter_proc.stdin.close()
            filter_rc = filter_proc.wait()
            writer_rc = writer_proc.wait()
            if filter_rc != 0:
                return filter_rc
            if writer_rc != 0:
                return writer_rc
        else:
            res = subprocess.run(writer_cmd, input=merged_json, check=False)
            if res.returncode != 0:
                return res.returncode

        tmp_out.chmod(0o644)
        tmp_out.replace(args.out)
        return 0
    finally:
        tmp_out.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main())
