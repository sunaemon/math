"""Stateless Prettier file-discovery runner delegating caching to Prettier's own `--cache`.

Prunes multi-gigabyte ignored directories (`.lake/`, `build/`, `.texlive/`), symlinks,
and non-Prettier source/binary extensions at `os.scandir` time (~3 ms) instead of
letting Prettier's `fast-glob` walk 30+ GB on `prettier .`. Caching is owned solely by
Prettier's built-in `--cache` (disabled automatically when `VALIDATE_CACHE=0`).
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
from pathlib import Path

SKIP_DIRS = frozenset(
    {
        ".git",
        ".lake",
        ".texlive",
        "build",
        "dist",
        "dist-newstyle",
        "node_modules",
        "__pycache__",
        ".ruff_cache",
        "vendor",
    }
)

SKIP_EXTS = frozenset(
    {
        ".bib",
        ".csl",
        ".gif",
        ".gz",
        ".hs",
        ".icc",
        ".ico",
        ".jpeg",
        ".jpg",
        ".latex",
        ".lean",
        ".lua",
        ".otf",
        ".pdf",
        ".png",
        ".po",
        ".pot",
        ".psd",
        ".py",
        ".pyc",
        ".sh",
        ".tar",
        ".tex",
        ".toml",
        ".ttf",
        ".wasm",
        ".webp",
        ".woff",
        ".woff2",
        ".zip",
    }
)

SKIP_NAMES = frozenset({".DS_Store"})


def discover_files(root: Path) -> list[str]:
    """Return sorted repo-relative Prettier candidate files under `root`."""
    candidates: list[str] = []
    root_str = str(root)
    stack = [root_str]
    while stack:
        current = stack.pop()
        try:
            with os.scandir(current) as entries:
                for entry in entries:
                    name = entry.name
                    if name in SKIP_DIRS or name in SKIP_NAMES or entry.is_symlink():
                        continue
                    if entry.is_dir(follow_symlinks=False):
                        stack.append(entry.path)
                    elif entry.is_file(follow_symlinks=False):
                        _, ext = os.path.splitext(name)
                        if ext.lower() not in SKIP_EXTS:
                            candidates.append(os.path.relpath(entry.path, root_str).replace(os.sep, "/"))
        except OSError:
            continue
    candidates.sort()
    return candidates


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("check", "write"), required=True)
    parser.add_argument("--root", type=Path, default=Path("."))
    parser.add_argument("--prettier-cache", type=Path, default=Path("build/tool-cache/prettier/.prettiercache"))
    parser.add_argument("--no-cache", action="store_true")
    parser.add_argument("prettier", nargs=argparse.REMAINDER, help="Prettier command after --")
    args = parser.parse_args(argv)

    prettier_cmd = list(args.prettier)
    if prettier_cmd and prettier_cmd[0] == "--":
        prettier_cmd = prettier_cmd[1:]
    if not prettier_cmd:
        prettier_cmd = ["prettier"]

    root = args.root.resolve()
    candidates = discover_files(root)
    if not candidates:
        return 0

    use_cache = not args.no_cache and os.environ.get("VALIDATE_CACHE", "1") != "0"
    action_flag = "--check" if args.mode == "check" else "--write"
    cache_flags: list[str] = []
    if use_cache:
        prettier_cache = (root / args.prettier_cache) if not args.prettier_cache.is_absolute() else args.prettier_cache
        prettier_cache.parent.mkdir(parents=True, exist_ok=True)
        cache_flags = ["--cache", "--cache-strategy", "metadata", "--cache-location", str(prettier_cache)]

    chunk_size = 1000
    for start in range(0, len(candidates), chunk_size):
        chunk = candidates[start : start + chunk_size]
        cmd = [
            *prettier_cmd,
            action_flag,
            *cache_flags,
            "--ignore-unknown",
            "--no-error-on-unmatched-pattern",
            "--log-level",
            "warn",
            *chunk,
        ]
        result = subprocess.run(cmd, cwd=root, check=False)
        if result.returncode != 0:
            return result.returncode
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
