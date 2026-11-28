"""Content-addressed cache wrapper for deterministic read-only lint/check commands.

Never caches non-zero exits or runs where watched inputs changed mid-flight.
Set VALIDATE_CACHE=0 or pass --no-cache to force execution.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

SKIP_DIRS = {".git", ".lake", ".texlive", "build", "dist", "dist-newstyle", "node_modules", "__pycache__"}


def _atomic_write(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    tmp = Path(tmp_name)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(data)
        tmp.chmod(0o644)
        tmp.replace(path)
    finally:
        tmp.unlink(missing_ok=True)


def _file_hash(path: Path, memo: dict[str, dict]) -> str:
    key = str(path)
    stat = path.stat()
    stamp = [stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns]
    cached = memo.get(key)
    if isinstance(cached, dict) and cached.get("stamp") == stamp and isinstance(cached.get("sha256"), str):
        return cached["sha256"]
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    memo[key] = {"stamp": stamp, "sha256": digest}
    return digest


def _iter_files(target: Path, extensions: set[str] | None) -> list[Path]:
    if target.is_file():
        return [target]
    if not target.is_dir():
        return []
    found: list[Path] = []
    stack = [target]
    while stack:
        current = stack.pop()
        try:
            with os.scandir(current) as entries:
                for entry in entries:
                    if entry.name in SKIP_DIRS:
                        continue
                    if entry.is_dir(follow_symlinks=False):
                        stack.append(Path(entry.path))
                    elif entry.is_file(follow_symlinks=True):
                        p = Path(entry.path)
                        if extensions is None or p.suffix in extensions:
                            found.append(p)
        except OSError:
            continue
    return found


def compute_fingerprint(
    name: str,
    command: list[str],
    inputs: list[Path],
    extensions: set[str] | None,
    tools: list[str],
    memo: dict[str, dict],
) -> str:
    digest = hashlib.sha256(b"cached-check-v2\0")
    digest.update(Path(__file__).read_bytes() + b"\0")
    digest.update(name.encode() + b"\0")
    digest.update(json.dumps(command, ensure_ascii=False).encode() + b"\0")
    mise_toml = Path("mise.toml")
    if mise_toml.is_file():
        digest.update(b"mise.toml\0" + _file_hash(mise_toml, memo).encode() + b"\0")
    for tool in sorted(set(tools)):
        resolved = shutil.which(tool) or tool
        tool_path = Path(resolved)
        digest.update(tool.encode() + b"\0")
        if tool_path.is_file():
            digest.update(_file_hash(tool_path.resolve(), memo).encode() + b"\0")
        else:
            digest.update(resolved.encode() + b"\0")
    files: set[Path] = set()
    for target in inputs:
        files.update(_iter_files(target, extensions))
    for path in sorted(files, key=str):
        try:
            digest.update(str(path).encode() + b"\0" + _file_hash(path, memo).encode() + b"\0")
        except OSError:
            digest.update(str(path).encode() + b"\0missing\0")
    return digest.hexdigest()


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--name", required=True)
    parser.add_argument("--cache-dir", type=Path, default=Path("build/tool-cache/checks"))
    parser.add_argument("--input", dest="inputs", type=Path, action="append", default=[])
    parser.add_argument("--ext", dest="extensions", action="append", default=[])
    parser.add_argument("--tool", dest="tools", action="append", default=[])
    parser.add_argument("--no-cache", action="store_true")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args(argv)

    command = list(args.command)
    if command and command[0] == "--":
        command = command[1:]
    if not command:
        parser.error("missing command after --")

    use_cache = not args.no_cache and os.environ.get("VALIDATE_CACHE", "1") != "0"
    if not use_cache:
        return subprocess.call(command)

    args.cache_dir.mkdir(parents=True, exist_ok=True)
    memo_path = args.cache_dir / f"{args.name}.memo.json"
    stamp_path = args.cache_dir / f"{args.name}.ok.json"
    try:
        memo = json.loads(memo_path.read_text(encoding="utf-8"))
        if not isinstance(memo, dict):
            memo = {}
    except (OSError, ValueError):
        memo = {}

    exts = {e if e.startswith(".") else f".{e}" for e in args.extensions} if args.extensions else None
    before = compute_fingerprint(args.name, command, args.inputs, exts, args.tools, memo)
    try:
        _atomic_write(memo_path, json.dumps(memo, separators=(",", ":")).encode("utf-8"))
    except OSError:
        pass

    if stamp_path.is_file():
        try:
            recorded = json.loads(stamp_path.read_text(encoding="utf-8"))
            if isinstance(recorded, dict) and recorded.get("fingerprint") == before:
                return 0
        except (OSError, ValueError):
            pass

    result = subprocess.run(command, check=False)
    if result.returncode != 0:
        return result.returncode

    after = compute_fingerprint(args.name, command, args.inputs, exts, args.tools, memo)
    if after == before:
        try:
            _atomic_write(stamp_path, json.dumps({"name": args.name, "fingerprint": after}).encode("utf-8"))
            _atomic_write(memo_path, json.dumps(memo, separators=(",", ":")).encode("utf-8"))
        except OSError:
            pass
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
