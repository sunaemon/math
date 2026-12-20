"""Content-addressed, disposable storage for fully validated chapter renders."""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import sys
import tempfile
from pathlib import Path


def fingerprint(paths: list[Path], context: str = "") -> str:
    digest = hashlib.sha256(context.encode())
    for path in sorted(set(paths)):
        name = str(path.resolve()).encode()
        content = path.read_bytes()
        digest.update(len(name).to_bytes(8, "big"))
        digest.update(name)
        digest.update(len(content).to_bytes(8, "big"))
        digest.update(content)
    return digest.hexdigest()


_TOOLCHAIN_MEMO: dict[str, tuple[tuple[int, int, int, int, int], str]] = {}


def _memoized_file_sha256(path: Path, disk_memo: dict[str, dict]) -> str:
    resolved = str(path.resolve())
    stat = path.stat()
    stamp = (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)
    mem = _TOOLCHAIN_MEMO.get(resolved)
    if mem is not None and mem[0] == stamp:
        return mem[1]
    disk = disk_memo.get(resolved)
    if isinstance(disk, dict) and tuple(disk.get("stamp", ())) == stamp and isinstance(disk.get("sha256"), str):
        _TOOLCHAIN_MEMO[resolved] = (stamp, disk["sha256"])
        return disk["sha256"]
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    _TOOLCHAIN_MEMO[resolved] = (stamp, digest)
    disk_memo[resolved] = {"stamp": list(stamp), "sha256": digest}
    return digest


def toolchain_fingerprint() -> str:
    """Fingerprint the in-process translation toolchain (Python, ``po_markdown``, checks, Pandoc)."""
    tools = ["pandoc"]
    here = Path(__file__).parent
    paths = [Path(sys.executable), *here.glob("*translation*.py")]
    paths.append(here / "book_manifest.py")
    paths.append(here / "po_markdown.py")
    for name in tools:
        resolved = shutil.which(name)
        if not resolved:
            raise OSError(f"translation tool not found: {name}")
        paths.append(Path(resolved))
    environment = {key: value for key, value in os.environ.items() if key.startswith("LC_")}
    environment["LANG"] = os.environ.get("LANG", "")
    repo_cache = Path(__file__).resolve().parents[1] / "build" / "tool-cache" / "translation" / "toolchain-digests.json"
    disk_memo: dict[str, dict] = {}
    try:
        if repo_cache.is_file():
            loaded = json.loads(repo_cache.read_text(encoding="utf-8"))
            if isinstance(loaded, dict):
                disk_memo = loaded
    except (OSError, ValueError):
        pass
    digest = hashlib.sha256((sys.version + json.dumps(environment, sort_keys=True)).encode())
    dirty = len(disk_memo)
    for path in sorted(set(paths)):
        name = str(path.resolve()).encode()
        file_hash = _memoized_file_sha256(path, disk_memo).encode()
        digest.update(len(name).to_bytes(8, "big"))
        digest.update(name)
        digest.update(file_hash)
    if len(disk_memo) != dirty:
        try:
            repo_cache.parent.mkdir(parents=True, exist_ok=True)
            fd, tmp_name = tempfile.mkstemp(prefix=".toolchain-", dir=repo_cache.parent)
            tmp = Path(tmp_name)
            try:
                with os.fdopen(fd, "w", encoding="utf-8") as stream:
                    json.dump(disk_memo, stream, separators=(",", ":"))
                tmp.replace(repo_cache)
            finally:
                tmp.unlink(missing_ok=True)
        except OSError:
            pass
    return digest.hexdigest()


class RenderCache:
    def __init__(self, directory: Path, common: str):
        self.directory = directory
        self.common = common

    def key(self, paths: list[Path], context: str) -> str:
        return fingerprint(paths, self.common + context)

    def read(self, key: str) -> bytes | None:
        try:
            entry = json.loads((self.directory / f"{key}.json").read_text())
            if not isinstance(entry, dict) or entry.get("key") != key or not isinstance(entry.get("render"), str):
                return None
            content = entry["render"].encode()
            if entry.get("sha256") != hashlib.sha256(content).hexdigest():
                return None
            return content
        except (OSError, UnicodeError, ValueError, TypeError):
            return None

    def write(self, key: str, content: bytes) -> None:
        self.directory.mkdir(parents=True, exist_ok=True)
        entry = {"key": key, "render": content.decode(), "sha256": hashlib.sha256(content).hexdigest()}
        descriptor, name = tempfile.mkstemp(prefix=".render-", dir=self.directory)
        temporary = Path(name)
        try:
            with os.fdopen(descriptor, "w") as stream:
                json.dump(entry, stream, ensure_ascii=False)
            temporary.replace(self.directory / f"{key}.json")
        finally:
            temporary.unlink(missing_ok=True)
