"""Content-addressed cache wrapper for `book-filter inject-booklinks`.

Monolithic sourcemaps update their mtime whenever any Lean marker or chapter
changes, which makes GNU Make re-invoke `inject-booklinks` for every chapter.
This wrapper hashes only the `filter_bin`, the target Markdown file, the
sourcemap entries/skips that actually target that Markdown file, and any
chapter-correspondence configuration files, reusing the previously injected
Markdown bytes when nothing relevant to this chapter changed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path


def _stat_memo_hash(path: Path, memo: dict[str, dict]) -> tuple[str, bool]:
    resolved = str(path.resolve())
    stat = path.stat()
    stamp = [stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns]
    cached = memo.get(resolved)
    if isinstance(cached, dict) and cached.get("stamp") == stamp and isinstance(cached.get("sha256"), str):
        return cached["sha256"], False
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    memo[resolved] = {"stamp": stamp, "sha256": digest}
    return digest, True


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


def _slice_digest(version: object, coord: object, entries: list, skips: list) -> str:
    payload = {
        "version": version,
        "coordinateSystem": coord,
        "entries": entries,
        "skips": skips,
    }
    raw = json.dumps(payload, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _relevant_sourcemap_slice_digest(sourcemap_path: Path, source_abs: str, cache_dir: Path) -> str:
    sm_bytes = sourcemap_path.read_bytes()
    sm_sha = hashlib.sha256(sm_bytes).hexdigest()
    index_path = cache_dir / "sourcemap-slices" / sm_sha[:2] / f"{sm_sha}.json"
    if index_path.is_file():
        try:
            cached = json.loads(index_path.read_text(encoding="utf-8"))
            if (
                isinstance(cached, dict)
                and cached.get("key") == sm_sha
                and isinstance(cached.get("empty"), str)
                and isinstance(cached.get("sources"), dict)
            ):
                val = cached["sources"].get(source_abs, cached["empty"])
                if isinstance(val, str):
                    return val
        except (OSError, ValueError, TypeError):
            pass

    data = json.loads(sm_bytes.decode("utf-8"))
    version = data.get("version")
    coord = data.get("coordinateSystem")
    entries_by_src: dict[str, list] = {}
    for index, entry in enumerate(data.get("entries", [])):
        if isinstance(entry, dict):
            match = entry.get("match")
            if isinstance(match, dict):
                src = match.get("source")
                if isinstance(src, str):
                    entries_by_src.setdefault(src, []).append((index, entry))
    skips_by_src: dict[str, list] = {}
    for skip in data.get("skips", []):
        if isinstance(skip, dict):
            src = skip.get("source")
            if isinstance(src, str):
                skips_by_src.setdefault(src, []).append(skip)

    empty_digest = _slice_digest(version, coord, [], [])
    all_sources = set(entries_by_src) | set(skips_by_src)
    sources_digests = {
        src: _slice_digest(version, coord, entries_by_src.get(src, []), skips_by_src.get(src, []))
        for src in all_sources
    }
    try:
        index_payload = {"key": sm_sha, "empty": empty_digest, "sources": sources_digests}
        _atomic_write(index_path, json.dumps(index_payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))
    except OSError:
        pass
    return sources_digests.get(source_abs, empty_digest)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--filter-bin", type=Path, required=True)
    parser.add_argument("--sourcemap", type=Path, required=True)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cache-dir", type=Path, required=True)
    parser.add_argument("--extra-dep", type=Path, action="append", default=[])
    args = parser.parse_args(argv)

    use_cache = os.environ.get("VALIDATE_CACHE", "1") != "0"
    # Keep lexical abspath (never .resolve() through symlinks) so excerpt books
    # that share a chapter via symlink match their own book-local sourcemap
    # entries and receive their own entry IDs.
    source_abs = os.path.abspath(args.source)
    sourcemap_abs = args.sourcemap.resolve()

    if not use_cache:
        return subprocess.call(
            [
                str(args.filter_bin),
                "inject-booklinks",
                "--sourcemap",
                str(sourcemap_abs),
                "--source",
                source_abs,
                "--out",
                str(args.out),
            ]
        )

    args.cache_dir.mkdir(parents=True, exist_ok=True)
    memo_path = args.cache_dir / "file-digests.json"
    try:
        memo = json.loads(memo_path.read_text(encoding="utf-8"))
        if not isinstance(memo, dict):
            memo = {}
    except (OSError, ValueError):
        memo = {}

    memo_dirty = False
    hasher = hashlib.sha256(b"inject-booklinks-v1\0")
    hasher.update(Path(__file__).read_bytes())
    hasher.update(b"\0")
    filter_sha, dirty = _stat_memo_hash(args.filter_bin, memo)
    memo_dirty = memo_dirty or dirty
    hasher.update(filter_sha.encode())
    hasher.update(b"\0")
    hasher.update(source_abs.encode())
    hasher.update(b"\0")
    source_bytes = args.source.read_bytes()
    hasher.update(hashlib.sha256(source_bytes).digest())
    hasher.update(b"\0")
    for dep in sorted(set(args.extra_dep)):
        if dep.is_file():
            dep_sha, dirty = _stat_memo_hash(dep, memo)
            memo_dirty = memo_dirty or dirty
            hasher.update(str(dep.resolve()).encode() + b"\0" + dep_sha.encode() + b"\0")
    slice_digest = _relevant_sourcemap_slice_digest(sourcemap_abs, source_abs, args.cache_dir)
    hasher.update(bytes.fromhex(slice_digest))
    key = hasher.hexdigest()

    if memo_dirty:
        try:
            _atomic_write(memo_path, json.dumps(memo, separators=(",", ":")).encode("utf-8"))
        except OSError:
            pass

    cache_file = args.cache_dir / key[:2] / f"{key}.json"
    if cache_file.is_file():
        try:
            entry = json.loads(cache_file.read_text(encoding="utf-8"))
            rendered = entry["content"].encode("utf-8")
            if entry.get("key") == key and entry.get("sha256") == hashlib.sha256(rendered).hexdigest():
                _atomic_write(args.out, rendered)
                return 0
        except (OSError, KeyError, ValueError, TypeError):
            pass

    print(f"  booklink-inject {args.out}", flush=True)
    result = subprocess.run(
        [
            str(args.filter_bin),
            "inject-booklinks",
            "--sourcemap",
            str(sourcemap_abs),
            "--source",
            source_abs,
            "--out",
            str(args.out),
        ],
        check=False,
    )
    if result.returncode != 0:
        return result.returncode

    if (
        args.source.read_bytes() == source_bytes
        and _relevant_sourcemap_slice_digest(sourcemap_abs, source_abs, args.cache_dir) == slice_digest
    ):
        rendered = args.out.read_bytes()
        payload = {
            "key": key,
            "sha256": hashlib.sha256(rendered).hexdigest(),
            "content": rendered.decode("utf-8"),
        }
        try:
            _atomic_write(cache_file, json.dumps(payload, ensure_ascii=False).encode("utf-8"))
        except OSError:
            pass
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
