"""Incremental catalog updater for translation-ja-sync / op-ja-sync (thin ``po_markdown`` wrapper).

Extracts the English skeleton in memory with ``tools/po_markdown.py``, rewrites
POT files only when their entries change, and merges in memory only for
chapters whose `.po` active ``msgid`` skeleton diverges from the refreshed POT
(for example after an English edit or ``git checkout -- chapter.po``).  When
only Japanese ``msgstr`` translations were edited and no input changed since
the previous successful run, the update returns without parsing anything.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
import tempfile
from pathlib import Path

if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import po_markdown


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else ""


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


def _stamp(book: po_markdown.BookConfig) -> dict[str, str]:
    stamp = {
        "implementation": po_markdown.implementation_fingerprint(),
        "script": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "config": _sha256(book.config),
    }
    for chapter in book.chapters:
        for kind, path in (("src", chapter.source), ("pot", chapter.pot), ("po", chapter.po)):
            stamp[f"{kind}:{chapter.name}"] = _sha256(path)
    return stamp


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--l10n-dir", type=Path, required=True)
    parser.add_argument("--source-dir", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument(
        "--cache-file",
        type=Path,
        default=Path("build/tool-cache/translation/catalog-refresh.json"),
    )
    parser.add_argument("--no-cache", action="store_true")
    parser.add_argument("--force", action="store_true", help="rewrite every POT and re-merge every PO")
    args = parser.parse_args(argv)

    use_cache = (
        not args.no_cache
        and not args.force
        and os.environ.get("VALIDATE_CACHE", "1") != "0"
        and os.environ.get("TRANSLATION_CACHE", "1") != "0"
    )
    try:
        book = po_markdown.load_config(
            args.config, l10n_dir=args.l10n_dir, source_dir=args.source_dir, output_dir=args.output_dir
        )
        key = str(args.config.resolve())
        stamps: dict[str, dict[str, str]] = {}
        if use_cache and args.cache_file.is_file():
            try:
                loaded = json.loads(args.cache_file.read_text(encoding="utf-8"))
                if isinstance(loaded, dict):
                    stamps = loaded
            except (OSError, ValueError):
                stamps = {}
        if use_cache and stamps.get(key) == _stamp(book):
            return 0
        po_markdown.update_catalogs(book, force=args.force)
    except po_markdown.PoMarkdownError as error:
        print(f"catalog update failed: {error}", file=sys.stderr)
        return 1
    if use_cache:
        stamps[key] = _stamp(book)
        try:
            _atomic_write(args.cache_file, json.dumps(stamps, separators=(",", ":")).encode("utf-8"))
        except OSError:
            pass
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
