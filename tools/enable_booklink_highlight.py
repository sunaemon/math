#!/usr/bin/env python3
"""Enable visible Booklink span coloring and optional debug link borders in TeX."""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import tempfile
from pathlib import Path

# The macros \input line is emitted per book, so its directory varies
# (polish-space/tex/macros.tex, polish-space-ch1/tex/macros.tex, ...).
MACROS_INPUT = re.compile(r"\\input\{[^}]*/tex/macros\.tex\}")
ENABLE = "\\booklinkhighlighttrue"
HYPERREF_UNICODE = "\\PassOptionsToPackage{unicode}{hyperref}"
DEFAULT_BORDER_OPTIONS = (
    "pdfborder={0 0 1}",
    "linkbordercolor={1 0 0}",
    "citebordercolor={1 0 0}",
    "urlbordercolor={1 0 0}",
    "filebordercolor={1 0 0}",
    "runbordercolor={1 0 0}",
    "menubordercolor={1 0 0}",
)


def _load_hyperref_borders() -> str:
    cfg_path = Path(__file__).resolve().with_name("book-build-config.json")
    opts: list[str]
    if cfg_path.is_file():
        data = json.loads(cfg_path.read_text(encoding="utf-8"))
        opts = [str(item) for item in data["pandoc"]["hyperrefBorderOptions"]]
    else:
        opts = list(DEFAULT_BORDER_OPTIONS)
    return "\\PassOptionsToPackage{unicode," + ",".join(opts) + "}{hyperref}"


HYPERREF_BORDERS = _load_hyperref_borders()
HYPERSETUP_HIDELINKS = re.compile(r"(\\hypersetup\{\n(?:[ \t]+[^\n]*\n)*?)[ \t]*hidelinks,\n")


def transform_tex(text: str, *, hyperref_borders: bool = False) -> str:
    doc_marker = "\\begin{document}"
    split_pos = text.find(doc_marker)
    preamble = text if split_pos == -1 else text[:split_pos]
    rest = "" if split_pos == -1 else text[split_pos:]

    if hyperref_borders:
        if HYPERREF_BORDERS not in preamble and HYPERREF_UNICODE in preamble:
            preamble = preamble.replace(HYPERREF_UNICODE, HYPERREF_BORDERS, 1)
        preamble = HYPERSETUP_HIDELINKS.sub(r"\1", preamble, count=1)

    if ENABLE not in preamble:
        match = MACROS_INPUT.search(preamble)
        if match is None:
            raise ValueError("no \\input{.../tex/macros.tex}")
        marker = match.group(0)
        preamble = preamble.replace(marker, f"{marker}\n{ENABLE}", 1)

    return preamble + rest


def write_atomic(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    tmp = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(content)
        tmp.chmod(0o644)
        tmp.replace(path)
    finally:
        tmp.unlink(missing_ok=True)


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inplace", nargs="?", type=Path, help="In-place generated TeX path")
    parser.add_argument("--source", type=Path, help="Source release TeX path")
    parser.add_argument("--out", type=Path, help="Destination debug TeX path")
    parser.add_argument(
        "--hyperref-borders",
        action="store_true",
        help="Rewrite Pandoc hyperref preamble options to match HYPERLINK_BORDER_FLAGS",
    )
    args = parser.parse_args(argv[1:])

    if args.inplace is not None and (args.source is not None or args.out is not None):
        print("usage: enable_booklink_highlight.py [GENERATED.tex | --source SRC.tex --out OUT.tex]", file=sys.stderr)
        return 2
    if args.inplace is not None:
        source_path = out_path = args.inplace
    elif args.source is not None and args.out is not None:
        source_path = args.source
        out_path = args.out
    else:
        print("usage: enable_booklink_highlight.py [GENERATED.tex | --source SRC.tex --out OUT.tex]", file=sys.stderr)
        return 2

    if not source_path.is_file():
        print(f"enable_booklink_highlight.py: no such file: {source_path}", file=sys.stderr)
        return 1

    text = source_path.read_text(encoding="utf-8")
    try:
        updated = transform_tex(text, hyperref_borders=args.hyperref_borders)
    except ValueError as exc:
        print(f"enable_booklink_highlight.py: {exc} in {source_path}", file=sys.stderr)
        return 1

    if args.inplace is not None and updated == text:
        return 0
    write_atomic(out_path, updated)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
