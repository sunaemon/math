#!/usr/bin/env python3
"""Standard-library replacement for po4a's ``Locale::Po4a::Text`` Markdown mode.

The book's translation catalogs were historically produced by po4a 0.74 with
the ``text`` format and ``-o markdown -o neverwrap`` options in split mode (one
POT/PO pair per chapter).  This module reproduces that pipeline byte for byte:

* ``extract``  -- parse every configured English chapter into translatable
  units and write the per-chapter POT files.  As in po4a's split mode, a single
  book-wide catalog is built first (identical paragraphs in several chapters
  share one entry with all references), and each chapter POT keeps the entries
  that reference that chapter.
* ``update``   -- refresh the POT files and merge `.po` catalogs in memory
  (exact chapter match, cross-chapter compendium, and ``--previous``-style
  fuzzy matching) only for chapters whose English skeleton changed.  Unchanged
  catalogs are never rewritten.
* ``translate`` -- rebuild translated Markdown in memory from the English
  skeleton and the reviewed ``msgstr`` values.  Missing or fuzzy translations
  are errors (po4a ``--keep 0`` plus the repository's completeness policy).

Standard GNU gettext ``.po`` / ``.pot`` files are maintained entirely with the
Python standard library; neither Perl/po4a nor external gettext binaries are
required.
"""

from __future__ import annotations

import argparse
import difflib
import hashlib
import os
import re
import shlex
import sys
import tempfile
import time
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from pathlib import Path

GETTEXT_PAGE_WIDTH = 79


class PoMarkdownError(RuntimeError):
    """A user-facing extraction, catalog, or translation failure."""


# ---------------------------------------------------------------------------
# Markdown segmentation (port of Locale::Po4a::Text, markdown + neverwrap)
# ---------------------------------------------------------------------------

_BULLET_HEAD = r"(?:[-*o+]|([0-9]+[.)])|\([0-9]+\))"
_BULLET_RE = re.compile(r"(\s*)(" + _BULLET_HEAD + r"\s+)([^\n]*\n)(.*)", re.DOTALL)
_TITLE_ATX_RE = re.compile(r"(#{1,6})( +)(.*?)( +\1)?")
_SETEXT_RE = re.compile(r"(={4,}|-{4,})")
_HR_RE = re.compile(r"[ ]{0,3}([*_-])\s*(?:\1\s*){2,}")
_LINK_REF_RE = re.compile(r"([ ]{0,3})(\[[^\]]+\]:[ \t]?.+)")
_FENCE_RE = re.compile(r"([ ]{0,3})(([~`])\3{2,})(\s*)([^`]*)\s*")
_DIV_RE = re.compile(r"([ ]{0,3})(([:])\3{2,})(\s*)([^`]*)\s*")


def _perl_true(value: str | None) -> bool:
    return value is not None and value not in ("", "0")


def _chomp(value: str) -> str:
    return value.removesuffix("\n")


def split_source_lines(text: str) -> list[str]:
    """Split like Perl ``<$fh>`` (on ``\\n`` only), dropping a BOM and ``\\r`` before line ends."""
    text = text.removeprefix("\ufeff")
    lines = re.findall(r"[^\n]*\n|[^\n]+\Z", text)
    return [re.sub(r"\r(?=\n?\Z)", "", line) for line in lines]


Translator = Callable[[str, str, str], str]


class _MarkdownDocument:
    """Line-driven state machine mirroring po4a's TransTractor + Text parser."""

    def __init__(self, lines: list[str], refname: str, translate: Translator):
        self.doc_in: list[tuple[str, str]] = [(line, f"{refname}:{n}") for n, line in enumerate(lines, 1)]
        self.doc_out: list[str] = []
        self.ref = ""
        self._translate = translate

    # -- TransTractor primitives ---------------------------------------
    def shiftline(self) -> tuple[str | None, str | None]:
        if not self.doc_in:
            return None, None
        return self.doc_in.pop(0)

    def pushline(self, value: str | None) -> None:
        if value is not None:
            self.doc_out.append(value)

    def translate(self, string: str, ref: str, kind: str) -> str:
        if not string:
            return ""
        return self._translate(string, ref, kind)

    # -- Text.pm -------------------------------------------------------
    def do_paragraph(self, paragraph: str, kind: str | None = None) -> None:
        kind = kind or "Plain text"
        if paragraph == "":
            return
        while True:
            match = _BULLET_RE.match(paragraph)
            if not match:
                break
            indent1, bullet, text, para = match.group(1), match.group(2), match.group(4), match.group(5)
            indent2 = indent1 + " " * len(bullet)
            continuation = re.compile(re.escape(indent2) + r"(\S[^\n]*\n)", re.DOTALL)
            nested = re.compile(re.escape(indent2) + _BULLET_HEAD + r"\s+")
            while not nested.match(para):
                more = continuation.match(para)
                if not more:
                    break
                text += more.group(1)
                para = para[more.end() :]
            if re.search(r"\S[ \t][ \t][ \t]+\S", text, re.DOTALL):
                break
            bullet_regex = re.sub(r"[0-9]+", r"\\d+", re.escape(indent1 + bullet), count=1)
            if not (para == "" or _BULLET_RE.match(para) or re.match(bullet_regex + r"\S", para, re.DOTALL)):
                break
            trans = self.translate(text, self.ref, f"Bullet: '{indent1}{bullet}'")
            trans = indent1 + bullet + trans
            trans = re.sub(r"\n(.)", lambda m, pad=indent2: "\n" + pad + m.group(1), trans, flags=re.DOTALL)
            self.pushline(trans + "\n")
            if para == "":
                return
            paragraph = para
        self.pushline(self.translate(paragraph, self.ref, kind))

    def parse_fallback(self, line: str, paragraph: str, end_of_paragraph: bool) -> tuple[str, bool]:
        if re.fullmatch(r"\s*", line) or line == "-- ":
            self.do_paragraph(paragraph)
            paragraph = ""
            self.pushline(line + "\n")
        elif re.fullmatch(r"=+", line) or re.fullmatch(r"_+", line) or re.fullmatch(r"-+", line):
            paragraph += line + "\n"
            self.do_paragraph(paragraph)
            paragraph = ""
        else:
            if re.search(r"\S  $", line) or line.endswith('"""'):
                end_of_paragraph = True
            paragraph += line + "\n"
        return paragraph, end_of_paragraph

    def parse_markdown(
        self, line: str, ref: str, paragraph: str, expect_header: bool, end_of_paragraph: bool
    ) -> tuple[str, bool, bool]:
        if expect_header:
            expect_header = False
            if line.startswith("%") or line == "---":
                raise PoMarkdownError(
                    f"{ref}: Pandoc title blocks and YAML front matter are not supported in translated chapters"
                )
        title = _TITLE_ATX_RE.fullmatch(line)
        if _SETEXT_RE.fullmatch(line) and re.fullmatch(r"[^\n]*\n\n?", paragraph) and len(paragraph) == len(line) + 1:
            level = line[0]
            t = self.translate(_chomp(paragraph), self.ref, f"Title {level}")
            self.pushline(t + "\n")
            paragraph = ""
            self.pushline(level * len(t) + "\n")
        elif title:
            level, spaces, text, closing = title.group(1), title.group(2), title.group(3), title.group(4) or ""
            self.do_paragraph(paragraph)
            paragraph = ""
            t = self.translate(text, self.ref, f"Title {level}")
            self.pushline(level + spaces + t + closing + "\n")
        elif _HR_RE.fullmatch(line):
            self.do_paragraph(paragraph)
            self.pushline(line + "\n")
            paragraph = ""
            end_of_paragraph = True
        elif link := _LINK_REF_RE.fullmatch(line):
            self.do_paragraph(paragraph)
            paragraph = ""
            t = self.translate(link.group(2), self.ref, "Link reference")
            self.pushline(link.group(1) + t + "\n")
        elif fence := _FENCE_RE.fullmatch(line):
            fence_text, fence_char, info = fence.group(2), fence.group(3), fence.group(5)
            kind = "Fenced code block" + (f" ({info})" if _perl_true(info) else "")
            self.do_paragraph(paragraph)
            paragraph = ""
            self.pushline(line + "\n")
            closing = re.compile(r"\s{0,3}" + re.escape(fence_text) + re.escape(fence_char) + r"*\s*")
            nextline, _ = self.shiftline()
            while _perl_true(nextline) and not closing.fullmatch(nextline):
                paragraph += nextline
                nextline, _ = self.shiftline()
            self.pushline(self.translate(paragraph, self.ref, kind))
            self.pushline(nextline)
            paragraph = ""
            end_of_paragraph = True
        elif div := _DIV_RE.fullmatch(line):
            infos = [div.group(5)]

            def div_kind() -> str:
                info = "|".join(_chomp(value) for value in infos)
                return "Fenced div block" + (f" ({info})" if _perl_true(info) else "")

            kind = div_kind()
            self.do_paragraph(paragraph)
            paragraph = ""
            self.pushline(line + "\n")
            level = 1
            while level > 0:
                nextline, _ = self.shiftline()
                if nextline is None:
                    raise PoMarkdownError(f"Malformed fenced div block: block starting at {ref} is not closed")
                if re.fullmatch(r"\s*:::+\s*", nextline):
                    kind = div_kind()
                    if paragraph:
                        self.do_paragraph(paragraph, kind)
                        paragraph = ""
                    self.pushline(nextline)
                    level -= 1
                    del infos[level:]
                elif inner := _DIV_RE.fullmatch(_chomp(nextline)):
                    if paragraph:
                        self.do_paragraph(paragraph, kind)
                        paragraph = ""
                    self.pushline(nextline)
                    infos.append(inner.group(5))
                    level += 1
                else:
                    paragraph += nextline
            paragraph = ""
            end_of_paragraph = True
        elif re.fullmatch(r"\s*\[\[!\S+\s*", line) or re.fullmatch(r'\s*"""\s*\]\]\s*', line):
            self.do_paragraph(paragraph)
            paragraph = ""
            self.pushline(line + "\n")
        elif re.fullmatch(r"\s*\[\[!\S[^\]]*\]\]\s*", line):
            self.do_paragraph(paragraph)
            paragraph = line + "\n"
            end_of_paragraph = True
        elif line.startswith('"""'):
            self.do_paragraph(paragraph)
            paragraph = line + "\n"
        else:
            paragraph, end_of_paragraph = self.parse_fallback(line, paragraph, end_of_paragraph)
        return paragraph, expect_header, end_of_paragraph

    def parse(self) -> str:
        paragraph = ""
        expect_header = True
        end_of_paragraph = False
        line, ref = self.shiftline()
        while line is not None:
            line = _chomp(line)
            self.ref = ref
            paragraph, expect_header, end_of_paragraph = self.parse_markdown(
                line, ref, paragraph, expect_header, end_of_paragraph
            )
            if end_of_paragraph:
                self.do_paragraph(paragraph)
                paragraph = ""
                end_of_paragraph = False
            line, ref = self.shiftline()
        if paragraph:
            self.do_paragraph(paragraph)
        return "".join(self.doc_out)


def process_markdown(text: str, refname: str, translate: Translator) -> str:
    """Run the po4a-compatible Markdown segmenter, calling ``translate(msgid, ref, type)``."""
    return _MarkdownDocument(split_source_lines(text), refname, translate).parse()


@dataclass
class Unit:
    msgid: str
    ref: str
    kind: str


def extract_units(text: str, refname: str) -> list[Unit]:
    units: list[Unit] = []

    def record(msgid: str, ref: str, kind: str) -> str:
        units.append(Unit(msgid, ref, kind))
        return msgid

    process_markdown(text, refname, record)
    return units


# ---------------------------------------------------------------------------
# PO reading and writing (GNU gettext output conventions)
# ---------------------------------------------------------------------------

_ESCAPES = {"n": "\n", "t": "\t", "r": "\r", "a": "\a", "b": "\b", "f": "\f", "v": "\v", "\\": "\\", '"': '"'}
_UNESCAPE_RE = re.compile(r'\\(?:([ntrabfv\\"])|([0-7]{1,3})|x([0-9A-Fa-f]+)|(.|\Z))|(")')


def _unescape(body: str, where: str) -> str:
    if "\\" not in body:
        if '"' in body:
            raise PoMarkdownError(f"{where}: unescaped quote in PO string")
        return body

    def _replace(match: re.Match[str]) -> str:
        simple, octal, hex_digits, bad, quote = match.groups()
        if simple is not None:
            return _ESCAPES[simple]
        if octal is not None:
            return chr(int(octal, 8))
        if hex_digits is not None:
            return chr(int(hex_digits, 16))
        if quote is not None:
            raise PoMarkdownError(f"{where}: unescaped quote in PO string")
        if bad == "":
            raise PoMarkdownError(f"{where}: dangling backslash in PO string")
        if bad == "x":
            raise PoMarkdownError(f"{where}: invalid hexadecimal escape")
        raise PoMarkdownError(f"{where}: invalid escape \\{bad}")

    return _UNESCAPE_RE.sub(_replace, body)


def escape_po(value: str) -> str:
    value = value.replace("\\", "\\\\").replace('"', '\\"')
    for raw, code in (("\n", "n"), ("\t", "t"), ("\r", "r"), ("\a", "a"), ("\b", "b"), ("\f", "f"), ("\v", "v")):
        value = value.replace(raw, "\\" + code)
    return value


@dataclass
class PoEntry:
    msgid: str
    msgstr: str = ""
    flags: list[str] = field(default_factory=list)
    automatic: list[str] = field(default_factory=list)
    references: list[str] = field(default_factory=list)
    comments: list[str] = field(default_factory=list)
    previous: list[str] = field(default_factory=list)
    obsolete: bool = False
    line: int = 0

    @property
    def fuzzy(self) -> bool:
        return "fuzzy" in self.flags


@dataclass
class PoCatalog:
    header: PoEntry | None
    entries: list[PoEntry]

    def active(self) -> list[PoEntry]:
        return [entry for entry in self.entries if not entry.obsolete]


def parse_po(text: str, where: str = "<po>") -> PoCatalog:
    """Parse a gettext catalog (singular messages only, as used by the book)."""
    header: PoEntry | None = None
    entries: list[PoEntry] = []
    blocks = re.split(r"\n[ \t]*\n", text.replace("\r\n", "\n"))
    line_no = 1
    for block in blocks:
        start_line = line_no
        line_no += block.count("\n") + 2
        lines = [line for line in block.split("\n") if line.strip()]
        if not lines:
            continue
        entry = PoEntry(msgid="", line=start_line)
        current: str | None = None
        parts: dict[str, list[str]] = {}
        for raw in lines:
            line = raw
            if line.startswith("#~"):
                entry.obsolete = True
                line = line[2:].lstrip(" ")
                if line.startswith("|"):
                    entry.previous.append(line[1:].strip())
                    continue
                if not line:
                    continue
            if line.startswith("#."):
                entry.automatic.append(line[2:].removeprefix(" "))
            elif line.startswith("#:"):
                entry.references.extend(line[2:].split())
            elif line.startswith("#,"):
                entry.flags.extend(flag.strip() for flag in line[2:].split(",") if flag.strip())
            elif line.startswith("#|"):
                entry.previous.append(line[2:].removeprefix(" "))
            elif line.startswith("#"):
                entry.comments.append(line[1:].removeprefix(" "))
            else:
                match = re.match(r'(msgctxt|msgid_plural|msgid|msgstr(?:\[\d+\])?)\s+"(.*)"\s*$', line)
                if match:
                    current = match.group(1)
                    if current in parts:
                        raise PoMarkdownError(f"{where}:{start_line}: duplicate {current}")
                    parts[current] = [match.group(2)]
                    continue
                match = re.match(r'"(.*)"\s*$', line)
                if match and current is not None:
                    parts[current].append(match.group(1))
                    continue
                raise PoMarkdownError(f"{where}:{start_line}: cannot parse PO line: {raw!r}")
        if "msgid" not in parts:
            if entry.obsolete or entry.comments:
                continue
            raise PoMarkdownError(f"{where}:{start_line}: entry without msgid")
        if "msgctxt" in parts or "msgid_plural" in parts:
            raise PoMarkdownError(f"{where}:{start_line}: contexts and plural forms are not supported")
        if "msgstr" not in parts:
            raise PoMarkdownError(f"{where}:{start_line}: entry without msgstr")
        location = f"{where}:{start_line}"
        entry.msgid = "".join(_unescape(part, location) for part in parts["msgid"])
        entry.msgstr = "".join(_unescape(part, location) for part in parts["msgstr"])
        if entry.msgid == "" and not entry.obsolete:
            if header is not None:
                raise PoMarkdownError(f"{location}: duplicate header entry")
            header = entry
        else:
            entries.append(entry)
    seen: set[str] = set()
    for entry in entries:
        if entry.obsolete:
            continue
        if entry.msgid in seen:
            raise PoMarkdownError(f"{where}:{entry.line}: duplicate msgid")
        seen.add(entry.msgid)
    return PoCatalog(header, entries)


def read_po(path: Path) -> PoCatalog:
    try:
        return parse_po(path.read_text(encoding="utf-8"), str(path))
    except (OSError, UnicodeError) as error:
        raise PoMarkdownError(f"cannot read {path}: {error}") from error


def _quote_lines(keyword: str, value: str, *, wrap: bool) -> str:
    """Format ``keyword "value"`` like GNU gettext.

    Strings are split after each embedded newline; a string with a newline
    before its end starts with an empty ``""`` line.  ``wrap`` additionally
    breaks over-long header lines at spaces (catalog entries are ``no-wrap``).
    """
    segments = [escape_po(segment) for segment in re.findall(r"[^\n]*\n|[^\n]+\Z", value)] or [""]
    if wrap:
        segments = [piece for segment in segments for piece in _wrap_segment(segment, GETTEXT_PAGE_WIDTH - 2)]
    if len(segments) == 1:
        return f'{keyword} "{segments[0]}"\n'
    return f'{keyword} ""\n' + "".join(f'"{segment}"\n' for segment in segments)


def _wrap_segment(segment: str, width: int) -> list[str]:
    # Header lines are short; keep a conservative space-based wrap for completeness.
    if len(segment) <= width:
        return [segment]
    pieces: list[str] = []
    while len(segment) > width:
        cut = segment.rfind(" ", 0, width)
        if cut <= 0:
            break
        pieces.append(segment[: cut + 1])
        segment = segment[cut + 1 :]
    pieces.append(segment)
    return pieces


def format_references(references: Iterable[str]) -> str:
    out: list[str] = []
    line = "#:"
    for reference in references:
        if line != "#:" and len(line) + 1 + len(reference) > GETTEXT_PAGE_WIDTH:
            out.append(line + "\n")
            line = "#:"
        line += " " + reference
    if line != "#:":
        out.append(line + "\n")
    return "".join(out)


@dataclass
class PotEntry:
    msgid: str
    kind: str
    references: list[str] = field(default_factory=list)


def merge_units(chapters: Iterable[list[Unit]]) -> dict[str, PotEntry]:
    """Build po4a's book-wide catalog: first position wins, last type wins, references accumulate."""
    catalog: dict[str, PotEntry] = {}
    for units in chapters:
        for unit in units:
            entry = catalog.get(unit.msgid)
            if entry is None:
                catalog[unit.msgid] = PotEntry(unit.msgid, unit.kind, [unit.ref])
            else:
                entry.kind = unit.kind
                if unit.ref not in entry.references:
                    entry.references.append(unit.ref)
    return catalog


def pot_header(package: str, version: str, creation_date: str, copyright_holder: str) -> str:
    fields = (
        f"Project-Id-Version: {package} {version}\n"
        f"POT-Creation-Date: {creation_date}\n"
        "PO-Revision-Date: YEAR-MO-DA HO:MI+ZONE\n"
        "Last-Translator: FULL NAME <EMAIL@ADDRESS>\n"
        "Language-Team: LANGUAGE <LL@li.org>\n"
        "Language: \n"
        "MIME-Version: 1.0\n"
        "Content-Type: text/plain; charset=UTF-8\n"
        "Content-Transfer-Encoding: 8bit\n"
    )
    return (
        "# SOME DESCRIPTIVE TITLE\n"
        f"# Copyright (C) YEAR {copyright_holder}\n"
        f"# This file is distributed under the same license as the {package} package.\n"
        "# FIRST AUTHOR <EMAIL@ADDRESS>, YEAR.\n"
        "#\n"
        "#, fuzzy\n" + _quote_lines("msgid", "", wrap=True) + _quote_lines("msgstr", fields, wrap=True)
    )


def render_pot(entries: Iterable[PotEntry], header: str) -> str:
    parts = [header]
    for entry in entries:
        block = "".join(f"#. {line}\n" if i else f"#. type: {line}\n" for i, line in enumerate(entry.kind.split("\n")))
        block += format_references(entry.references)
        block += "#, no-wrap\n"
        block += _quote_lines("msgid", entry.msgid, wrap=False)
        block += 'msgstr ""\n'
        parts.append(block)
    return "\n".join(parts)


_DATE_LINE = re.compile(r'^"POT-Creation-Date: [^"\\]*\\n"$', re.MULTILINE)


def creation_date_of(text: str) -> str | None:
    match = re.search(r'^"POT-Creation-Date: ([^"\\]*)\\n"$', text, re.MULTILINE)
    return match.group(1) if match else None


def same_ignoring_refs_and_dates(old: str, new: str) -> bool:
    """po4a's ``move_po_if_needed``: ``diff -I'^#:' -I'^"POT-Creation-Date:' -I'^"PO-Revision-Date:'``."""

    def significant(text: str) -> list[str]:
        return [
            line
            for line in text.split("\n")
            if not line.startswith(("#:", '"POT-Creation-Date:', '"PO-Revision-Date:'))
        ]

    return significant(old) == significant(new)


def current_po_date() -> str:
    return time.strftime("%Y-%m-%d %H:%M%z")


# ---------------------------------------------------------------------------
# po4a.cfg compatibility
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ChapterSpec:
    name: str
    source: Path
    output: Path
    pot: Path
    po: Path
    refname: str


@dataclass(frozen=True)
class BookConfig:
    config: Path
    l10n_dir: Path
    source_dir: Path
    output_dir: Path
    package: str
    version: str
    copyright_holder: str
    chapters: tuple[ChapterSpec, ...]


def load_config(
    config: Path, *, l10n_dir: Path, source_dir: Path, output_dir: Path, repo_root: Path | None = None
) -> BookConfig:
    """Read the chapter list and package metadata from a po4a-style configuration file."""
    root = (repo_root or Path.cwd()).resolve()
    try:
        text = re.sub(r"\\\n", " ", config.read_text(encoding="utf-8"))
    except OSError as error:
        raise PoMarkdownError(f"cannot read {config}: {error}") from error
    package, version, holder = "PACKAGE", "VERSION", "Free Software Foundation, Inc."
    chapters: list[ChapterSpec] = []
    for line in text.splitlines():
        options = re.match(r"\s*\[options\]\s*(.*)", line)
        if options:
            words = shlex.split(options.group(1))
            for index, word in enumerate(words[:-1]):
                if word == "--package-name":
                    package = words[index + 1]
                elif word == "--package-version":
                    version = words[index + 1]
                elif word == "--copyright-holder":
                    holder = words[index + 1]
            continue
        entry = re.match(r"\s*\[type:\s*([^\]]+)\]\s*(.*)", line)
        if not entry:
            continue
        fields = shlex.split(entry.group(2), comments=True)
        if not fields or not fields[0].startswith("$(source)/"):
            raise PoMarkdownError(f"{config}: unsupported chapter entry: {line.strip()}")
        relative = fields[0].removeprefix("$(source)/")
        outputs = [value.split(":", 1)[1] for value in fields[1:] if value.startswith(("$lang:", "ja:"))]
        if len(outputs) != 1 or not outputs[0].startswith("$(output)/"):
            raise PoMarkdownError(f"{config}: expected one $(output) target for {relative}")
        pot_names = [value.split("=", 1)[1] for value in fields[1:] if value.startswith("pot=")]
        stem = pot_names[0] if pot_names else Path(relative).stem
        source = source_dir / relative
        source_abs = source.resolve()
        try:
            refname = source_abs.relative_to(root).as_posix()
        except ValueError:
            refname = source.as_posix()
        chapters.append(
            ChapterSpec(
                name=relative,
                source=source,
                output=output_dir / outputs[0].removeprefix("$(output)/"),
                pot=l10n_dir / "pot" / f"{stem}.pot",
                po=l10n_dir / "ja" / f"{stem}.po",
                refname=refname,
            )
        )
    if not chapters:
        raise PoMarkdownError(f"{config}: no chapters configured")
    return BookConfig(config, l10n_dir, source_dir, output_dir, package, version, holder, tuple(chapters))


# ---------------------------------------------------------------------------
# High-level operations
# ---------------------------------------------------------------------------


def chapter_units(book: BookConfig, sources: dict[Path, str] | None = None) -> dict[str, list[Unit]]:
    units: dict[str, list[Unit]] = {}
    for chapter in book.chapters:
        text = sources[chapter.source] if sources and chapter.source in sources else None
        if text is None:
            try:
                text = chapter.source.read_text(encoding="utf-8")
            except (OSError, UnicodeError) as error:
                raise PoMarkdownError(f"cannot read {chapter.source}: {error}") from error
        units[chapter.name] = extract_units(text, chapter.refname)
    return units


def build_pots(book: BookConfig, *, existing: dict[str, str] | None = None) -> dict[str, str]:
    """Return the per-chapter POT texts po4a would produce (keeping existing creation dates)."""
    units = chapter_units(book)
    catalog = merge_units(units[chapter.name] for chapter in book.chapters)
    now = current_po_date()
    pots: dict[str, str] = {}
    for chapter in book.chapters:
        prefix = chapter.refname + ":"
        selected = [entry for entry in catalog.values() if any(ref.startswith(prefix) for ref in entry.references)]
        previous = (existing or {}).get(chapter.name)
        if previous is None and chapter.pot.is_file():
            previous = chapter.pot.read_text(encoding="utf-8")
        date = (creation_date_of(previous) if previous else None) or now
        pots[chapter.name] = render_pot(selected, pot_header(book.package, book.version, date, book.copyright_holder))
    return pots


def _translation_map(catalog: PoCatalog, where: Path) -> dict[str, str]:
    mapping: dict[str, str] = {}
    for entry in catalog.active():
        if entry.msgstr and not entry.fuzzy:
            mapping[entry.msgid] = entry.msgstr
    return mapping


def extract_and_translate_text(
    text: str, refname: str, translations: dict[str, str], *, where: str = "", require_complete: bool = True
) -> tuple[set[str], str]:
    """Single-pass extraction and translation: returns (expected_msgids, translated_markdown)."""
    expected: set[str] = set()
    missing: list[str] = []

    def lookup(msgid: str, ref: str, _kind: str) -> str:
        expected.add(msgid)
        value = translations.get(msgid)
        if value is None:
            missing.append(ref)
            return msgid
        return value

    rendered = process_markdown(text, refname, lookup)
    if missing and require_complete:
        listed = ", ".join(missing[:5]) + (" ..." if len(missing) > 5 else "")
        raise PoMarkdownError(f"{where or refname}: {len(missing)} untranslated or fuzzy message(s) at {listed}")
    return expected, rendered


def translate_text(
    text: str, refname: str, translations: dict[str, str], *, where: str = "", require_complete: bool = True
) -> str:
    _, rendered = extract_and_translate_text(
        text, refname, translations, where=where, require_complete=require_complete
    )
    return rendered


def translate_chapter(chapter: ChapterSpec, *, require_complete: bool = True) -> str:
    try:
        source = chapter.source.read_text(encoding="utf-8")
    except (OSError, UnicodeError) as error:
        raise PoMarkdownError(f"cannot read {chapter.source}: {error}") from error
    catalog = read_po(chapter.po)
    return translate_text(
        source,
        chapter.refname,
        _translation_map(catalog, chapter.po),
        where=str(chapter.po),
        require_complete=require_complete,
    )


def catalog_problems(catalog: PoCatalog, where: Path) -> list[str]:
    """Completeness diagnostics equivalent to ``msgattrib --only-fuzzy/--untranslated``."""
    problems: list[str] = []
    active = catalog.active()
    if catalog.header is None:
        problems.append(f"{where}: missing header entry")
    elif "charset=UTF-8" not in catalog.header.msgstr:
        problems.append(f"{where}: header must declare charset=UTF-8")
    if any(entry.fuzzy for entry in active):
        problems.append(f"{where}: fuzzy translations remain")
    if any(not entry.msgstr for entry in active):
        problems.append(f"{where}: untranslated messages remain")
    return problems


def _write_if_changed(path: Path, content: str) -> bool:
    data = content.encode("utf-8")
    if path.is_file() and path.read_bytes() == data:
        return False
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, name = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    temporary = Path(name)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(data)
        temporary.chmod(0o644)
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)
    return True


FUZZY_THRESHOLD = 0.6


def _render_comment_lines(lines: Iterable[str], prefix: str) -> str:
    out: list[str] = []
    for line in lines:
        out.append(f"{prefix} {line}\n" if line else f"{prefix}\n")
    return "".join(out)


def _format_previous_msgid(previous_msgid: str) -> str:
    quoted = _quote_lines("msgid", previous_msgid, wrap=False)
    return "".join(f"#| {line}\n" for line in quoted.splitlines())


def _default_po_header(pot_catalog: PoCatalog, package: str, version: str) -> PoEntry:
    pot_date = creation_date_of(pot_catalog.header.msgstr) if pot_catalog.header else None
    creation = pot_date or current_po_date()
    header_str = (
        f"Project-Id-Version: {package} {version}\n"
        f"POT-Creation-Date: {creation}\n"
        f"PO-Revision-Date: {creation}\n"
        "Last-Translator: Automatically generated\n"
        "Language-Team: none\n"
        "Language: ja\n"
        "MIME-Version: 1.0\n"
        "Content-Type: text/plain; charset=UTF-8\n"
        "Content-Transfer-Encoding: 8bit\n"
        "Plural-Forms: nplurals=1; plural=0;\n"
    )
    return PoEntry(
        msgid="",
        msgstr=header_str,
        comments=[
            f"Japanese translations for {package} package.",
            "Automatically generated, 2026.",
            "",
        ],
    )


def _merge_header(old_po: PoCatalog | None, pot_catalog: PoCatalog, package: str, version: str) -> PoEntry:
    if old_po is None or old_po.header is None:
        return _default_po_header(pot_catalog, package, version)
    header = PoEntry(
        msgid="",
        msgstr=old_po.header.msgstr,
        flags=list(old_po.header.flags),
        comments=list(old_po.header.comments),
    )
    if pot_catalog.header is not None:
        new_date = re.search(r"^POT-Creation-Date: (.*)$", pot_catalog.header.msgstr, re.MULTILINE)
        if new_date:
            if re.search(r"^POT-Creation-Date: .*$", header.msgstr, re.MULTILINE):
                header.msgstr = re.sub(
                    r"^POT-Creation-Date: .*$",
                    f"POT-Creation-Date: {new_date.group(1)}",
                    header.msgstr,
                    count=1,
                    flags=re.MULTILINE,
                )
            else:
                header.msgstr = f"POT-Creation-Date: {new_date.group(1)}\n" + header.msgstr
    return header


def _best_fuzzy_match(target: str, candidates: list[PoEntry], *, threshold: float = FUZZY_THRESHOLD) -> PoEntry | None:
    best_entry: PoEntry | None = None
    best_score = threshold
    target_len = len(target)
    if target_len == 0:
        return None
    matcher = difflib.SequenceMatcher(a=target, autojunk=False)
    for candidate in candidates:
        cand_len = len(candidate.msgid)
        if cand_len == 0:
            continue
        if (2.0 * min(target_len, cand_len)) / (target_len + cand_len) < best_score:
            continue
        matcher.set_seq2(candidate.msgid)
        if matcher.real_quick_ratio() < best_score or matcher.quick_ratio() < best_score:
            continue
        score = matcher.ratio()
        if score >= best_score:
            best_score = score
            best_entry = candidate
    return best_entry


def merge_catalog(
    old_po: PoCatalog | None,
    pot_catalog: PoCatalog,
    *,
    compendium: dict[str, PoEntry] | None = None,
    package: str = "PACKAGE",
    version: str = "VERSION",
) -> str:
    """Merge a refreshed POT catalog into an existing PO catalog in memory (GNU msgmerge compatible)."""
    header = _merge_header(old_po, pot_catalog, package, version)
    old_active: dict[str, PoEntry] = {}
    old_obsolete: dict[str, PoEntry] = {}
    if old_po is not None:
        for entry in old_po.entries:
            if entry.obsolete:
                old_obsolete.setdefault(entry.msgid, entry)
            else:
                old_active[entry.msgid] = entry

    comp = compendium or {}
    pot_msgids = {entry.msgid for entry in pot_catalog.active()}
    chapter_fuzzy_pool = [
        entry
        for entry in (list(old_active.values()) + list(old_obsolete.values()))
        if entry.msgstr and entry.msgid not in pot_msgids
    ]
    compendium_fuzzy_pool: list[PoEntry] | None = None

    merged_entries: list[PoEntry] = []
    for pot_entry in pot_catalog.active():
        msgid = pot_entry.msgid
        base_flags = list(pot_entry.flags) if pot_entry.flags else ["no-wrap"]
        if msgid in old_active:
            old = old_active[msgid]
            flags = sorted(set(base_flags) | ({"fuzzy"} if old.fuzzy else set()))
            merged_entries.append(
                PoEntry(
                    msgid=msgid,
                    msgstr=old.msgstr,
                    flags=flags,
                    automatic=list(pot_entry.automatic),
                    references=list(pot_entry.references),
                    comments=list(old.comments),
                    previous=list(old.previous) if old.fuzzy else [],
                )
            )
            continue
        if msgid in old_obsolete and old_obsolete[msgid].msgstr:
            old = old_obsolete[msgid]
            flags = sorted(set(base_flags) | ({"fuzzy"} if old.fuzzy else set()))
            merged_entries.append(
                PoEntry(
                    msgid=msgid,
                    msgstr=old.msgstr,
                    flags=flags,
                    automatic=list(pot_entry.automatic),
                    references=list(pot_entry.references),
                    comments=list(old.comments),
                )
            )
            continue
        if msgid in comp and comp[msgid].msgstr and not comp[msgid].fuzzy:
            merged_entries.append(
                PoEntry(
                    msgid=msgid,
                    msgstr=comp[msgid].msgstr,
                    flags=sorted(set(base_flags)),
                    automatic=list(pot_entry.automatic),
                    references=list(pot_entry.references),
                )
            )
            continue
        fuzzy_match = _best_fuzzy_match(msgid, chapter_fuzzy_pool)
        if fuzzy_match is None and comp:
            if compendium_fuzzy_pool is None:
                compendium_fuzzy_pool = [
                    entry
                    for entry in comp.values()
                    if entry.msgstr and not entry.fuzzy and entry.msgid not in pot_msgids
                ]
            fuzzy_match = _best_fuzzy_match(msgid, compendium_fuzzy_pool)
        if fuzzy_match is not None:
            flags = sorted(set(base_flags) | {"fuzzy"})
            merged_entries.append(
                PoEntry(
                    msgid=msgid,
                    msgstr=fuzzy_match.msgstr,
                    flags=flags,
                    automatic=list(pot_entry.automatic),
                    references=list(pot_entry.references),
                    comments=list(fuzzy_match.comments),
                    previous=[
                        line.removeprefix("#| ") for line in _format_previous_msgid(fuzzy_match.msgid).splitlines()
                    ],
                )
            )
            continue
        merged_entries.append(
            PoEntry(
                msgid=msgid,
                msgstr="",
                flags=sorted(set(base_flags)),
                automatic=list(pot_entry.automatic),
                references=list(pot_entry.references),
            )
        )

    return render_po(header, merged_entries)


def render_po(header: PoEntry, entries: Iterable[PoEntry]) -> str:
    blocks: list[str] = []
    header_block = _render_comment_lines(header.comments, "#")
    if header.flags:
        header_block += "#, " + ", ".join(header.flags) + "\n"
    header_block += _quote_lines("msgid", "", wrap=True)
    header_block += _quote_lines("msgstr", header.msgstr, wrap=True)
    blocks.append(header_block)

    for entry in entries:
        block = _render_comment_lines(entry.comments, "#")
        block += _render_comment_lines(entry.automatic, "#.")
        block += format_references(entry.references)
        if entry.flags:
            block += "#, " + ", ".join(entry.flags) + "\n"
        if entry.previous:
            block += "".join(f"#| {line}\n" for line in entry.previous)
        block += _quote_lines("msgid", entry.msgid, wrap=False)
        block += _quote_lines("msgstr", entry.msgstr, wrap=False)
        blocks.append(block)
    return "\n".join(blocks)


def po_matches_pot(po_text: str, pot_text: str, where: str = "<po>") -> bool:
    """True when the PO has no obsolete/fuzzy leftovers and exactly the POT's active msgids in order."""
    try:
        po = parse_po(po_text, where)
        pot = parse_po(pot_text, where + " (pot)")
    except PoMarkdownError:
        return False
    if any(entry.obsolete for entry in po.entries):
        return False
    return [entry.msgid for entry in po.active()] == [entry.msgid for entry in pot.active()]


def update_catalogs(book: BookConfig, *, force: bool = False, verbose: bool = True) -> list[str]:
    """Refresh POT files and merge only the PO files whose English skeleton changed.

    Returns the names of chapters whose PO was merged.
    """
    pots = build_pots(book)
    pot_changed: set[str] = set()
    for chapter in book.chapters:
        new = pots[chapter.name]
        old = chapter.pot.read_text(encoding="utf-8") if chapter.pot.is_file() else None
        if old is not None and same_ignoring_refs_and_dates(old, new) and not force:
            if old != new:
                # Keep the policy of not rewriting a POT for reference-only drift.
                pots[chapter.name] = old
            continue
        if _write_if_changed(chapter.pot, new):
            pot_changed.add(chapter.name)

    parsed_pos: dict[str, PoCatalog] = {}
    dirty: list[ChapterSpec] = []
    for chapter in book.chapters:
        if chapter.po.is_file():
            po_text = chapter.po.read_text(encoding="utf-8")
            needs_merge = (
                force or chapter.name in pot_changed or not po_matches_pot(po_text, pots[chapter.name], str(chapter.po))
            )
        else:
            needs_merge = True
        if needs_merge:
            dirty.append(chapter)
    if not dirty:
        return []

    compendium: dict[str, PoEntry] = {}
    for chapter in book.chapters:
        if not chapter.po.is_file():
            continue
        catalog = read_po(chapter.po)
        parsed_pos[chapter.name] = catalog
        for entry in catalog.active():
            if entry.msgstr and not entry.fuzzy and entry.msgid not in compendium:
                compendium[entry.msgid] = entry

    merged: list[str] = []
    for chapter in dirty:
        pot_catalog = parse_po(pots[chapter.name], str(chapter.pot))
        old_po = parsed_pos.get(chapter.name)
        new_text = merge_catalog(
            old_po,
            pot_catalog,
            compendium=compendium,
            package=book.package,
            version=book.version,
        )
        old_text = chapter.po.read_text(encoding="utf-8") if chapter.po.is_file() else None
        if old_text is not None and same_ignoring_refs_and_dates(old_text, new_text):
            continue
        _write_if_changed(chapter.po, new_text)
        merged.append(chapter.name)
        if verbose:
            print(f"updated {chapter.po}")
    return merged


def generate(book: BookConfig, *, write: bool) -> dict[str, str]:
    rendered: dict[str, str] = {}
    for chapter in book.chapters:
        rendered[chapter.name] = translate_chapter(chapter)
    if write:
        for chapter in book.chapters:
            _write_if_changed(chapter.output, rendered[chapter.name])
    return rendered


def implementation_fingerprint() -> str:
    return hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


# ---------------------------------------------------------------------------
# Command line
# ---------------------------------------------------------------------------


def _book_from_args(args: argparse.Namespace) -> BookConfig:
    return load_config(
        args.config,
        l10n_dir=args.l10n_dir,
        source_dir=args.source_dir,
        output_dir=args.output_dir,
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=["extract", "update", "translate", "check"])
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--l10n-dir", type=Path, required=True)
    parser.add_argument("--source-dir", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    parser.add_argument("--force", action="store_true", help="rewrite POT files and re-merge every PO file")
    args = parser.parse_args(argv)
    try:
        book = _book_from_args(args)
        if args.command == "extract":
            pots = build_pots(book)
            for chapter in book.chapters:
                _write_if_changed(chapter.pot, pots[chapter.name])
        elif args.command == "update":
            update_catalogs(book, force=args.force)
        elif args.command == "translate":
            generate(book, write=True)
        else:
            stale = [
                str(chapter.output)
                for chapter, text in zip(book.chapters, generate(book, write=False).values(), strict=True)
                if not chapter.output.is_file() or chapter.output.read_text(encoding="utf-8") != text
            ]
            if stale:
                raise PoMarkdownError("generated Markdown is stale: " + ", ".join(stale))
    except PoMarkdownError as error:
        print(f"po_markdown: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
