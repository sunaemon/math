#!/usr/bin/env python3
"""Check English source and Japanese PO translations against the shared terminology glossary.

Read-only. Explicit avoid lists check rendered text; opt-in definition keys check
termdefine displays. Ambiguous variants can be restricted to English source
phrases. This does not infer translations or rewrite mathematical content.
YAML is read with the repository's existing Pandoc dependency, as in book-filter.

Exit codes: 0 success, 1 validation or execution failure, 2 command-line usage error.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from check_translation_structure import (
    StructureParseError,
    _brace_argument,
    _content_text,
    _is_escaped,
    _mask_hidden_term_identities,
    _replace_ranges,
)
from project_translation_sourcemap import PoMessage, ProjectionError, read_po


class TerminologyError(ValueError):
    """Invalid glossary or unsupported input; never silently disable a rule."""


@dataclass(frozen=True)
class Rule:
    id: str
    preferred: str
    avoid: tuple[str, ...]
    source_terms: tuple[str, ...]
    definition_keys: tuple[str, ...]
    definition_forms: tuple[str, ...]
    language: str = "ja"
    require_preferred: bool = False


@dataclass(frozen=True)
class Glossary:
    terms: int
    rules: tuple[Rule, ...]
    translations: tuple[tuple[str, str], ...] = ()


def _meta_value(node: dict[str, Any]) -> Any:
    kind, value = node["t"], node["c"]
    if kind == "MetaMap":
        return {key: _meta_value(item) for key, item in value.items()}
    if kind == "MetaList":
        return [_meta_value(item) for item in value]
    if kind in {"MetaString", "MetaBool"}:
        return value
    if kind == "MetaInlines":
        result = []
        for inline in value:
            if inline["t"] == "Str":
                result.append(inline["c"])
            elif inline["t"] in {"Space", "SoftBreak", "LineBreak"}:
                result.append(" ")
            else:
                raise TerminologyError("glossary values must be plain text, without Markdown markup")
        return "".join(result)
    raise TerminologyError(f"unsupported glossary value: {kind}; use plain strings or lists")


def _string(value: Any, name: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise TerminologyError(f"{name}: expected a nonempty string")
    return value


def _strings(value: Any, name: str) -> tuple[str, ...]:
    if not isinstance(value, list):
        raise TerminologyError(f"{name}: expected a list of strings")
    values = tuple(_string(item, name) for item in value)
    if len(set(values)) != len(values):
        raise TerminologyError(f"{name}: duplicate values")
    return values


_COMPACT_WS = re.compile(r"\s+")
_RAW_TEX = re.compile(r"(?m)^[ ]{0,3}(?P<fence>`{3,}|~{3,})[ \t]*\{=(?:latex|tex)\}[ \t]*\n")
_MATHMETA = re.compile(r"\\begin\{mathmeta\}.*?\\end\{mathmeta\}", re.DOTALL)


def _compact(text: str) -> str:
    return _COMPACT_WS.sub("", text)


def _english_words(text: str) -> str:
    return " ".join(text.casefold().split())


def _compile_word_pattern(phrase: str) -> tuple[str, re.Pattern[str]]:
    normalized = _english_words(phrase)
    return normalized, re.compile(r"(?<!\w)" + re.escape(normalized) + r"(?!\w)")


def _contains_words(text: str, phrase: str) -> bool:
    normalized, pattern = _compile_word_pattern(phrase)
    return normalized in text and pattern.search(text) is not None


@dataclass(frozen=True)
class _CompiledRule:
    rule: Rule
    compact_preferred: str
    compact_avoid: tuple[tuple[str, str], ...]
    en_avoid: tuple[tuple[str, str, re.Pattern[str]], ...]
    source_terms: tuple[tuple[str, re.Pattern[str]], ...]
    compact_def_forms: frozenset[str]


@dataclass(frozen=True)
class _CompiledGlossary:
    en_rules: tuple[_CompiledRule, ...]
    ja_rules: tuple[_CompiledRule, ...]
    def_rules_by_key: dict[str, tuple[_CompiledRule, ...]]


_COMPILED_CACHE: dict[int, tuple[Glossary, _CompiledGlossary]] = {}


def _compile_glossary(glossary: Glossary) -> _CompiledGlossary:
    cached = _COMPILED_CACHE.get(id(glossary))
    if cached is not None and cached[0] is glossary:
        return cached[1]
    en_rules: list[_CompiledRule] = []
    ja_rules: list[_CompiledRule] = []
    def_by_key: dict[str, list[_CompiledRule]] = {}
    for rule in glossary.rules:
        compiled = _CompiledRule(
            rule=rule,
            compact_preferred=_compact(rule.preferred),
            compact_avoid=tuple((variant, _compact(variant)) for variant in rule.avoid),
            en_avoid=tuple((variant, *_compile_word_pattern(variant)) for variant in rule.avoid)
            if rule.language == "en"
            else (),
            source_terms=tuple(_compile_word_pattern(term) for term in rule.source_terms),
            compact_def_forms=frozenset(_compact(form) for form in rule.definition_forms),
        )
        if rule.language == "en":
            en_rules.append(compiled)
        else:
            ja_rules.append(compiled)
            for key in rule.definition_keys:
                def_by_key.setdefault(key, []).append(compiled)
    result = _CompiledGlossary(
        en_rules=tuple(en_rules),
        ja_rules=tuple(ja_rules),
        def_rules_by_key={key: tuple(items) for key, items in def_by_key.items()},
    )
    if len(_COMPILED_CACHE) > 32:
        _COMPILED_CACHE.clear()
    _COMPILED_CACHE[id(glossary)] = (glossary, result)
    return result


def parse_glossary(data: Any) -> Glossary:
    if not isinstance(data, dict) or str(data.get("version")) != "1" or data.get("language") != "ja":
        raise TerminologyError("expected glossary version 1, language ja")
    if set(data) - {"version", "language", "terms", "spellings"}:
        raise TerminologyError("unknown glossary field")
    terms = data.get("terms")
    spellings = data.get("spellings", [])
    if not isinstance(terms, list) or not terms or not isinstance(spellings, list):
        raise TerminologyError("terms must be a nonempty list; spellings must be a list")
    ids: set[str] = set()
    english_keys: set[str] = set()
    definition_keys: set[str] = set()
    rules = []
    for entries, is_term in ((terms, True), (spellings, False)):
        for entry in entries:
            if not isinstance(entry, dict):
                raise TerminologyError("glossary entries must be objects")
            allowed = {"id", "avoid", "note"}
            allowed |= (
                {
                    "english",
                    "japanese",
                    "reading",
                    "status",
                    "source_terms",
                    "require_preferred",
                    "definition_keys",
                    "definition_forms",
                }
                if is_term
                else {"preferred", "language"}
            )
            unknown = set(entry) - allowed
            if unknown:
                raise TerminologyError(f"{entry.get('id', '?')}: unknown fields {sorted(unknown)}")
            identity = _string(entry.get("id"), "id")
            if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", identity) or identity in ids:
                raise TerminologyError(f"invalid or duplicate id: {identity}")
            ids.add(identity)
            preferred = _string(entry.get("japanese" if is_term else "preferred"), identity)
            if "note" in entry:
                _string(entry["note"], f"{identity}.note")
            if is_term:
                english = _string(entry.get("english"), f"{identity}.english")
                if english in english_keys:
                    raise TerminologyError(f"duplicate English index key: {english}")
                english_keys.add(english)
                if entry.get("status") not in {"draft", "approved"}:
                    raise TerminologyError(f"{identity}: expected draft or approved status")
                if "reading" in entry:
                    _string(entry["reading"], f"{identity}.reading")
            avoid = _strings(entry.get("avoid", []), f"{identity}.avoid")
            language = entry.get("language", "ja")
            if language not in ("en", "ja"):
                raise TerminologyError(f"{identity}: expected language en or ja")
            source = _strings(entry.get("source_terms", []), f"{identity}.source_terms")
            keys = _strings(entry.get("definition_keys", []), f"{identity}.definition_keys")
            forms = _strings(entry.get("definition_forms", [preferred]), f"{identity}.definition_forms")
            required = entry.get("require_preferred", False)
            if not isinstance(required, bool) or (required and not source):
                raise TerminologyError(f"{identity}: require_preferred needs a boolean and source_terms")
            if source and not (avoid or required) or "definition_forms" in entry and not keys or not forms:
                raise TerminologyError(f"{identity}: scope/forms without corresponding checks")
            if language == "en":
                if not avoid or any(_contains_words(_english_words(preferred), v) for v in avoid):
                    raise TerminologyError(f"{identity}: empty or conflicting English spelling rule")
            elif any(_compact(v) in _compact(form) for v in avoid for form in (preferred, *forms)):
                raise TerminologyError(f"{identity}: an avoided spelling conflicts with an accepted form")
            if definition_keys.intersection(keys):
                raise TerminologyError(f"{identity}: duplicate definition key")
            definition_keys.update(keys)
            if avoid or keys or required:
                rules.append(Rule(identity, preferred, avoid, source, keys, forms, language, required))
    # Prevent a global rule from rejecting another entry's accepted spelling.
    for rule in rules:
        if rule.language == "en":
            for other in rules:
                if other.language == "en" and any(
                    _contains_words(_english_words(other.preferred), v) for v in rule.avoid
                ):
                    raise TerminologyError(f"{rule.id}: conflicts with English spelling for {other.id}")
        elif not rule.source_terms:
            for entry in terms:
                accepted = [entry["japanese"], *entry.get("definition_forms", [])]
                if any(_compact(v) in _compact(form) for v in rule.avoid for form in accepted):
                    raise TerminologyError(f"{rule.id}: conflicts with preferred spelling for {entry['id']}")
    return Glossary(len(terms), tuple(rules), tuple((entry["english"], entry["japanese"]) for entry in terms))


def load_glossary(path: Path) -> Glossary:
    text = path.read_text(encoding="utf-8")
    result = subprocess.run(
        ["pandoc", "-f", "markdown-smart", "-t", "json"],
        input=f"---\n{text}\n---\n",
        text=True,
        capture_output=True,
        check=False,
    )
    if result.returncode:
        raise TerminologyError(f"{path}: cannot parse YAML: {result.stderr.strip()}")
    try:
        meta = json.loads(result.stdout)["meta"]
        return parse_glossary({key: _meta_value(value) for key, value in meta.items()})
    except (KeyError, TypeError, json.JSONDecodeError) as error:
        raise TerminologyError(f"{path}: invalid glossary metadata") from error


_DEFINITION = re.compile(r"\\termdefine(?P<alias>as)?\s*(?=\{)")
_HIDDEN = re.compile(
    r"§\{[^}]*\}|\{#[^}]*\}|\\(?:label|ref|pageref|index|cite\w*)\{[^}]*\}"
    r"|\[@[^\]]*\]|\]\([^)]*\)|\\(?:href|url)\{[^}]*\}"
)


def _definitions(content: str) -> list[tuple[str, str]]:
    result = []
    for match in _DEFINITION.finditer(content):
        key, end = _brace_argument(content, match.end())
        display = key
        if match["alias"]:
            while end < len(content) and content[end].isspace():
                end += 1
            display, _end = _brace_argument(content, end)
        result.append((" ".join(key.split()), display))
    return result


def _visible_prose(text: str) -> tuple[str, str]:
    content = _content_text(text)
    hidden = []
    # In Markdown, percent signs remain prose. Only explicitly raw TeX fences
    # interpret them as comments; mathmeta is hidden as a complete environment.
    if "```" in text or "~~~" in text:
        for opening in _RAW_TEX.finditer(text):
            closing = re.search(
                rf"(?m)^[ ]{{0,3}}{re.escape(opening['fence'][0])}{{{len(opening['fence'])},}}[ \t]*$",
                text[opening.end() :],
            )
            end = len(content) if closing is None else opening.end() + closing.start()
            for match in re.finditer("%", content[opening.end() : end]):
                start = opening.end() + match.start()
                if not _is_escaped(content, start):
                    line_end = content.find("\n", start, end)
                    hidden.append((start, end if line_end < 0 else line_end))
    if "mathmeta" in content:
        hidden.extend(match.span() for match in _MATHMETA.finditer(content))
    if hidden:
        content = _replace_ranges(content, hidden)
    visible = _mask_hidden_term_identities(content)
    # Keep excluded spans as barriers, so phrases cannot join across code or keys.
    if len(visible) != len(text):
        raise ValueError("term masking must preserve source offsets")
    if visible != text:
        visible = "".join("\0" if a != b else b for a, b in zip(text, visible, strict=True))
    return content, _HIDDEN.sub("\0", visible)


def check_message(message: PoMessage, glossary: Glossary) -> list[str]:
    compiled = _compile_glossary(glossary)
    content, visible = _visible_prose(message.msgstr)
    definitions = _definitions(content) if "\\termdefine" in content else []
    visible = _compact(visible)
    source: str | None = None
    english: str | None = None
    errors: list[str] = []
    if compiled.en_rules:
        english = _english_words(_visible_prose(message.msgid)[1])
        for item in compiled.en_rules:
            for variant, normalized, pattern in item.en_avoid:
                if normalized in english and pattern.search(english) is not None:
                    errors.append(f"{item.rule.id}: English source: avoid {variant!r}; use {item.rule.preferred!r}")
    for item in compiled.ja_rules:
        rule = item.rule
        missing_preferred = rule.require_preferred and item.compact_preferred not in visible
        matched_avoid = [variant for variant, compact_variant in item.compact_avoid if compact_variant in visible]
        if missing_preferred or matched_avoid:
            if not item.source_terms:
                in_scope = True
            else:
                if source is None:
                    source = _english_words(message.msgid)
                in_scope = any(norm in source and pat.search(source) is not None for norm, pat in item.source_terms)
            if in_scope:
                if missing_preferred:
                    errors.append(f"{rule.id}: expected {rule.preferred!r} in translation")
                for variant in matched_avoid:
                    errors.append(f"{rule.id}: avoid {variant!r}; use {rule.preferred!r}")
    for key, display in definitions:
        for item in compiled.def_rules_by_key.get(key, ()):
            if _compact(display) not in item.compact_def_forms:
                errors.append(
                    f"{item.rule.id}: definition {key!r} displays {display!r}; expected {item.rule.definition_forms!r}"
                )
    return errors


def check_catalogs(paths: list[Path], glossary: Glossary) -> list[str]:
    diagnostics = []
    for path in paths:
        for message in read_po(path):
            for diagnostic in check_message(message, glossary):
                diagnostics.append(f"{path}:{message.line}: {diagnostic}")
    return diagnostics


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--glossary", type=Path, default=Path("polish-space-ja/l10n/glossary-ja.yaml"))
    parser.add_argument("catalogs", nargs="*", type=Path)
    args = parser.parse_args(argv)
    paths = args.catalogs or sorted((args.glossary.parent / "ja").glob("*.po"))
    try:
        if not paths:
            raise TerminologyError("no PO catalogs to check")
        glossary = load_glossary(args.glossary)
        errors = check_catalogs(paths, glossary)
        if errors:
            print("\n".join(errors), file=sys.stderr)
            return 1
    except (OSError, UnicodeError, TerminologyError, ProjectionError, StructureParseError) as error:
        print(f"translation terminology check failed: {error}", file=sys.stderr)
        return 1
    print(f"translation terminology OK: {len(paths)} catalogs, {glossary.terms} terms, {len(glossary.rules)} rules")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
