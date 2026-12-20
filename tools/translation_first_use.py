"""Locate glossary spellings and formal definitions in each edition's reading order."""

import bisect
import csv
import json
import re
from pathlib import Path

from check_translation_terms import load_glossary
from extract_translation_phrases import mask

ROOT = Path(__file__).resolve().parents[1]


def normalized(text):
    return " ".join(text.casefold().replace("--", "–").split())


def scan(chapters, terms, japanese):
    """Keep first printed form and index key separately, including forward mentions."""
    first, indexed, definitions = {}, {}, {}
    todo = set(terms)
    for chapter in chapters:
        raw = chapter.read_text(encoding="utf8")
        visible, labels = mask(raw)
        lines = raw.splitlines()
        offsets = [i for i, c in enumerate(raw) if c == "\n"]

        def locate(pos, offsets=offsets, chapter=chapter, lines=lines):
            line = bisect.bisect_left(offsets, pos)
            return (f"{chapter.stem}:{line + 1}", lines[line].strip())

        for (start, _), (key, kind) in sorted(labels.items()):
            key = normalized(key)
            indexed.setdefault(key, locate(start))
            if kind == "定義":
                definitions.setdefault(key, locate(start))
        # Match across soft wraps, never across paragraphs.
        spans = list(re.finditer(r"\S+|\n[ \t]*\n", visible))
        chunks = []
        ends = []
        length = 0
        for m in spans:
            token = normalized(m[0]) or "◆"
            chunks.append(token)
            length += len(token) + (not japanese)
            ends.append(length)
        text = ("" if japanese else " ").join(chunks)
        for term in sorted(todo):
            needle = normalized(term)
            if japanese:
                needle = needle.replace(" ", "")
            if not needle:
                continue
            pos = text.find(needle)
            while pos >= 0 and not japanese:
                end = pos + len(needle)
                if (pos == 0 or not text[pos - 1].isalnum()) and re.match(r"(?:s|es)?(?!\w)", text[end : end + 4]):
                    break
                pos = text.find(needle, pos + 1)
            if pos < 0:
                continue
            idx = bisect.bisect_right(ends, pos)
            first[term] = locate(spans[idx].start() + pos - (ends[idx - 1] if idx else 0))
            todo.remove(term)
    return first, indexed, definitions


def main():
    glossary = load_glossary(ROOT / "polish-space-ja/l10n/glossary-ja.yaml")
    info = []
    for lang, folder in enumerate(["polish-space", "polish-space-ja"]):
        manifest = ROOT / folder / json.loads((ROOT / folder / "manifest.json").read_text())["bookManifest"]
        chapters = [ROOT / p for p in json.loads(manifest.read_text())["chapters"]]
        info.append(scan(chapters, [pair[lang] for pair in glossary.translations], lang == 1))
    out = ROOT / "build/translation-phrases/first-use.tsv"
    out.parent.mkdir(exist_ok=True, parents=True)
    with out.open("w", encoding="utf-8-sig", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(
            ["英語", "日本語", "日本語の照合状況"]
            + [lang + label for lang in ["英", "日"] for label in ["表記の初出", "初出行", "索引語の初出", "定義タグ"]]
        )
        order = {chapter.stem: i for i, chapter in enumerate(chapters)}

        def position(hit):
            if hit is None:
                return (len(order), 0)
            stem, line = hit[0].rsplit(":", 1)
            return order[stem], int(line)

        def reading_order(pair):
            return position(info[1][0].get(pair[1])), pair[0]

        for pair in sorted(glossary.translations, key=reading_order):
            key = normalized(pair[0])
            first_ja, indexed_ja, defs_ja = info[1]
            hit = first_ja.get(pair[1])
            definition = defs_ja.get(key)
            if not hit:
                status = "索引語のみ" if key in indexed_ja else "表記・索引語とも一致なし"
            elif not definition:
                status = "同名の定義タグなし"
            elif position(hit) < position(definition):
                status = "定義タグより前に表記あり"
            else:
                status = "定義タグと同じ行か後に表記あり"
            row = [*pair, status]
            for term, (first, index, defs) in zip(pair, info, strict=True):
                row.extend(first.get(term, ("", "")))
                row.extend(source.get(key, ("", ""))[0] for source in (index, defs))
            writer.writerow(row)
    print(out, len(glossary.translations))


if __name__ == "__main__":
    main()
