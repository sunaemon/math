#!/usr/bin/env python3
"""Extract overlapping Japanese noun phrases from the translated book for human review."""

from __future__ import annotations

import argparse
import csv
import json
import re
import subprocess
import unicodedata
from bisect import bisect_right
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path

from check_translation_structure import _TERM_MACRO, _brace_argument, _content_text, _replace_ranges
from check_translation_terms import _HIDDEN, load_glossary
from project_translation_sourcemap import load_projections
from translation_collocations import english_pairs, japanese_pairs, write_collocations

ROOT = Path(__file__).resolve().parents[1]
JA = ROOT / "polish-space-ja"
JAPANESE = re.compile(r"[一-龯々ァ-ヶぁ-ん]")
# Keep non-prose as a boundary, not whitespace that could join unrelated nouns.
SKIP = re.compile(
    r"\\begin\{(?P<env>mathmeta|align\*?|equation\*?|gather\*?|displaymath|multline\*?|eqnarray\*?)\}.*?\\end\{(?P=env)\}"
    r"|(?<!\\)\$\$.*?(?<!\\)\$\$|(?<!\\)\$(?!\$).*?(?<!\\)\$|\\\(.*?\\\)|\\\[.*?\\\]"
    r"|\\(?:begin|end)\{[^}]+\}|https?://[^\s）]+|\\[A-Za-z]+\*?",
    re.DOTALL,
)
BOUNDARY = re.compile(r"[。．、，！？：；「」『』（）【】〈〉〔〕\[\]{}#|,;:!?…/◆]+|\n\s*\n")
STOP = {
    "これ",
    "それ",
    "あれ",
    "ここ",
    "そこ",
    "もの",
    "こと",
    "とき",
    "ため",
    "よう",
    "うち",
    "まま",
    "もと",
    "ところ",
    "次",
    "上",
    "下",
    "場合",
    "方",
    "本節",
    "本章",
    "以上",
    "以下",
    "他",
    "後",
    "前",
    "今",
    "各",
    "任意",
    "同じ",
    "すべて",
    "一つ",
    "二つ",
    "三つ",
    "すなわち",
    "例",
    "第",
}


@dataclass(frozen=True)
class Token:
    text: str
    pos: str
    kind: str
    form: str


@dataclass
class Evidence:
    kinds: set[str] = field(default_factory=set)
    heads: set[str] = field(default_factory=set)
    keys: set[str] = field(default_factory=set)
    hits: list[tuple[str, int, str] | tuple[str, int, str, int | None]] = field(default_factory=list)


def mask(text: str):
    """Retain source offsets and collect visible, explicitly indexed term spans."""
    content = _content_text(text)
    hidden = []
    labels = {}
    for m in _TERM_MACRO.finditer(content):
        start = m.end()
        while content[start].isspace():
            start += 1
        key, end = _brace_argument(content, start)
        if m["operation"] == "ref":
            hidden.append((m.start(), end))
            continue
        if m[0].endswith("as"):
            start = end
            while content[start].isspace():
                start += 1
            _, end = _brace_argument(content, start)
        hidden.extend([(m.start(), start + 1), (end - 1, end)])
        left, right = start + 1, end - 1
        while left < right and content[left].isspace():
            left += 1
        while left < right and content[right - 1].isspace():
            right -= 1
        if left < right:
            labels[left, right] = (" ".join(key.split()), "定義" if m["operation"] == "define" else "索引参照")
    visible = _replace_ranges(content, hidden)

    def barrier(m):
        return "◆" + re.sub(r"[^\n]", " ", m[0][1:])

    visible = SKIP.sub(barrier, _HIDDEN.sub(barrier, visible))
    return visible.replace("*", " "), labels


def tokenize(clauses: list[str], mecab: str):
    """One bounded MeCab invocation per chapter. Fail if token alignment is lost."""
    fmt = r"%m\t%f[0]\t%f[1]\t%f[5]\n"
    proc = subprocess.run(
        [mecab, "-b", "1048576", "-F", fmt, "-U", fmt, "-E", r"EOS\n"],
        input="\n".join(clauses) + "\n",
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    tokens = []
    count = 0
    for line in proc.stdout.splitlines():
        if line != "EOS":
            tokens.append(Token(*line.split("\t")))
            continue
        if count >= len(clauses) or "".join(t.text for t in tokens) != clauses[count]:
            raise ValueError(f"MeCab input/output mismatch at clause {count + 1}")
        yield math_tokens(tokens)
        count += 1
        tokens = []
    if count != len(clauses):
        raise ValueError(f"Expected {len(clauses)} clauses, got {count}")


def math_tokens(tokens):
    """Correct IPADIC splits without changing the manuscript's character offsets."""
    result = []
    for t in tokens:
        if result and result[-1].text in {"単", "全"} and t.text == "射と":
            # IPADIC sometimes reads the particle in 単射となる as part of a verb.
            result[-1] = Token(result[-1].text + "射", "名詞", "一般", "")
            result.append(Token("と", "助詞", "格助詞", ""))
        elif result and (result[-1].text, t.text) in {
            ("可", "測"),
            ("単", "射"),
            ("全", "射"),
            ("互いに", "素"),
        }:
            result[-1] = Token(result[-1].text + t.text, "名詞", "一般", "")
        elif len(result) >= 2 and result[-2].text == "開か" and result[-1].text == "つ" and t.text == "閉":
            result[-2:] = [Token("開かつ閉", "名詞", "一般", "")]
        elif result and result[-1].text == "第" and t.kind == "数":
            result[-1] = Token("第" + t.text, "名詞", "数", "")
        else:
            result.append(t)
    return result


def noun(t):
    return t.pos in {"名詞", "接頭詞"} and t.kind not in {"非自立", "代名詞", "副詞可能", "特殊"} and t.text not in STOP


def modifier(gap):
    """Recognize the material between a left nominal and the head it modifies."""
    text = "".join(t.text for t in gap)
    if text in {
        "の",
        "な",
        "的な",
        "でない",
        "ではない",
        "である",
        "による",
        "に対する",
        "における",
        "に関する",
        "としての",
        "からの",
        "への",
        "との",
    }:
        return "連体修飾"
    if not gap or gap[0].text not in {"を", "が", "と", "に", "で", "から", "も", "の", "は"}:
        return None
    # A finite predicate must immediately precede the head. Allow a verbal
    # noun followed by する and auxiliary chains such as されている or しない.
    tail = gap[1:]
    if tail and tail[0].kind == "サ変接続":
        tail = tail[1:]
    if not tail or tail[0].pos not in {"動詞", "形容詞"}:
        return None
    if any(t.pos not in {"動詞", "助動詞", "形容詞"} and t.text not in {"て", "で"} for t in tail):
        return None
    if tail[-1].form in {"基本形", "体言接続", "連体形"}:
        return "関係節"
    return None


def phrases(tokens, *, heads=None):
    """Bottom-up local grammar. Return token intervals, including nested noun phrases."""
    atoms = []
    i = 0
    while i < len(tokens):
        if not noun(tokens[i]):
            i += 1
            continue
        a = i
        while i < len(tokens) and noun(tokens[i]):
            i += 1
        if i < len(tokens) and tokens[i].pos == "動詞" and tokens[i - 1].kind == "サ変接続":
            continue
        if tokens[a].kind == "接尾" or all(t.kind == "数" for t in tokens[a:i]):
            continue
        atoms.append((a, i))
    ends = defaultdict(list)
    for a, b in atoms:
        # The last nominal atom is the head of an attributive phrase.
        if heads is not None:
            heads[b] = a
        ends[b].append((a, 0))
        yield a, b, "複合名詞" if b - a > 1 else "名詞"
        if a and tokens[a - 1].pos == "形容詞" and tokens[a - 1].form == "基本形":
            ends[b].append((a - 1, 1))
            yield a - 1, b, "連体修飾"
        if a >= 2 and tokens[a - 2].text == "閉じ" and tokens[a - 1].text == "た":
            ends[b].append((a - 2, 1))
            yield a - 2, b, "連体修飾"
        for end in range(max(1, a - 7), a):
            if end not in ends:
                continue
            kind = modifier(tokens[end:a])
            if not kind:
                continue
            for start, depth in ends[end]:
                if depth >= 2 or b - start > 15:
                    continue
                ends[b].append((start, depth + 1))
                yield start, b, kind


class Contexts:
    """Look up an English passage only when its Japanese span is verified by the PO projection."""

    def __init__(self, projection):
        self.source = projection.source_text
        self.starts = [0] + [m.end() for m in re.finditer("\n", self.source)]
        self.ranges = sorted(projection.segments or [], key=lambda s: s.target_start)
        self.offsets = [s.target_start for s in self.ranges]
        self.ends = []
        end = 0
        for s in self.ranges:
            end = max(end, s.target_end)
            self.ends.append(end)

    def lookup(self, a, b):
        # Repeated paragraphs may have overlapping matches. Never guess between two distinct sources.
        matches = {}
        for i in range(bisect_right(self.offsets, a) - 1, -1, -1):
            if self.ends[i] < b:
                break
            s = self.ranges[i]
            if s.target_end < b:
                continue
            part = next((v for v in s.subsegments or () if v.target_start <= a and b <= v.target_end), s)
            matches[s.target_start, s.target_end] = matches.get((s.target_start, s.target_end), set()) | {
                (part.source_start, part.source_end, s.refinement if part is not s else "po-message")
            }
        # A short PO message may also occur verbatim inside a longer one.
        # Use the inner match only when it is contained in every competing range.
        if not matches:
            return None
        inner = (max(x for x, y in matches), min(y for x, y in matches))
        matches = matches.get(inner, set())
        if len(matches) != 1:
            return None
        start, end, mode = matches.pop()
        return (bisect_right(self.starts, start), mode, " ".join(_content_text(self.source[start:end]).split()))


def collect(text, chapter, entries, mecab="mecab", *, contexts=None, passages=None):
    visible, labels = mask(text)
    starts = [0] + [m.end() for m in re.finditer("\n", text)]
    spans = {}
    for (a, b), (key, kind) in labels.items():
        name = re.sub(r"\s+", "", text[a:b])
        spans[a, b] = (name, kind, key)
    pieces = []
    last = 0
    for split in BOUNDARY.finditer(visible + "◆"):
        raw = visible[last : split.start()]
        if JAPANESE.search(raw):
            offsets = [last + i for i, c in enumerate(raw) if not c.isspace()]
            pieces.append(("".join(visible[i] for i in offsets), offsets))
        last = split.end()
    if pieces:
        for (clause, offsets), tokens in zip(pieces, tokenize([p[0] for p in pieces], mecab), strict=True):
            indices = [0]
            for t in tokens:
                indices.append(indices[-1] + len(t.text))
            heads = {}
            for i, j, kind in phrases(tokens, heads=heads):
                x, y = indices[i], indices[j]
                name = clause[x:y]
                if not 2 <= len(name) <= 38 or not JAPANESE.search(name) or name in STOP:
                    continue
                if not re.fullmatch(r"[\w々ー][\w々ー–−-]*[\w々ー]", name) or not re.search(r"[一-龯ァ-ヶ]", name):
                    continue
                span = (offsets[x], offsets[y - 1] + 1)
                if heads[j] > i:
                    entries[name].heads.add(clause[indices[heads[j]] : y])
                if span in labels:
                    entries[spans[span][0]].kinds.add(kind)
                else:
                    spans[span] = (name, kind, "")
    for (a, b), (name, kind, key) in sorted(spans.items()):
        item = entries[name]
        item.kinds.add(kind)
        if key:
            item.keys.add(key)
        context = visible[max(0, a - 32) : a] + name + visible[b : b + 36]
        sample = re.sub(r"\s+", "", context).replace("◆", "…")
        hit = (chapter, bisect_right(starts, a), sample)
        if contexts is not None:
            passage = contexts.lookup(a, b)
            hit += (passages.setdefault(passage, len(passages)) if passage else None,)
        item.hits.append(hit)


def rows(entries, translations):
    known = defaultdict(set)
    for english, japanese in translations:
        known[re.sub(r"\s+", "", japanese)].add(english)
    result = []
    for name, item in entries.items():
        chapters = len({hit[0] for hit in item.hits})
        result.append(
            {
                "term": name,
                "count": len(item.hits),
                "chapters": chapters,
                "kinds": sorted(item.kinds),
                "heads": sorted(item.heads),
                "keys": sorted(item.keys),
                "glossary": sorted(known.get(name, ())),
                "hits": item.hits,
            }
        )
    return sorted(result, key=lambda r: (-r["count"], -r["chapters"], r["term"]))


def comparison_key(term):
    """Group plausible spelling/particle variants for inspection. Never use this for substitution."""
    term = unicodedata.normalize("NFKC", term).casefold().replace("--", "–")
    term = term.replace("持つ", "もつ").replace("閉じた", "閉").replace("開かつ閉", "開閉")
    return re.sub(r"による|に関する|における|に対する|としての|である|的な|[な的の]", "", term)


def audit(data):
    by_key = defaultdict(set)
    by_form = defaultdict(set)
    for row in data:
        for key in row["keys"]:
            by_key[key].add(row["term"])
        form = comparison_key(row["term"])
        if len(form) >= 2:
            by_form[form].add(row["term"])
    for row in data:
        name = row["term"]
        indexed = set().union(*(by_key[k] for k in row["keys"])) - {name}
        similar = by_form.get(comparison_key(name), set()) - {name} - indexed
        row["indexed"] = sorted(indexed)
        row["similar"] = sorted(similar)
        row["aligned"] = sum(len(h) > 3 and h[3] is not None for h in row["hits"])
        if indexed:
            group = "同じ索引キー"
        elif similar:
            group = "類似表記"
        elif row["glossary"]:
            group = "対訳表と一致"
        elif row["keys"]:
            group = "索引語"
        elif row["count"] > 1:
            group = "複数回の用例"
        else:
            group = "単発の用例"
        row["group"] = group


def safe_cell(value):
    # Do not let excerpts starting in the middle of a formula become spreadsheet formulas.
    if isinstance(value, str) and value.lstrip().startswith(("=", "+", "-", "@")):
        return "'" + value
    return value


def write_report(data, out, passages=()):
    audit(data)
    out.mkdir(parents=True, exist_ok=True)
    with (out / "phrases.tsv").open("w", encoding="utf-8-sig", newline="") as f:
        writer = csv.writer(f, delimiter="\t")
        writer.writerow(
            [
                "用語候補",
                "出現数",
                "章数",
                "抽出根拠",
                "対訳表の英語",
                "索引キー",
                "初出章",
                "行",
                "用例",
                "照合区分",
                "同じ索引キーの表記",
                "類似表記",
                "英語と対応した用例数",
                "初出の英語行",
                "対応範囲",
                "初出の英語原文",
            ]
        )
        for row in data:
            first = row["hits"][0]
            source = passages[first[3]] if len(first) > 3 and first[3] is not None else ("", "", "")
            fields = [
                row["term"],
                row["count"],
                row["chapters"],
                *[" / ".join(row[k]) for k in ("kinds", "glossary", "keys")],
                *first[:3],
                row["group"],
                " / ".join(row["indexed"]),
                " / ".join(row["similar"]),
                row["aligned"],
                *source,
            ]
            writer.writerow(map(safe_cell, fields))
    template = Path(__file__).with_name("translation_phrases.html").read_text(encoding="utf-8")
    payload = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
    (out / "phrases.html").write_text(
        template.replace(
            "__PASSAGES__", json.dumps(list(passages), ensure_ascii=False).replace("<", r"\u003c")
        ).replace("__PHRASE_DATA__", payload),
        encoding="utf-8",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / "build/translation-phrases")
    parser.add_argument("--mecab", default="mecab", help="MeCab executable with a UTF-8 IPADIC dictionary")
    args = parser.parse_args()
    projections = load_projections(
        ROOT / "polish-space/src/polish-space-book.json",
        JA / "src/polish-space-book-ja.json",
        JA / "l10n/ja",
        cache_dir=ROOT / "build/tool-cache/translation-projection",
    )
    passages = {}
    entries = defaultdict(Evidence)
    glossary = load_glossary(JA / "l10n/glossary-ja.yaml")
    try:
        # MeCab 0.996 also returns 1 after printing valid dictionary metadata.
        dictionary = subprocess.run([args.mecab, "-D"], capture_output=True, encoding="utf-8", check=False).stdout
    except OSError as error:
        parser.error(f"MeCab with UTF-8 IPADIC is required: {error}")
    if "unidic" in dictionary.lower() or not re.search(r"charset:\s*utf-?8", dictionary, re.IGNORECASE):
        parser.error("Expected a UTF-8 IPADIC dictionary. Check mecab -D.")
    for projection in projections.values():
        collect(
            projection.target_text,
            projection.target.stem,
            entries,
            args.mecab,
            contexts=Contexts(projection),
            passages=passages,
        )
    data = rows(entries, glossary.translations)
    aligned = list(passages)
    write_report(data, args.out, aligned)

    def pairs():
        yield from japanese_pairs(data, aligned)
        for chapter in projections.values():
            yield from english_pairs(chapter.source.stem, mask(chapter.source_text)[0])

    write_collocations(args.out, pairs(), safe_cell)
    print(
        f"{len(projections)} chapters, {len(data)} candidates, {sum(bool(r['glossary']) for r in data)} glossary matches, {args.out}"
    )


if __name__ == "__main__":
    main()
