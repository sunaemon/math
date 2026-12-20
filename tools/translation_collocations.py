"""Compare attributive constructions in the two editions. No automatic substitutions."""

from __future__ import annotations

import csv
import re
from bisect import bisect_right
from collections import Counter, defaultdict
from math import log2

# Keep lexical contrasts (e.g. effective vs computable) apart. These families
# suggest comparisons, never equivalence or a preferred spelling.
JA_STEMS = [
    "有限",
    "無限",
    "可算",
    "非可算",
    "可算無限",
    "非空",
    "空でない",
    "一意",
    "唯一",
    "可測",
    "無限小",
    "数値",
    "全域",
    "全域計算可能",
    "部分計算可能",
    "計算可能",
    "一様計算可能",
    "一様",
    "実効的",
    "再帰的",
    "原始再帰的",
    "超算術的",
    "連続",
    "一様連続",
    "推移的",
    "ジェネリック",
    "有界",
    "完備",
    "稠密",
    "閉",
    "開",
    "空",
    "コンパクト",
    "局所コンパクト",
    "可分",
    "離散",
    "標準",
    "カノニカル",
    "解析的",
    "射影的",
    "普遍的",
    "内部",
    "外部",
    "構文",
    "基本",
    "正規",
    "自由",
    "束縛",
    "単調",
    "整礎",
    "非整礎",
]
SINGLE_HEADS = frozenset("木枝列族項組語点群対表")
JA_PREFIX = re.compile(
    "(" + "|".join(sorted(JA_STEMS, key=len, reverse=True)) + r")(回の|的な|である|的|な|の|じた|)(.+)"
)
EN_MODIFIERS = [
    "finite",
    "infinite",
    "countable",
    "uncountable",
    "countably",
    "nonempty",
    "non-empty",
    "unique",
    "immediate",
    "measurable",
    "perfect",
    "finitely",
    "numerical",
    "numeric",
    "total",
    "partial",
    "computable",
    "computably",
    "uniform",
    "uniformly",
    "effective",
    "effectively",
    "recursive",
    "recursively",
    "primitive",
    "continuous",
    "continuously",
    "transitive",
    "generic",
    "bounded",
    "complete",
    "completely",
    "compatible",
    "dense",
    "closed",
    "open",
    "clopen",
    "compact",
    "locally",
    "separable",
    "discrete",
    "standard",
    "canonical",
    "analytic",
    "coanalytic",
    "projective",
    "universal",
    "internal",
    "external",
    "syntactic",
    "basic",
    "normal",
    "free",
    "bound",
    "monotone",
    "well-founded",
    "ill-founded",
    "strict",
    "strictly",
    "proper",
    "properly",
    "polish",
    "borel",
    "enumerable",
    "decidable",
    "rational",
    "binary",
    "infinite-dimensional",
]
EN_HEADS = [
    "set",
    "subset",
    "space",
    "group",
    "action",
    "metric",
    "topology",
    "presentation",
    "function",
    "map",
    "homeomorphism",
    "predecessor",
    "parent",
    "node",
    "structure",
    "code",
    "name",
    "representation",
    "program",
    "realizer",
    "tree",
    "branch",
    "ordinal",
    "well-order",
    "order",
    "relation",
    "sequence",
    "family",
    "tuple",
    "list",
    "word",
    "prefix",
    "extension",
    "segment",
    "quantifier",
    "formula",
    "predicate",
    "proof",
    "certificate",
    "reduction",
    "test",
    "operation",
    "enumeration",
    "index",
    "projection",
    "pairing",
    "term",
    "model",
    "filter",
    "algebra",
    "theory",
    "interpretation",
    "value",
    "number",
    "input",
    "output",
    "point",
    "measure",
    "ball",
    "cylinder",
    "basis",
    "invariant",
    "class",
    "condition",
    "partition",
    "cover",
    "problem",
    "strategy",
    "graph",
    "degree",
    "operator",
    "approximation",
    "parameter",
    "witness",
    "translator",
    "pair",
]
PLURALS = {
    "index": "indices",
    "family": "families",
    "class": "classes",
    "prefix": "prefixes",
    "basis": "bases",
    "theory": "theories",
    "topology": "topologies",
    "strategy": "strategies",
    "branch": "branches",
    "witness": "witnesses",
}
HEAD = {form: noun for noun in EN_HEADS for form in (noun, PLURALS.get(noun, noun + "s"))}
HEAD["indexes"] = "index"
# A line wrap is part of a phrase, a paragraph boundary is not.
SPACE = r"[^\S\n]*(?:\n[^\S\n]*)?"
EN_PHRASE = re.compile(
    r"(?<![\w-])((?:(?:" + "|".join(EN_MODIFIERS) + r")(?=\s)" + SPACE + r")+)" + "(" + "|".join(HEAD) + r")(?![\w-])",
    re.IGNORECASE,
)
FAMILIES = {
    "non-empty": "nonempty",
    "numeric": "numerical",
    "computably enumerable": "recursively enumerable",
    **{
        word + "ly": word
        for word in ["effective", "uniform", "recursive", "continuous", "strict", "proper", "complete"]
    },
}


def japanese_pairs(data, passages):
    """Retain the phrase boundaries, counts and aligned passages of the Japanese parser."""
    terms = {row["term"] for row in data}
    for row in data:
        match = JA_PREFIX.fullmatch(row["term"])
        if match and (match[3] in terms or match[3] in SINGLE_HEADS):
            stem, link, head = match.groups()
            surface = stem + link
            if stem == "空でない":
                stem = "非空"
        elif len(row.get("heads", ())) == 1:
            # Also record unrestricted clauses such as 捕獲を避ける + 代入.
            # Preserve predicates and particles when no lexical family is known.
            head = row["heads"][0]
            stem = surface = row["term"].removesuffix(head)
        else:
            continue
        for hit in row["hits"]:
            source = passages[hit[3]] if len(hit) > 3 and hit[3] is not None else ("", "", "")
            yield "ja", head, stem, surface, (*hit[:3], *source)


def english_pairs(chapter, visible):
    starts = [0] + [m.end() for m in re.finditer("\n", visible)]
    for m in EN_PHRASE.finditer(visible):
        modifier = " ".join(m[1].lower().split())
        head = HEAD[m[2].lower()]
        if head in {"prefix", "extension"} and modifier == "strict":
            words = ["proper"]
        else:
            words = FAMILIES.get(modifier, modifier).split()
        family = " ".join(sorted(FAMILIES.get(w, w) for w in words))
        snippet = " ".join(visible[max(0, m.start() - 55) : m.end() + 55].replace("◆", "…").split())
        yield "en", head, family, modifier, (chapter, bisect_right(starts, m.start()), snippet, "", "", "")


def summarize(pairs):
    by_modifier = Counter()
    by_head = Counter()
    groups = defaultdict(lambda: defaultdict(list))
    for lang, head, family, modifier, hit in pairs:
        groups[lang, head, family][modifier].append(hit)
        by_modifier[lang, modifier] += 1
        by_head[lang, head] += 1
    for (lang, head, family), variants in sorted(groups.items()):
        for modifier, hits in sorted(variants.items(), key=lambda item: (-len(item[1]), item[0])):
            score = 14 + log2(2 * len(hits) / (by_modifier[lang, modifier] + by_head[lang, head]))
            yield (
                (lang, head, family, len(variants), modifier, len(hits), len({h[0] for h in hits}), round(score, 3)),
                hits,
            )


def write_collocations(out, pairs, safe_cell):
    with (
        (out / "collocations.tsv").open("w", encoding="utf-8-sig", newline="") as summary,
        (out / "collocation-examples.tsv").open("w", encoding="utf-8-sig", newline="") as examples,
    ):
        table, contexts = (csv.writer(f, delimiter="\t") for f in (summary, examples))
        header = ["言語", "被修飾語", "比較群", "異形数", "修飾部", "頻度", "章数", "logDice"]
        location = ["章", "行", "用例", "対応する英語の行", "対応範囲", "対応する英語原文"]
        table.writerow(header + location[:3])
        contexts.writerow(header + location)
        for row, hits in summarize(pairs):
            table.writerow(map(safe_cell, (*row, *hits[0][:3])))
            for hit in hits:
                contexts.writerow(map(safe_cell, (*row, *hit)))
