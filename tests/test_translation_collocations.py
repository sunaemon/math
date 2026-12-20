"""Modifier scope, comparisons, and extraction boundaries."""

import csv
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from extract_translation_phrases import mask, safe_cell
from translation_collocations import english_pairs, japanese_pairs, summarize, write_collocations


def english(text):
    return list(english_pairs("chapter", mask(text)[0]))


class CollocationTest(unittest.TestCase):
    def test_modifiers_for_definition_review(self):
        pairs = english(
            "Nonempty spaces, non-empty spaces, unique immediate predecessors, "
            "continuous homeomorphisms, measurable Borel maps, closed perfect sets, well-founded ordinals."
        )
        self.assertEqual(
            [p[1] for p in pairs], ["space", "space", "predecessor", "homeomorphism", "map", "set", "ordinal"]
        )
        self.assertEqual(pairs[0][2], pairs[1][2])
        self.assertEqual([p[3] for p in pairs[2:5]], ["unique immediate", "continuous", "measurable borel"])
        terms = ["非空の空間", "空でない空間", "空間", "一意な直前の節点", "直前の節点", "可測なBorel写像", "Borel写像"]
        rows = [{"term": t, "hits": [("chapter", 1, t)]} for t in terms]
        ja = list(japanese_pairs(rows, []))
        self.assertEqual([p[2] for p in ja], ["非空", "非空", "一意", "可測"])
        self.assertEqual([p[3] for p in ja[:2]], ["非空の", "空でない"])

    def test_modifier_chains_preserve_scope_and_order(self):
        pairs = english(
            "A complete compatible metric. Compatible\ncomplete metrics. "
            "Computable open names and effectively open sets. A proper prefix and strict prefixes."
        )
        self.assertEqual([p[1] for p in pairs], ["metric", "metric", "name", "set", "prefix", "prefix"])
        self.assertEqual(pairs[0][2], pairs[1][2])
        self.assertNotEqual(pairs[0][3], pairs[1][3])
        self.assertEqual(pairs[2][3], "computable open")
        self.assertEqual(pairs[2][4][1], 2)
        self.assertEqual(pairs[4][2], pairs[5][2])

    def test_boundaries_and_visible_labels(self):
        text = (
            "strict extensional predicate, non-computable function, closed $x$ term, "
            "complete\n\nmetric, \x60dense open set\x60, <!-- proper extension --> "
            r"\termdefineas{open dense set}{dense open set}"
        )
        self.assertEqual([p[3] for p in english(text)], ["dense open"])

    def test_japanese_head_alignment_and_longest_modifier(self):
        terms = ["数値の射影", "数値的な射影", "数値射影", "射影", "全域計算可能な写像", "写像", "有限性"]
        rows = [{"term": t, "hits": [("chapter", 1, t, 0)]} for t in terms]
        result = list(japanese_pairs(rows, [(9, "sentence", "projection")]))
        self.assertEqual([p[2] for p in result], ["数値"] * 3 + ["全域計算可能"])
        self.assertEqual(result[0][4][3:], (9, "sentence", "projection"))
        self.assertEqual([r[3] for r, _ in summarize(result) if r[1] == "射影"], [3, 3, 3])

    def test_counts_include_singletons(self):
        pairs = english("closed term, closed terms, closed set, open term.")
        result = {row[1:3]: row[5:] for row, _ in summarize(pairs)}
        self.assertEqual(result["term", "closed"], (2, 1, 13.415))
        with tempfile.TemporaryDirectory() as tmp:
            write_collocations(Path(tmp), pairs, safe_cell)
            with (Path(tmp) / "collocation-examples.tsv").open(encoding="utf-8-sig") as f:
                self.assertEqual(len(list(csv.reader(f, delimiter="\t"))), 5)
