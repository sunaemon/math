"""Keep finite and infinite operands distinct in registered word notation."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools/chapter-correspondence"))
import check
from native import analyze_chapter
from notation_rules import select_profiles


class WordNotationTests(unittest.TestCase):
    def analyze(self, source, *, profile=True, stream="ℕ → A"):
        text = (
            '<!-- chapter-correspondence {"scope":"test","bindings":{'
            '"s":{"symbol":"s","target":"D/s"}, "x":{"symbol":"x","target":"D/x"},'
            '"n":{"symbol":"n","target":"D/n"}, "T":{"symbol":"T","target":"D/T"}}} -->'
            f"${source}$<!-- chapter-correspondence-end: test -->"
        )
        types = {"s": "List A", "x": stream, "n": "ℕ", "T": "Set (List A)"}
        records = {"D": {"binders": [{"name": n, "type": t, "instance": False} for n, t in types.items()]}}
        constants, _, conventions = select_profiles(["core", "finite-words"] if profile else ["core"])
        return analyze_chapter(text, check.scopes(text), records, constants=constants, conventions=conventions)

    def test_alphabet_and_prefix_operands(self):
        source = r"\cyl{\restrict{x}{n}}"
        result = self.analyze(source)["translations"][0]
        self.assertTrue(result["supported"], result)
        prefix, cylinder = result["rendering"]["mappings"]
        self.assertEqual(prefix["expectedConstant"], "PolishSpaceBook.seqPrefix")
        self.assertEqual(cylinder["expectedConstant"], "PolishSpaceBook.cyl")
        self.assertEqual([source[s["start"] : s["end"]] for s in prefix["operandSpans"]], ["x", "n"])
        self.assertIn("List α", cylinder["expectedImplicitArguments"][0]["candidate"])
        self.assertFalse(self.analyze(source, profile=False)["translations"][0]["supported"])

    def test_prefix_kind_and_negation(self):
        for ty, expected in (("List A", "prefixOf"), ("ℕ → A", "prefixOfSeq")):
            result = self.analyze(r"s\prefixOf x", stream=ty)["translations"][0]
            self.assertTrue(result["supported"], result)
            self.assertEqual(result["rendering"]["mappings"][-1]["expectedConstant"], "PolishSpaceBook." + expected)
        result = self.analyze(r"s\notin T")["translations"][0]
        self.assertEqual([m["rule"] for m in result["rendering"]["mappings"]], ["set:in", "notation:notin"])

    def test_metric_requires_decidable_equality_on_the_source_alphabet(self):
        result = self.analyze(r"\SeqMetric{x}{x}")["translations"][0]
        self.assertTrue(result["supported"], result)
        metric = result["rendering"]["mappings"][0]
        self.assertEqual(metric["expectedConstant"], "PolishSpaceBook.seqMetric")
        params = metric["expectedImplicitArguments"]
        self.assertEqual([p["argumentPosition"] for p in params], [0, 1])
        self.assertIn("DecidableEq", params[1]["candidate"])
        self.assertIn(params[0]["candidate"], params[1]["candidate"])
        self.assertFalse(self.analyze(r"\SeqMetric{x}")["translations"][0]["supported"])

    def test_missing_operand_and_infinite_repeat_are_not_finite(self):
        for source in (r"\cyl", r"\wordRepeat{s}", r"\wordRepeat{s}{\omega}"):
            self.assertFalse(self.analyze(source)["translations"][0]["supported"], source)

    def test_aligned_closing_punctuation_has_an_end(self):
        source = r"\begin{aligned}x&=(s)\\x&=x.\end{aligned}"
        first = self.analyze(source)["rows"][0]["expressionFragments"][0]
        self.assertEqual(first["end"] - first["start"], len("x&=(s)"))
