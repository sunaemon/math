"""Review reuse is narrower than Lean typing, and independent of byte positions."""

import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools/chapter-correspondence"))
import check as chapter


def scope(name, body):
    metadata = {"scope": name, "bindings": {"v": {"symbol": "x", "target": name + "/a"}}}
    return f"<!-- chapter-correspondence {json.dumps(metadata)} -->{body}<!-- chapter-correspondence-end: {name} -->"


class ReviewUnitTests(unittest.TestCase):
    def setUp(self):
        self.text = scope("D", "$x$ then $x=x$") + scope("E", "$x$")
        self.records = {
            name: {
                "signature": "a b : Nat",
                "body": "Nat",
                "binders": [{"name": "a", "type": "Nat"}, {"name": "b", "type": "Nat"}],
            }
            for name in ("D", "E")
        }
        self.review = self.check({}).candidate

    def check(self, review, text=None):
        text = self.text if text is None else text
        return chapter.review_plan(review, text, chapter.scopes(text), self.records)

    def test_prose_changes_preserve_approvals_but_not_retargeting(self):
        self.assertTrue(self.check(self.review, "日本語\n" + self.text.replace("then", "and")).complete)
        self.assertEqual(self.check(self.review, self.text.replace("D/a", "D/b")).matched, [False, False, True])

    def test_lean_changes_only_invalidate_dependent_scopes(self):
        self.records["E"]["body"] = "new proof"
        self.assertEqual(self.check(self.review).matched, [True, True, False])

    def test_insertion_deletion_duplicate_and_rules(self):
        self.assertEqual(self.check(self.review, self.text.replace("then", "$x$")).matched, [True, False, True, True])
        deleted = self.check(self.review, self.text.replace("$x=x$", ""))
        self.assertFalse(deleted.complete)
        self.assertEqual(deleted.removed, 1)
        self.assertFalse(any(self.check(dict(self.review, rulesHash="changed")).matched))

    def test_only_reviewed_units_are_checked(self):
        text = self.text.replace("x=x", "x=1")
        approval = self.check(self.review, text)
        seen = []

        def track(row, _records):
            seen.append(row["context"])

        report = chapter.report(text, chapter.scopes(text), self.records, check=track, trusted=approval)
        self.assertEqual(seen, ["D", "E"])
        self.assertEqual(report["reviewCoverage"]["pending"], [1])
        self.assertEqual(report["reviewStatus"], "stale")
        self.assertNotIn("lean", report["formulas"][1])
