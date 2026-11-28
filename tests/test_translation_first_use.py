"""Glossary matches must follow book order and visible text."""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from translation_first_use import scan


class FirstUseTest(unittest.TestCase):
    def test_forward_is_not_definition(self):
        with tempfile.TemporaryDirectory() as temp:
            intro, body = (Path(temp) / n for n in ("z.md", "a.md"))
            intro.write_text("<!-- hidden set -->\n" + r"\termforwardas{hidden set}{visible sets}" + "\n")
            body.write_text(r"\termdefine{hidden set}" + "\n")
            first, index, definitions = scan([intro, body], ["hidden set", "visible set", "set", "sets"], False)
            self.assertEqual(index["hidden set"][0], "z:2")
            self.assertEqual(definitions["hidden set"][0], "a:1")
            self.assertEqual(first["visible set"][0], "z:2")
            self.assertEqual(first["hidden set"][0], "a:1")

    def test_wrapping_and_boundaries(self):
        with tempfile.TemporaryDirectory() as temp:
            p = Path(temp) / "p.md"
            p.write_text("offsets settling\nBorel\nsets\n\nare sets\n")
            first, _, _ = scan([p], ["set", "Borel set", "sets are"], False)
            self.assertEqual(first["set"][0], "p:3")
            self.assertEqual(first["Borel set"][0], "p:2")
            self.assertNotIn("sets are", first)
            p.write_text("<!-- 追跡子 -->\n実現\n子\n\n集合\n")
            first, _, _ = scan([p], ["実現子", "追跡子", "実現子集合"], True)
            self.assertEqual(set(first), {"実現子"})
            self.assertEqual(first["実現子"][0], "p:2")
