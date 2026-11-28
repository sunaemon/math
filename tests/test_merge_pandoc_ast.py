from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from tools import merge_pandoc_ast


class MergePandocAstTests(unittest.TestCase):
    def test_deduplicates_auto_header_ids_across_chapters_while_preserving_explicit_collisions(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            md1 = root / "ch1.md"
            md2 = root / "ch2.md"
            md1.write_text("# Ch 1 {#sec:dup}\n\n#### Notes\n", encoding="utf-8")
            md2.write_text("# Ch 2 {#sec:dup}\n\n#### Notes\n", encoding="utf-8")

            ast1 = root / "ch1.md.json"
            ast2 = root / "ch2.md.json"
            doc1 = {
                "pandoc-api-version": [1, 23, 1],
                "meta": {"title": {"t": "MetaString", "c": "First"}},
                "blocks": [
                    {"t": "Header", "c": [1, ["sec:dup", [], []], []]},
                    {"t": "Header", "c": [4, ["notes", [], []], []]},
                ],
            }
            doc2 = {
                "pandoc-api-version": [1, 23, 1],
                "meta": {"title": {"t": "MetaString", "c": "Second"}, "extra": {"t": "MetaBool", "c": True}},
                "blocks": [
                    {"t": "Header", "c": [1, ["sec:dup", [], []], []]},
                    {"t": "Header", "c": [4, ["notes", [], []], []]},
                ],
            }
            ast1.write_text(json.dumps(doc1), encoding="utf-8")
            ast2.write_text(json.dumps(doc2), encoding="utf-8")

            merged = json.loads(merge_pandoc_ast.merge_ast_files([ast1, ast2], [md1, md2]))
            self.assertEqual(merged["meta"]["title"]["c"], "First")
            self.assertEqual(merged["meta"]["extra"]["c"], True)
            ids = [b["c"][1][0] for b in merged["blocks"]]
            # Explicit duplicate `sec:dup` stays duplicate so book-filter rejects it;
            # auto-generated `notes` deduplicates to `notes-1` like monolithic Pandoc.
            self.assertEqual(ids, ["sec:dup", "notes", "sec:dup", "notes-1"])

            with_fallback = json.loads(
                merge_pandoc_ast.merge_ast_files(
                    [ast1],
                    [md1],
                    fallback_meta={
                        "title": {"t": "MetaString", "c": "OverriddenByDoc"},
                        "term-forward-external": {"t": "MetaList", "c": []},
                    },
                )
            )
            self.assertEqual(with_fallback["meta"]["title"]["c"], "First")
            self.assertIn("term-forward-external", with_fallback["meta"])
            meta_args, rest = merge_pandoc_ast.extract_metadata_args(
                ["--citeproc", "--metadata-file=part1/metadata.json", "--standalone"]
            )
            self.assertEqual(meta_args, ["--metadata-file=part1/metadata.json"])
            self.assertEqual(rest, ["--citeproc", "--standalone"])


if __name__ == "__main__":
    unittest.main()
