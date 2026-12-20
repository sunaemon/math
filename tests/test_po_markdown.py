"""Unit tests for the pure-Python po4a-compatible Markdown/PO processor (tools/po_markdown.py)."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import po_markdown as pm


class PoMarkdownSegmentationTests(unittest.TestCase):
    def test_atx_and_setext_headings_roundtrip_and_types(self) -> None:
        source = (
            "# Chapter Title {#sec:ch}\n"
            "\n"
            "## Section Two ##\n"
            "\n"
            "### Sub Heading\n"
            "\n"
            "#### Deep Heading\n"
            "\n"
            "Setext Title\n"
            "============\n"
            "\n"
            "Sub Setext\n"
            "----------\n"
        )
        units = pm.extract_units(source, "book/ch.md")
        self.assertEqual(
            [(u.kind, u.msgid, u.ref) for u in units],
            [
                ("Title #", "Chapter Title {#sec:ch}", "book/ch.md:1"),
                ("Title ##", "Section Two", "book/ch.md:3"),
                ("Title ###", "Sub Heading", "book/ch.md:5"),
                ("Title ####", "Deep Heading", "book/ch.md:7"),
                ("Title =", "Setext Title", "book/ch.md:10"),
                ("Title -", "Sub Setext", "book/ch.md:13"),
            ],
        )
        translated = pm.translate_text(
            source,
            "book/ch.md",
            {
                "Chapter Title {#sec:ch}": "章題 {#sec:ch}",
                "Section Two": "第2節",
                "Sub Heading": "小見出し",
                "Deep Heading": "詳細見出し",
                "Setext Title": "見出しA",
                "Sub Setext": "見出しB",
            },
        )
        self.assertIn("# 章題 {#sec:ch}\n", translated)
        self.assertIn("## 第2節 ##\n", translated)
        self.assertIn("### 小見出し\n", translated)
        self.assertIn("#### 詳細見出し\n", translated)
        self.assertIn("見出しA\n====\n", translated)
        self.assertIn("見出しB\n----\n", translated)

    def test_bullets_strip_and_reapply_continuation_indent_and_handle_nested_lists(self) -> None:
        source = (
            "*   First bullet line one\n"
            "    continuation line two.\n"
            "*   Second bullet.\n"
            "    - Nested item line one\n"
            "      nested continuation.\n"
            "1.  Numbered item line one\n"
            "    numbered continuation.\n"
        )
        units = pm.extract_units(source, "book/list.md")
        self.assertEqual(
            [(u.kind, u.msgid) for u in units],
            [
                ("Bullet: '*   '", "First bullet line one\ncontinuation line two.\n"),
                ("Bullet: '*   '", "Second bullet.\n"),
                ("Bullet: '    - '", "Nested item line one\nnested continuation.\n"),
                ("Bullet: '1.  '", "Numbered item line one\nnumbered continuation.\n"),
            ],
        )
        translations = {
            "First bullet line one\ncontinuation line two.\n": "項目1の1行目\n2行目．\n",
            "Second bullet.\n": "項目2．\n",
            "Nested item line one\nnested continuation.\n": "入れ子1行目\n入れ子2行目．\n",
            "Numbered item line one\nnumbered continuation.\n": "番号付き1行目\n番号付き2行目．\n",
        }
        rendered = pm.translate_text(source, "book/list.md", translations)
        self.assertEqual(
            rendered,
            "*   項目1の1行目\n"
            "    2行目．\n"
            "\n"
            "*   項目2．\n"
            "\n"
            "    - 入れ子1行目\n"
            "      入れ子2行目．\n"
            "\n"
            "1.  番号付き1行目\n"
            "    番号付き2行目．\n"
            "\n",
        )

    def test_link_reference_raw_latex_html_comments_and_code_fences(self) -> None:
        source = (
            "\\begin{mathmeta}\n"
            "  \\forward{R}\n"
            "\\end{mathmeta}\n"
            "\n"
            "<!-- formalization: skip-begin (comment) -->\n"
            "Paragraph with $x \\in \\R$.\n"
            "<!-- formalization: skip-end -->\n"
            "\n"
            "[ref]: https://example.org/spec\n"
            "\n"
            "```python\n"
            'print("hello\\nworld")\n'
            "```\n"
        )
        units = pm.extract_units(source, "book/misc.md")
        self.assertEqual(
            [u.kind for u in units],
            ["Plain text", "Plain text", "Link reference", "Fenced code block (python)"],
        )
        self.assertEqual(units[2].msgid, "[ref]: https://example.org/spec")
        self.assertEqual(units[3].msgid, 'print("hello\\nworld")\n')
        # Identity translation reproduces the source byte-for-byte.
        self.assertEqual(pm.translate_text(source, "book/misc.md", {u.msgid: u.msgid for u in units}), source)

    def test_yaml_front_matter_and_pandoc_title_block_rejected_in_chapters(self) -> None:
        with self.assertRaises(pm.PoMarkdownError):
            pm.extract_units("---\ntitle: X\n---\n", "book/ch.md")
        with self.assertRaises(pm.PoMarkdownError):
            pm.extract_units("% Title\n% Author\n", "book/ch.md")


class PoCatalogParsingAndCompletenessTests(unittest.TestCase):
    def test_po_escaping_unescaping_and_invalid_escapes(self) -> None:
        raw = 'Line 1 "quoted" \\ backslash\tTab\nLine 2\n'
        pot = pm.render_pot(
            [pm.PotEntry(raw, "Plain text", ["book/ch.md:10"])],
            pm.pot_header("book", "1.0", "2026-01-01 00:00+0000", "Author"),
        )
        self.assertIn("#. type: Plain text\n", pot)
        self.assertIn("#: book/ch.md:10\n", pot)
        self.assertIn("#, no-wrap\n", pot)
        parsed = pm.parse_po(pot)
        self.assertIsNotNone(parsed.header)
        self.assertEqual(len(parsed.active()), 1)
        self.assertEqual(parsed.active()[0].msgid, raw)

        with self.assertRaises(pm.PoMarkdownError):
            pm.parse_po('msgid "bad \\q escape"\nmsgstr ""\n')
        with self.assertRaises(pm.PoMarkdownError):
            pm.parse_po('msgid "dangling \\"\nmsgstr ""\n')

    def test_rejects_untranslated_and_fuzzy_messages(self) -> None:
        source = "# Title\n\nBody paragraph.\n"
        with self.assertRaisesRegex(pm.PoMarkdownError, "untranslated or fuzzy"):
            pm.translate_text(source, "book/ch.md", {"Title": "題"})

        fuzzy_po = pm.parse_po(
            'msgid ""\n'
            'msgstr "Content-Type: text/plain; charset=UTF-8\\n"\n\n'
            "#, fuzzy, no-wrap\n"
            'msgid "Title"\n'
            'msgstr "題"\n\n'
            "#, no-wrap\n"
            'msgid "Body paragraph.\\n"\n'
            'msgstr ""\n'
        )
        problems = pm.catalog_problems(fuzzy_po, Path("ch.po"))
        self.assertTrue(any("fuzzy" in p for p in problems))
        self.assertTrue(any("untranslated" in p for p in problems))

    def test_update_catalogs_roundtrip_fuzzy_compendium_and_noop_when_unchanged(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            en_dir = root / "en"
            ja_dir = root / "ja"
            l10n = root / "l10n"
            en_dir.mkdir()
            ja_dir.mkdir()
            (l10n / "ja").mkdir(parents=True)
            (l10n / "pot").mkdir(parents=True)
            (en_dir / "ch.md").write_text("# Hello\n\nEvery Polish space is completely metrizable.\n", encoding="utf-8")
            (en_dir / "ch2.md").write_text("# Second\n\nMoved paragraph text.\n", encoding="utf-8")
            cfg = l10n / "po4a.cfg"
            cfg.write_text(
                "[options] --package-name demo --package-version 1\n"
                "[type: book-markdown] $(source)/ch.md $lang:$(output)/ch.md pot=ch\n"
                "[type: book-markdown] $(source)/ch2.md $lang:$(output)/ch2.md pot=ch2\n",
                encoding="utf-8",
            )
            book = pm.load_config(cfg, l10n_dir=l10n, source_dir=en_dir, output_dir=ja_dir, repo_root=root)

            # Initial update creates POTs and POs
            merged = pm.update_catalogs(book, verbose=False)
            self.assertEqual(merged, ["ch.md", "ch2.md"])
            self.assertTrue((l10n / "pot/ch.pot").is_file())
            self.assertTrue((l10n / "ja/ch.po").is_file())

            # Fill translations in ch.po and ch2.po
            po_text = (l10n / "ja/ch.po").read_text(encoding="utf-8")
            po_text = po_text.replace('msgid "Hello"\nmsgstr ""', 'msgid "Hello"\nmsgstr "こんにちは"')
            po_text = po_text.replace(
                'msgid "Every Polish space is completely metrizable.\\n"\nmsgstr ""',
                'msgid "Every Polish space is completely metrizable.\\n"\nmsgstr "すべてのポーランド空間は完備距離化可能である．\\n"',
            )
            (l10n / "ja/ch.po").write_text(po_text, encoding="utf-8")

            po2_text = (l10n / "ja/ch2.po").read_text(encoding="utf-8")
            po2_text = po2_text.replace('msgid "Second"\nmsgstr ""', 'msgid "Second"\nmsgstr "第2章"')
            po2_text = po2_text.replace(
                'msgid "Moved paragraph text.\\n"\nmsgstr ""',
                'msgid "Moved paragraph text.\\n"\nmsgstr "移動した段落．\\n"',
            )
            (l10n / "ja/ch2.po").write_text(po2_text, encoding="utf-8")

            # Re-running update with unchanged English is a complete no-op
            self.assertEqual(pm.update_catalogs(book, verbose=False), [])

            # Translate generates the Japanese Markdown
            pm.generate(book, write=True)
            self.assertEqual(
                (ja_dir / "ch.md").read_text(encoding="utf-8"),
                "# こんにちは\n\nすべてのポーランド空間は完備距離化可能である．\n",
            )

            # Edit English ch.md: slightly modify existing paragraph (fuzzy + #| msgid),
            # copy a paragraph from ch2.md (compendium exact match), and add a brand-new one.
            (en_dir / "ch.md").write_text(
                "# Hello\n\nEvery Polish space is separable and completely metrizable.\n\n"
                "Moved paragraph text.\n\nBrand new sentence.\n",
                encoding="utf-8",
            )
            merged_after = pm.update_catalogs(book, verbose=False)
            self.assertIn("ch.md", merged_after)
            updated = pm.read_po(l10n / "ja/ch.po")
            by_id = {e.msgid: e for e in updated.active()}
            self.assertEqual(by_id["Hello"].msgstr, "こんにちは")
            self.assertFalse(by_id["Hello"].fuzzy)
            # Fuzzy match with previous msgid recorded
            fuzzy_entry = by_id["Every Polish space is separable and completely metrizable.\n"]
            self.assertTrue(fuzzy_entry.fuzzy)
            self.assertEqual(fuzzy_entry.msgstr, "すべてのポーランド空間は完備距離化可能である．\n")
            self.assertTrue(any("Every Polish space is completely metrizable." in p for p in fuzzy_entry.previous))
            # Compendium exact match from ch2.po without fuzzy flag
            moved_entry = by_id["Moved paragraph text.\n"]
            self.assertFalse(moved_entry.fuzzy)
            self.assertEqual(moved_entry.msgstr, "移動した段落．\n")
            # Unrelated new paragraph stays untranslated
            self.assertEqual(by_id["Brand new sentence.\n"].msgstr, "")
            self.assertFalse(by_id["Brand new sentence.\n"].fuzzy)


if __name__ == "__main__":
    unittest.main()
