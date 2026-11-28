"""Tests for the incremental catalog updater (tools/update_po4a_catalogs.py)."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from tools import update_po4a_catalogs


def _make_po(msgid: str, msgstr: str, fuzzy: bool = False) -> str:
    flag = "#, fuzzy, no-wrap\n" if fuzzy else "#, no-wrap\n"
    return (
        f'msgid ""\nmsgstr "Content-Type: text/plain; charset=UTF-8\\n"\n\n{flag}msgid "{msgid}"\nmsgstr "{msgstr}"\n'
    )


class UpdatePo4aCatalogsTests(unittest.TestCase):
    def test_skips_msgstr_only_edits_and_detects_english_edits_or_po_msgid_reversion(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src_dir = root / "en"
            out_dir = root / "ja_out"
            l10n_dir = root / "l10n"
            (l10n_dir / "pot").mkdir(parents=True)
            (l10n_dir / "ja").mkdir(parents=True)
            src_dir.mkdir(parents=True)
            out_dir.mkdir(parents=True)

            for slug in ("ch1", "ch2"):
                (src_dir / f"{slug}.md").write_text(f"# Title {slug}\n", encoding="utf-8")
                (l10n_dir / "ja" / f"{slug}.po").write_text(_make_po(f"Title {slug}", f"題 {slug}"), encoding="utf-8")

            cfg = l10n_dir / "po4a.cfg"
            cfg.write_text(
                "[po4a_langs] ja\n"
                "[type: book-markdown] $(source)/ch1.md ja:$(output)/ch1.md\n"
                "[type: book-markdown] $(source)/ch2.md ja:$(output)/ch2.md\n",
                encoding="utf-8",
            )

            cache_file = root / "catalog-refresh.json"
            base_args = [
                "--config",
                str(cfg),
                "--l10n-dir",
                str(l10n_dir),
                "--source-dir",
                str(src_dir),
                "--output-dir",
                str(out_dir),
                "--cache-file",
                str(cache_file),
            ]

            merged_history: list[list[str]] = []
            orig_update = update_po4a_catalogs.po_markdown.update_catalogs

            def spy_update(book, *, force=False, verbose=False):
                merged = orig_update(book, force=force, verbose=False)
                merged_history.append(merged)
                return merged

            with patch.object(update_po4a_catalogs.po_markdown, "update_catalogs", side_effect=spy_update):
                # 1st run extracts POTs and confirms both POs match.
                self.assertEqual(update_po4a_catalogs.main(base_args), 0)
                self.assertEqual(len(merged_history), 1)

                # Unchanged inputs hit the stamp cache without calling update_catalogs.
                self.assertEqual(update_po4a_catalogs.main(base_args), 0)
                self.assertEqual(len(merged_history), 1)

                # Editing only Japanese msgstr in ch1.po does not trigger any msgmerge.
                (l10n_dir / "ja" / "ch1.po").write_text(_make_po("Title ch1", "改題 ch1"), encoding="utf-8")
                self.assertEqual(update_po4a_catalogs.main(base_args), 0)
                self.assertEqual(merged_history[-1], [])

                # Reverting ch1.po to an older msgid MUST be detected and merge ONLY ch1.md.
                (l10n_dir / "ja" / "ch1.po").write_text(_make_po("Stale Title ch1", "旧題"), encoding="utf-8")
                self.assertEqual(update_po4a_catalogs.main(base_args), 0)
                self.assertEqual(merged_history[-1], ["ch1.md"])

                # Restore synchronized ch1.po, then edit English ch2.md -> merges ONLY ch2.md.
                (l10n_dir / "ja" / "ch1.po").write_text(_make_po("Title ch1", "改題 ch1"), encoding="utf-8")
                (src_dir / "ch2.md").write_text("# Title ch2 updated\n", encoding="utf-8")
                self.assertEqual(update_po4a_catalogs.main(base_args), 0)
                self.assertEqual(merged_history[-1], ["ch2.md"])


if __name__ == "__main__":
    unittest.main()
