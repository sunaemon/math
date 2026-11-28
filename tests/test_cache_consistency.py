"""Architectural consistency checks between repository caches and the Makefile DAG."""

from __future__ import annotations

import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class CacheConsistencyTests(unittest.TestCase):
    def test_no_tool_references_cabal_internal_build_cache_dir_or_legacy_cache_dirs(self) -> None:
        """Cabal owns `build/cache/` (`--builddir=build`); repository caches must live under `build/tool-cache/`."""
        forbidden = (
            "build/cache/",
            "$(BUILD_DIR)/cache/",
            "build/translation-cache",
            "$(BUILD_DIR)/translation-cache",
            "build/translation-phrases-cache",
            "$(BUILD_DIR)/.prettiercache",
        )
        checked_paths = [
            ROOT / "Makefile",
            *sorted(ROOT.glob("*/translation.mk")),
            *sorted((ROOT / "tools").glob("*.py")),
            *sorted((ROOT / "tools/chapter-correspondence").glob("*.py")),
            *sorted((ROOT / "tools/formalization-viewer/server").glob("*.ts")),
        ]
        for path in checked_paths:
            non_comment_lines = [
                ln for ln in path.read_text(encoding="utf-8").splitlines() if not ln.lstrip().startswith(("#", "//"))
            ]
            text = "\n".join(non_comment_lines)
            for token in forbidden:
                self.assertNotIn(
                    token,
                    text,
                    f"{path.relative_to(ROOT)} references legacy/colliding cache path {token!r}; use build/tool-cache/",
                )

    def test_every_master_markdown_index_glossary_is_tracked_in_makefile(self) -> None:
        """`book-filter` and translation templates require `l10n/glossary-ja.yaml` on `.tex` targets in Make's DAG."""
        import subprocess

        proc = subprocess.run(
            ["make", "-p", "-n", "tex"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertIn(proc.returncode, (0, 2), proc.stderr)
        make_db = proc.stdout

        def deps_for_target(target: str) -> str:
            prefix = f"{target}:"
            collected = []
            for line in make_db.splitlines():
                if line.startswith(prefix):
                    collected.append(line[len(prefix) :])
            return " ".join(collected)

        glossary_re = re.compile(r"^index-glossary:\s*(\S+)\s*$", re.MULTILINE)
        expected_pairs: list[tuple[Path, str]] = []
        for master_md in sorted(ROOT.glob("*/src/*.md")):
            m = glossary_re.search(master_md.read_text(encoding="utf-8"))
            if m:
                expected_pairs.append((master_md, m.group(1).strip("\"'")))
        for po4a_cfg in sorted(ROOT.glob("*/l10n/po4a.cfg")):
            ja_dir = po4a_cfg.parents[1]
            glossary_rel = f"{ja_dir.name}/l10n/glossary-ja.yaml"
            if (ROOT / glossary_rel).is_file():
                for master_md in sorted(ja_dir.glob("src/*.md")):
                    if (master_md, glossary_rel) not in expected_pairs:
                        expected_pairs.append((master_md, glossary_rel))

        self.assertTrue(expected_pairs, "expected at least one Japanese book with glossary-ja.yaml")
        for master_md, glossary_path in expected_pairs:
            book_dir = master_md.parents[1].name
            stem = master_md.stem
            for suffix in (".tex", "-debug.tex", "-preview-master.tex"):
                target = f"{book_dir}/build/{stem}{suffix}"
                self.assertIn(
                    glossary_path,
                    deps_for_target(target),
                    f"{target} must depend on {glossary_path} in Make's expanded DAG",
                )

    def test_validate_cache_kill_switch_is_respected_by_all_cache_wrappers(self) -> None:
        """Every cache wrapper must check `VALIDATE_CACHE` so `VALIDATE_CACHE=0` forces a clean uncached run."""
        wrappers = [
            ROOT / "Makefile",
            ROOT / "tools/cached_check.py",
            ROOT / "tools/run_prettier.py",
            ROOT / "tools/update_po4a_catalogs.py",
            ROOT / "tools/inject_booklinks_cached.py",
            ROOT / "tools/booklink_sourcemap.py",
            ROOT / "tools/project_translation_sourcemap.py",
            ROOT / "tools/validate_lean.py",
            ROOT / "tools/chapter-correspondence/validate.py",
            ROOT / "tools/formalization-viewer/server/definition-audit.ts",
        ]
        for wrapper in wrappers:
            text = wrapper.read_text(encoding="utf-8")
            self.assertIn(
                "VALIDATE_CACHE",
                text,
                f"{wrapper.relative_to(ROOT)} does not honor the unified VALIDATE_CACHE kill-switch",
            )

    def test_shared_book_build_config_matches_makefile_and_server_boundary(self) -> None:
        """Pandoc/manifest config lives in `tools/book-build-config.json`, and no Python daemon sits under Node."""
        import json

        self.assertFalse(
            (ROOT / "tools/fast_section_preview.py").exists(),
            "Resident preview logic belongs in tools/formalization-viewer/server/ (TypeScript), not a Python daemon",
        )
        cfg = json.loads((ROOT / "tools/book-build-config.json").read_text(encoding="utf-8"))
        makefile_text = (ROOT / "Makefile").read_text(encoding="utf-8")
        self.assertIn(cfg["manifest"]["glob"], makefile_text)
        self.assertIn("$(BUILD_DIR)/pandoc/.templates-stamp", makefile_text)
        self.assertIn("$(BUILD_DIR)/book-filter", makefile_text)
        self.assertIn("$(BUILD_DIR)/fast-preview", makefile_text)


if __name__ == "__main__":
    unittest.main()
