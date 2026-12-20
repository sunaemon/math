from __future__ import annotations

import os
import sys
import tempfile
import unittest
from pathlib import Path

from tools import run_prettier


class RunPrettierTests(unittest.TestCase):
    def test_discover_files_prunes_ignored_dirs_symlinks_and_non_prettier_exts(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / ".prettierrc.json").write_text("{}\n", encoding="utf-8")
            (root / "README.md").write_text("# Title\n", encoding="utf-8")
            (root / "project.code-workspace").write_text("{}\n", encoding="utf-8")
            (root / "Mod.lean").write_text("def x := 1\n", encoding="utf-8")
            (root / "script.py").write_text("x = 1\n", encoding="utf-8")
            (root / "build").mkdir()
            (root / "build" / "artifact.json").write_text("{}\n", encoding="utf-8")
            (root / ".lake").mkdir()
            (root / ".lake" / "pkg.json").write_text("{}\n", encoding="utf-8")
            os.symlink(root / "README.md", root / "LINK.md")

            candidates = run_prettier.discover_files(root)
            self.assertIn("README.md", candidates)
            self.assertIn("project.code-workspace", candidates)
            self.assertNotIn("Mod.lean", candidates)
            self.assertNotIn("script.py", candidates)
            self.assertNotIn("build/artifact.json", candidates)
            self.assertNotIn(".lake/pkg.json", candidates)
            self.assertNotIn("LINK.md", candidates)

    def test_validate_cache_zero_omits_prettier_cache_flags(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "doc.md").write_text("# Doc\n", encoding="utf-8")
            args_log = root / "build" / "args.txt"
            fake_prettier = root / "build" / "fake.py"
            fake_prettier.parent.mkdir(parents=True, exist_ok=True)
            fake_prettier.write_text(
                f"import sys\nfrom pathlib import Path\nPath({str(args_log)!r}).write_text(' '.join(sys.argv[1:]))\n",
                encoding="utf-8",
            )
            old_env = os.environ.get("VALIDATE_CACHE")
            try:
                os.environ["VALIDATE_CACHE"] = "0"
                rc = run_prettier.main(
                    ["--mode", "check", "--root", str(root), "--", sys.executable, str(fake_prettier)]
                )
                self.assertEqual(rc, 0)
                self.assertNotIn("--cache", args_log.read_text(encoding="utf-8"))
            finally:
                if old_env is None:
                    os.environ.pop("VALIDATE_CACHE", None)
                else:
                    os.environ["VALIDATE_CACHE"] = old_env


if __name__ == "__main__":
    unittest.main()
