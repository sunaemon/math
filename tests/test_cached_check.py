"""Unit tests for content-addressed check, booklink-inject, and sourcemap caches."""

from __future__ import annotations

import json
import stat
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import booklink_sourcemap as sourcemap
import cached_check
import inject_booklinks_cached as inject_cached


class ValidationCacheHelpersTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)

    def test_cached_check_reuses_passing_and_invalidates_on_edit_never_caches_failure(self):
        target = self.root / "input.txt"
        target.write_text("alpha\n", encoding="utf-8")
        counter = self.root / "runs.txt"
        script = self.root / "tool.py"
        script.write_text(
            "import pathlib, sys\n"
            f"c = pathlib.Path({str(counter)!r})\n"
            "c.write_text((c.read_text() if c.exists() else '') + 'x')\n"
            "sys.exit(0 if 'fail' not in pathlib.Path(sys.argv[1]).read_text() else 1)\n",
            encoding="utf-8",
        )
        cache_dir = self.root / "cache"
        argv = [
            "--name",
            "demo",
            "--cache-dir",
            str(cache_dir),
            "--input",
            str(target),
            "--",
            sys.executable,
            str(script),
            str(target),
        ]
        self.assertEqual(cached_check.main(argv), 0)
        self.assertEqual(cached_check.main(argv), 0)
        self.assertEqual(counter.read_text(), "x")

        target.write_text("beta\n", encoding="utf-8")
        self.assertEqual(cached_check.main(argv), 0)
        self.assertEqual(counter.read_text(), "xx")

        target.write_text("fail\n", encoding="utf-8")
        self.assertEqual(cached_check.main(argv), 1)
        self.assertEqual(cached_check.main(argv), 1)
        self.assertEqual(counter.read_text(), "xxxx")

    def test_inject_booklinks_cached_tracks_only_relevant_chapter_slice(self):
        fake_filter = self.root / "fake-filter"
        calls = self.root / "calls"
        fake_filter.write_text(
            f"#!{sys.executable}\n"
            "import pathlib, sys\n"
            f"c = pathlib.Path({str(calls)!r})\n"
            "c.write_text((c.read_text() if c.exists() else '') + '1')\n"
            "src = pathlib.Path(sys.argv[sys.argv.index('--source') + 1])\n"
            "out = pathlib.Path(sys.argv[sys.argv.index('--out') + 1])\n"
            "out.parent.mkdir(parents=True, exist_ok=True)\n"
            "out.write_text('INJECTED:' + src.read_text())\n",
            encoding="utf-8",
        )
        fake_filter.chmod(fake_filter.stat().st_mode | stat.S_IXUSR)

        ch1 = self.root / "ch1.md"
        ch2 = self.root / "ch2.md"
        ch1.write_text("Chapter 1\n", encoding="utf-8")
        ch2.write_text("Chapter 2\n", encoding="utf-8")
        sm_path = self.root / "sm.json"
        sm_data = {
            "version": 2,
            "coordinateSystem": {},
            "entries": [
                {"match": {"status": "matched", "source": str(ch1.absolute()), "startOffset": 0, "endOffset": 9}},
                {"match": {"status": "matched", "source": str(ch2.absolute()), "startOffset": 0, "endOffset": 9}},
            ],
            "skips": [],
        }
        sm_path.write_text(json.dumps(sm_data), encoding="utf-8")
        out1 = self.root / "out" / "ch1.md"
        cache_dir = self.root / "inject-cache"
        argv = [
            "--filter-bin",
            str(fake_filter),
            "--sourcemap",
            str(sm_path),
            "--source",
            str(ch1),
            "--out",
            str(out1),
            "--cache-dir",
            str(cache_dir),
        ]
        self.assertEqual(inject_cached.main(argv), 0)
        self.assertEqual(out1.read_text(), "INJECTED:Chapter 1\n")
        self.assertEqual(calls.read_text(), "1")

        # Changing ch2's span in the monolithic sourcemap does NOT re-run filter for ch1!
        sm_data["entries"][1]["match"]["endOffset"] = 7
        sm_path.write_text(json.dumps(sm_data), encoding="utf-8")
        out1.unlink()
        self.assertEqual(inject_cached.main(argv), 0)
        self.assertEqual(out1.read_text(), "INJECTED:Chapter 1\n")
        self.assertEqual(calls.read_text(), "1")

        # Changing ch1's span DOES re-run filter for ch1.
        sm_data["entries"][0]["match"]["endOffset"] = 7
        sm_path.write_text(json.dumps(sm_data), encoding="utf-8")
        self.assertEqual(inject_cached.main(argv), 0)
        self.assertEqual(calls.read_text(), "11")

    def test_booklink_sourcemap_cache_reuses_unchanged_lean_files(self):
        src_dir = self.root / "bk" / "src" / "book"
        lean_dir = self.root / "bk" / "lean"
        src_dir.mkdir(parents=True)
        lean_dir.mkdir(parents=True)
        (self.root / "bk" / "src" / "book.json").write_text(
            json.dumps({"chapters": ["bk/src/book/ch.md"]}), encoding="utf-8"
        )
        ch = src_dir / "ch.md"
        ch.write_text("Alpha beta gamma.\n", encoding="utf-8")
        lean_a = lean_dir / "A.lean"
        lean_a.write_text(
            "/-@ booklink:\n  source: book/ch.md\n  target: prose\n  excerpt: |\n    Alpha beta gamma.\n-/\ndef a := 1\n",
            encoding="utf-8",
        )
        cache_dir = self.root / "sm-cache"
        first = sourcemap.build_combined_sourcemap(self.root, [lean_a], cache_dir=cache_dir)
        with patch.object(sourcemap, "build_sourcemap", wraps=sourcemap.build_sourcemap) as spy:
            second = sourcemap.build_combined_sourcemap(self.root, [lean_a], cache_dir=cache_dir)
            self.assertEqual(spy.call_count, 0)
            self.assertEqual(first, second)
            ch.write_text("Alpha beta gamma. More text.\n", encoding="utf-8")
            third = sourcemap.build_combined_sourcemap(self.root, [lean_a], cache_dir=cache_dir)
            self.assertEqual(spy.call_count, 1)
            self.assertEqual(third["counts"], {"matched": 1})


if __name__ == "__main__":
    unittest.main()
