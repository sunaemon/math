"""Unit tests for the LPT subprocess-isolated Python test runner."""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from tools import run_python_tests as runner

RUNNER_PATH = Path(runner.__file__).resolve()


class RunPythonTestsUnitTest(unittest.TestCase):
    def test_heavy_module_splits_large_classes_and_sorts_heaviest_first(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tests_dir = root / "tests"
            tests_dir.mkdir()

            small = tests_dir / "test_small.py"
            small.write_text(
                "import unittest\nclass SmallTest(unittest.TestCase):\n    def test_ok(self):\n        pass\n",
                encoding="utf-8",
            )

            methods = "\n".join(
                f"    def test_case_{i:02d}(self):\n        # {'x' * 2400}\n        self.assertEqual({i}, {i})\n"
                for i in range(16)
            )
            fixture_cls = (
                "class WithClassFixture(unittest.TestCase):\n"
                "    @classmethod\n"
                "    def setUpClass(cls):\n"
                "        pass\n" + "\n".join(f"    def test_f_{i}(self):\n        pass\n" for i in range(14))
            )
            heavy = tests_dir / "test_heavy.py"
            heavy.write_text(
                f"import unittest\n# operator_evidence\nclass BigClass(unittest.TestCase):\n{methods}\n\n{fixture_cls}\n",
                encoding="utf-8",
            )

            shards = runner.discover_shards(tests_dir, "test_*.py", [], root)
            # BigClass (16 methods, >35 KB file, no setUpClass) splits into multiple method chunks;
            # WithClassFixture keeps a single class shard; SmallTest stays a module shard sorted last.
            big_shards = [s for s in shards if s.shard_id.startswith("test_heavy.BigClass[")]
            self.assertGreater(len(big_shards), 1)
            self.assertIn("test_heavy.WithClassFixture", [s.shard_id for s in shards])
            self.assertEqual(shards[-1].shard_id, "test_small")

            # Serial and parallel runs execute the exact same 1 + 16 + 14 = 31 tests.
            for jobs in ("1", "4"):
                res = subprocess.run(
                    [sys.executable, str(RUNNER_PATH), "-s", "tests", "-j", jobs],
                    cwd=root,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(res.returncode, 0, res.stderr)
                self.assertIn("Ran 31 tests", res.stderr)
                self.assertIn("OK", res.stderr)

    def test_worker_subprocess_isolates_chdir_and_env_and_aggregates_failures(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tests_dir = root / "tests"
            tests_dir.mkdir()
            sub = root / "subdir"
            sub.mkdir()

            (tests_dir / "test_mutator_a.py").write_text(
                "import os, unittest\n"
                "class MutatorATest(unittest.TestCase):\n"
                "    def test_chdir_and_env(self):\n"
                f"        os.chdir({str(sub)!r})\n"
                "        os.environ['SHARED_TEST_FLAG'] = 'mutated_by_a'\n",
                encoding="utf-8",
            )
            (tests_dir / "test_mutator_b.py").write_text(
                "import os, pathlib, unittest\n"
                "class MutatorBTest(unittest.TestCase):\n"
                "    def test_clean_cwd_and_env(self):\n"
                f"        self.assertEqual(pathlib.Path.cwd().resolve(), pathlib.Path({str(root)!r}).resolve())\n"
                "        self.assertNotIn('SHARED_TEST_FLAG', os.environ)\n",
                encoding="utf-8",
            )

            env = {k: v for k, v in os.environ.items() if k != "SHARED_TEST_FLAG"}
            res = subprocess.run(
                [sys.executable, str(RUNNER_PATH), "-s", "tests", "-j", "1"],
                cwd=root,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertIn("Ran 2 tests", res.stderr)

            # Verify `-k` filtering and non-zero failure traceback aggregation.
            (tests_dir / "test_failing.py").write_text(
                "import unittest\n"
                "class FailingTest(unittest.TestCase):\n"
                "    def test_boom(self):\n"
                "        self.assertEqual(1, 2, 'deliberate mismatch')\n",
                encoding="utf-8",
            )
            fail_res = subprocess.run(
                [sys.executable, str(RUNNER_PATH), "-s", "tests", "-j", "2"],
                cwd=root,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(fail_res.returncode, 1)
            self.assertIn("FAIL: test_failing.FailingTest.test_boom", fail_res.stderr)
            self.assertIn("deliberate mismatch", fail_res.stderr)
            self.assertIn("Ran 3 tests", fail_res.stderr)

            k_res = subprocess.run(
                [sys.executable, str(RUNNER_PATH), "-s", "tests", "-k", "test_clean_cwd_and_env"],
                cwd=root,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(k_res.returncode, 0, k_res.stderr)
            self.assertIn("Ran 1 test ", k_res.stderr)

    def test_repository_sharded_count_matches_unittest_discover_exactly(self) -> None:
        repo_root = RUNNER_PATH.parents[1]
        tests_dir = repo_root / "tests"
        discover_count = unittest.defaultTestLoader.discover(str(tests_dir), "test_*.py").countTestCases()
        shards = runner.discover_shards(tests_dir, "test_*.py", [], repo_root)
        sharded_count = sum(
            unittest.defaultTestLoader.loadTestsFromNames(list(s.targets)).countTestCases() for s in shards
        )
        self.assertEqual(sharded_count, discover_count)


if __name__ == "__main__":
    unittest.main()
