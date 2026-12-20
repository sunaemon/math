"""Check that separate make invocations cannot overlap in the Cabal build tree."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# Use the same temporary object name as GHC and fail if a second writer
# grabs it. Check the lock itself too, so the test does not depend on timing.
FAKE_CABAL = """
import fcntl
import sys
import time
from pathlib import Path

folder = Path(next(a.split("=", 1)[1] for a in sys.argv if a.startswith("--builddir=")))
with (folder / ".cabal.lock").open("a") as file:
    try:
        fcntl.flock(file, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        pass
    else:
        sys.exit(f"no lock during {sys.argv[1]}")
binary = folder / "filter-exe"
if sys.argv[1] == "list-bin":
    print(binary)
else:
    obj = folder / "SemanticExpr.o.tmp"
    with obj.open("x") as out:
        out.write("ready")
    time.sleep(0.05)
    obj.replace(binary)
"""


class CabalLockTests(unittest.TestCase):
    def test_build_and_golden_tests_share_a_lock(self):
        with tempfile.TemporaryDirectory() as temp:
            folder = Path(temp)
            fake = folder / "cabal.py"
            fake.write_text(FAKE_CABAL)
            target = folder / "book-filter"
            command = [
                "make",
                "REMOTE_SANDBOX_HOST=",
                "SKIP_GENERATED_INCLUDES=1",
                f"BUILD_DIR={folder}",
                f"FAST_PYTHON={sys.executable}",
                f"CABAL={sys.executable} {fake}",
            ]
            processes = [
                subprocess.Popen(
                    [*command, goal], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
                )
                for goal in (str(target), str(target), "test-haskell")
            ]
            try:
                logs = [proc.communicate(timeout=30)[0] for proc in processes]
                self.assertEqual([proc.returncode for proc in processes], [0, 0, 0], "\n".join(logs))
                self.assertEqual(target.read_text(), "ready")
            finally:
                for proc in processes:
                    if proc.poll() is None:
                        proc.kill()
                        proc.communicate()
