#!/usr/bin/env python3
"""Deterministic, subprocess-isolated LPT parallel unittest runner (stdlib only).

Shards heavy test modules at `TestCase` class / method-chunk granularity so a
single 6,000-line module cannot bottleneck the suite, sorts shards heaviest-first
(Longest Processing Time first), and dispatches each shard in an isolated worker
subprocess so `os.chdir()`, `os.environ`, and module-global `unittest.mock.patch`
mutations never collide across concurrent workers.
"""

from __future__ import annotations

import argparse
import ast
import io
import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from dataclasses import dataclass
from pathlib import Path

SPLIT_MODULE_THRESHOLD_BYTES = 35_000
SPLIT_CLASS_THRESHOLD_METHODS = 10
TARGET_CHUNK_BYTES = 12_000
MAX_METHODS_PER_CHUNK = 10

HEAVY_KEYWORDS = (
    "operator_evidence",
    "correspondence",
    "lean_export",
    "check_sort_pilot",
    "book_build_recovery",
    "edit_translation",
)


@dataclass(frozen=True)
class TestShard:
    shard_id: str
    targets: tuple[str, ...]
    weight: float


def default_jobs() -> int:
    for env_var in ("PYTHON_TEST_JOBS", "TEST_JOBS"):
        raw = os.environ.get(env_var, "").strip()
        if raw:
            try:
                val = int(raw)
                if val >= 1:
                    return val
            except ValueError:
                pass
    return min(os.cpu_count() or 4, 8)


def _heavy_multiplier(source_slice: str) -> float:
    return 4.0 if any(kw in source_slice for kw in HEAVY_KEYWORDS) else 1.0


def _is_direct_testcase_base(class_node: ast.ClassDef) -> bool:
    if not class_node.bases:
        return False
    for base in class_node.bases:
        if isinstance(base, ast.Name) and base.id == "TestCase":
            continue
        if (
            isinstance(base, ast.Attribute)
            and isinstance(base.value, ast.Name)
            and base.value.id == "unittest"
            and base.attr == "TestCase"
        ):
            continue
        return False
    return True


def shard_test_file(file_path: Path, start_dir: Path) -> list[TestShard]:
    rel = file_path.resolve().relative_to(start_dir.resolve())
    module_name = ".".join(rel.with_suffix("").parts)
    src = file_path.read_text(encoding="utf-8")
    size = len(src.encode("utf-8"))

    if size < SPLIT_MODULE_THRESHOLD_BYTES or "load_tests" in src:
        return [
            TestShard(
                shard_id=module_name,
                targets=(module_name,),
                weight=size * _heavy_multiplier(src),
            )
        ]

    try:
        tree = ast.parse(src, filename=str(file_path))
    except SyntaxError:
        return [TestShard(shard_id=module_name, targets=(module_name,), weight=float(size))]

    lines = src.splitlines(keepends=True)
    line_byte_offsets = [0]
    for ln in lines:
        line_byte_offsets.append(line_byte_offsets[-1] + len(ln.encode("utf-8")))

    def span_bytes(node: ast.AST) -> tuple[int, str]:
        lineno = getattr(node, "lineno", 1)
        end_lineno = getattr(node, "end_lineno", lineno)
        b_start = line_byte_offsets[max(0, lineno - 1)]
        b_end = line_byte_offsets[min(len(lines), end_lineno)]
        text = "".join(lines[max(0, lineno - 1) : min(len(lines), end_lineno)])
        return max(1, b_end - b_start), text

    class_nodes: list[ast.ClassDef] = []
    for node in tree.body:
        if isinstance(node, ast.ClassDef):
            test_methods = [
                n
                for n in node.body
                if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name.startswith("test")
            ]
            if test_methods:
                if not _is_direct_testcase_base(node):
                    # Inherited test methods may live on a base class; keep whole module intact.
                    return [
                        TestShard(
                            shard_id=module_name,
                            targets=(module_name,),
                            weight=size * _heavy_multiplier(src),
                        )
                    ]
                class_nodes.append(node)

    if not class_nodes:
        return [TestShard(shard_id=module_name, targets=(module_name,), weight=float(size))]

    module_mult = _heavy_multiplier(src)
    shards: list[TestShard] = []
    for cls in class_nodes:
        cls_name = f"{module_name}.{cls.name}"
        has_class_fixture = any(
            isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name in ("setUpClass", "tearDownClass")
            for n in cls.body
        )
        methods = [
            n for n in cls.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name.startswith("test")
        ]
        if has_class_fixture or len(methods) <= SPLIT_CLASS_THRESHOLD_METHODS:
            cls_bytes, cls_text = span_bytes(cls)
            mult = max(module_mult, _heavy_multiplier(cls_text))
            shards.append(TestShard(shard_id=cls_name, targets=(cls_name,), weight=cls_bytes * mult))
            continue

        chunk_targets: list[str] = []
        chunk_weight = 0.0
        chunk_idx = 0
        for m in methods:
            m_bytes, m_text = span_bytes(m)
            mult = max(module_mult, _heavy_multiplier(m_text))
            w = m_bytes * mult
            if chunk_targets and (
                len(chunk_targets) >= MAX_METHODS_PER_CHUNK
                or (chunk_weight + w >= TARGET_CHUNK_BYTES * mult and len(chunk_targets) >= 2)
            ):
                shards.append(
                    TestShard(
                        shard_id=f"{cls_name}[{chunk_idx}]",
                        targets=tuple(chunk_targets),
                        weight=chunk_weight,
                    )
                )
                chunk_idx += 1
                chunk_targets = []
                chunk_weight = 0.0
            chunk_targets.append(f"{cls_name}.{m.name}")
            chunk_weight += w
        if chunk_targets:
            shards.append(
                TestShard(
                    shard_id=f"{cls_name}[{chunk_idx}]",
                    targets=tuple(chunk_targets),
                    weight=chunk_weight,
                )
            )

    return shards


def discover_shards(start_dir: Path, pattern: str, explicit_targets: list[str], top_dir: Path) -> list[TestShard]:
    start_resolved = start_dir.resolve()
    top_resolved = top_dir.resolve()
    shards: list[TestShard] = []

    if not explicit_targets:
        for path in sorted(start_resolved.glob(pattern)):
            if path.is_file():
                shards.extend(shard_test_file(path, start_resolved))
    else:
        for target in explicit_targets:
            candidate = Path(target)
            if not candidate.is_absolute():
                candidate = (top_resolved / candidate).resolve()
            if candidate.is_file() and candidate.suffix == ".py":
                try:
                    shards.extend(shard_test_file(candidate, start_resolved))
                    continue
                except ValueError:
                    rel_top = candidate.relative_to(top_resolved)
                    mod = ".".join(rel_top.with_suffix("").parts)
                    shards.append(TestShard(shard_id=mod, targets=(mod,), weight=float(candidate.stat().st_size)))
                    continue
            # Dotted target: check if it names a whole module file inside start_dir.
            mod_file = start_resolved / (target.replace(".", "/") + ".py")
            if mod_file.is_file():
                shards.extend(shard_test_file(mod_file, start_resolved))
            else:
                # Strip leading `tests.` prefix if start_dir is `tests` so loader resolves identically.
                norm_target = target
                start_pkg = start_resolved.name + "."
                if norm_target.startswith(start_pkg) and not (start_resolved / "__init__.py").exists():
                    norm_target = norm_target[len(start_pkg) :]
                shards.append(TestShard(shard_id=norm_target, targets=(norm_target,), weight=10_000.0))

    # Deterministic Longest Processing Time (LPT) ordering.
    shards.sort(key=lambda s: (-s.weight, s.shard_id))
    return shards


class _CollectingResult(unittest.TestResult):
    def __init__(self, verbose: bool) -> None:
        super().__init__()
        self.verbose_flag = verbose
        self.verbose_lines: list[str] = []

    def addSuccess(self, test: unittest.TestCase) -> None:
        super().addSuccess(test)
        if self.verbose_flag:
            self.verbose_lines.append(f"{test.id()} ... ok")

    def addFailure(self, test: unittest.TestCase, err) -> None:  # type: ignore[override]
        super().addFailure(test, err)
        if self.verbose_flag:
            self.verbose_lines.append(f"{test.id()} ... FAIL")

    def addError(self, test: unittest.TestCase, err) -> None:  # type: ignore[override]
        super().addError(test, err)
        if self.verbose_flag:
            self.verbose_lines.append(f"{test.id()} ... ERROR")

    def addSkip(self, test: unittest.TestCase, reason: str) -> None:
        super().addSkip(test, reason)
        if self.verbose_flag:
            self.verbose_lines.append(f"{test.id()} ... skipped {reason!r}")


def _run_worker(
    start_dir: Path,
    top_dir: Path,
    result_json: Path,
    targets: list[str],
    k_patterns: list[str],
    verbose: bool,
    failfast: bool,
) -> int:
    t0 = time.perf_counter()
    top_str = str(top_dir.resolve())
    start_str = str(start_dir.resolve())
    for entry in (top_str, start_str):
        if entry in sys.path:
            sys.path.remove(entry)
        sys.path.insert(0, entry)

    buf = io.StringIO()
    orig_stdout, orig_stderr = sys.stdout, sys.stderr
    sys.stdout = buf
    sys.stderr = buf
    try:
        loader = unittest.TestLoader()
        if k_patterns:
            loader.testNamePatterns = [pat if "*" in pat else f"*{pat}*" for pat in k_patterns]
        suite = loader.loadTestsFromNames(targets)
        result = _CollectingResult(verbose=verbose)
        result.failfast = failfast
        suite.run(result)
        payload = {
            "testsRun": result.testsRun,
            "skipped": len(result.skipped),
            "expectedFailures": len(result.expectedFailures),
            "unexpectedSuccesses": [t.id() for t in result.unexpectedSuccesses],
            "failures": [[t.id(), tb] for t, tb in result.failures],
            "errors": [[t.id(), tb] for t, tb in result.errors],
            "verboseLines": result.verbose_lines,
            "output": buf.getvalue(),
            "elapsed": time.perf_counter() - t0,
        }
    except BaseException as exc:  # noqa: BLE001
        import traceback

        payload = {
            "testsRun": 0,
            "skipped": 0,
            "expectedFailures": 0,
            "unexpectedSuccesses": [],
            "failures": [],
            "errors": [[",".join(targets), traceback.format_exc() or str(exc)]],
            "verboseLines": [],
            "output": buf.getvalue(),
            "elapsed": time.perf_counter() - t0,
        }
    finally:
        sys.stdout = orig_stdout
        sys.stderr = orig_stderr

    result_json.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")
    return 0


def run_parallel(
    shards: list[TestShard],
    *,
    start_dir: Path,
    top_dir: Path,
    jobs: int,
    k_patterns: list[str],
    verbose: bool,
    failfast: bool,
) -> int:
    t_start = time.perf_counter()
    if not shards:
        print("Ran 0 tests in 0.000s\n\nNO TESTS RAN", file=sys.stderr)
        return 5

    max_workers = max(1, min(jobs, len(shards)))
    script_path = str(Path(__file__).resolve())
    pending_idx = 0
    stop_launching = False

    with tempfile.TemporaryDirectory(prefix="py-test-runner-") as tmp_dir:
        tmp_root = Path(tmp_dir)
        running: list[tuple[int, TestShard, subprocess.Popen[str], Path]] = []
        results_by_idx: dict[int, dict[str, object]] = {}

        def launch_next() -> bool:
            nonlocal pending_idx
            if stop_launching or pending_idx >= len(shards):
                return False
            idx = pending_idx
            pending_idx += 1
            shard = shards[idx]
            res_file = tmp_root / f"shard-{idx}.json"
            cmd = [
                sys.executable,
                script_path,
                "--worker",
                "--start-dir",
                str(start_dir),
                "--top-level-directory",
                str(top_dir),
                "--result-json",
                str(res_file),
            ]
            if verbose:
                cmd.append("--verbose")
            if failfast:
                cmd.append("--failfast")
            for pat in k_patterns:
                cmd.extend(["-k", pat])
            cmd.append("--")
            cmd.extend(shard.targets)
            proc = subprocess.Popen(
                cmd,
                cwd=top_dir,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            running.append((idx, shard, proc, res_file))
            return True

        while len(running) < max_workers and launch_next():
            pass

        while running:
            finished_pos: int | None = None
            for pos, (_idx, _shard, proc, _res_file) in enumerate(running):
                if proc.poll() is not None:
                    finished_pos = pos
                    break
            if finished_pos is None:
                time.sleep(0.01)
                continue

            idx, shard, proc, res_file = running.pop(finished_pos)
            raw_out, _ = proc.communicate()
            if res_file.is_file():
                data = json.loads(res_file.read_text(encoding="utf-8"))
            else:
                data = {
                    "testsRun": 0,
                    "skipped": 0,
                    "expectedFailures": 0,
                    "unexpectedSuccesses": [],
                    "failures": [],
                    "errors": [[shard.shard_id, f"Worker exited ({proc.returncode}) without result:\n{raw_out}"]],
                    "verboseLines": [],
                    "output": raw_out or "",
                    "elapsed": 0.0,
                }
            results_by_idx[idx] = data

            if verbose:
                for line in data.get("verboseLines", []):  # type: ignore[union-attr]
                    print(line, file=sys.stderr, flush=True)

            has_problem = bool(data.get("failures") or data.get("errors") or data.get("unexpectedSuccesses"))
            if failfast and has_problem:
                stop_launching = True
                for _r_idx, _r_shard, r_proc, _r_file in running:
                    r_proc.terminate()

            while len(running) < max_workers and launch_next():
                pass

    total_run = 0
    total_skipped = 0
    total_expected_failures = 0
    all_unexpected_successes: list[str] = []
    all_failures: list[tuple[str, str, str]] = []
    all_errors: list[tuple[str, str, str]] = []

    for idx in sorted(results_by_idx):
        data = results_by_idx[idx]
        total_run += int(data["testsRun"])  # type: ignore[arg-type]
        total_skipped += int(data["skipped"])  # type: ignore[arg-type]
        total_expected_failures += int(data["expectedFailures"])  # type: ignore[arg-type]
        out_snippet = str(data.get("output") or "").strip()
        for uid in data["unexpectedSuccesses"]:  # type: ignore[union-attr]
            all_unexpected_successes.append(str(uid))
        for tid, tb in data["failures"]:  # type: ignore[union-attr]
            all_failures.append((str(tid), str(tb), out_snippet))
        for tid, tb in data["errors"]:  # type: ignore[union-attr]
            all_errors.append((str(tid), str(tb), out_snippet))

    elapsed = time.perf_counter() - t_start

    for kind, items in (("ERROR", all_errors), ("FAIL", all_failures)):
        for tid, tb, out_snippet in items:
            print("=" * 70, file=sys.stderr)
            print(f"{kind}: {tid}", file=sys.stderr)
            print("-" * 70, file=sys.stderr)
            print(tb.rstrip(), file=sys.stderr)
            if out_snippet:
                print("-" * 70, file=sys.stderr)
                print(f"Captured worker output:\n{out_snippet}", file=sys.stderr)
            print(file=sys.stderr)

    print("-" * 70, file=sys.stderr)
    print(f"Ran {total_run} test{'s' if total_run != 1 else ''} in {elapsed:.3f}s\n", file=sys.stderr)

    if total_run == 0 and k_patterns:
        print("NO TESTS RAN", file=sys.stderr)
        return 5

    failed = bool(all_failures or all_errors or all_unexpected_successes)
    infos: list[str] = []
    if failed:
        if all_failures:
            infos.append(f"failures={len(all_failures)}")
        if all_errors:
            infos.append(f"errors={len(all_errors)}")
        if total_skipped:
            infos.append(f"skipped={total_skipped}")
        if total_expected_failures:
            infos.append(f"expected failures={total_expected_failures}")
        if all_unexpected_successes:
            infos.append(f"unexpected successes={len(all_unexpected_successes)}")
        print(f"FAILED ({', '.join(infos)})", file=sys.stderr)
        return 1

    if total_skipped:
        infos.append(f"skipped={total_skipped}")
    if total_expected_failures:
        infos.append(f"expected failures={total_expected_failures}")
    suffix = f" ({', '.join(infos)})" if infos else ""
    print(f"OK{suffix}", file=sys.stderr)
    return 0


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("subcommand", nargs="?", help="Optional `discover` keyword for unittest CLI compatibility")
    parser.add_argument("-s", "--start-directory", "--start-dir", dest="start_dir", type=Path, default=Path("tests"))
    parser.add_argument("-p", "--pattern", default="test_*.py")
    parser.add_argument("-t", "--top-level-directory", dest="top_dir", type=Path, default=Path.cwd())
    parser.add_argument("-j", "--jobs", type=int, default=default_jobs())
    parser.add_argument("-k", dest="k_patterns", action="append", default=[])
    parser.add_argument("-v", "--verbose", action="store_true")
    parser.add_argument("-q", "--quiet", action="store_true")
    parser.add_argument("-f", "--failfast", action="store_true")
    parser.add_argument("-b", "--buffer", action="store_true")
    parser.add_argument("-c", "--catch", action="store_true")
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--result-json", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("targets", nargs="*", help="Optional explicit test files or dotted unittest names")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)

    targets = list(args.targets)
    if args.subcommand and args.subcommand != "discover":
        targets.insert(0, args.subcommand)

    if args.worker:
        assert args.result_json is not None
        return _run_worker(
            start_dir=args.start_dir,
            top_dir=args.top_dir,
            result_json=args.result_json,
            targets=targets,
            k_patterns=args.k_patterns,
            verbose=args.verbose,
            failfast=args.failfast,
        )

    shards = discover_shards(
        start_dir=args.start_dir,
        pattern=args.pattern,
        explicit_targets=targets,
        top_dir=args.top_dir,
    )
    return run_parallel(
        shards,
        start_dir=args.start_dir,
        top_dir=args.top_dir,
        jobs=args.jobs,
        k_patterns=args.k_patterns,
        verbose=args.verbose,
        failfast=args.failfast,
    )


if __name__ == "__main__":
    raise SystemExit(main())
