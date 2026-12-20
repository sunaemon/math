"""Persistent Lean checks must reject stale, failed, and warning-bearing evidence."""

import contextlib
import importlib.util
import queue
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import MagicMock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
SPEC = importlib.util.spec_from_file_location("tested_lean_server", ROOT / "tools/lean_export_server.py")
server_module = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(server_module)


def probe(value):
    return (
        f'import Lean\nopen Lean\nrun_cmd logInfo "SORT_PILOT {{\\"declaration\\":\\"probe\\",\\"value\\":{value}}}"\n'
    )


class LeanExportServerTests(unittest.TestCase):
    def test_warm_versions_do_not_retain_declarations_errors_or_warnings(self):
        import check_sort_pilot

        with contextlib.closing(server_module.LeanServer()) as server:
            first = "import Lean\ndef oldProbe : Nat := 7\n" + probe(1).split("import Lean\n", 1)[1]
            self.assertEqual(server.export(first)["probe"]["value"], 1)
            self.assertEqual(server.export(probe(2))["probe"]["value"], 2)
            with self.assertRaises(ValueError):
                server.export("import Lean\n#check oldProbe\n" + probe(3).split("import Lean\n", 1)[1])
            with self.assertRaises(ValueError):
                server.export("import Lean\nexample : False := by trivial\n")
            with self.assertRaises(ValueError):
                server.export(
                    "import Lean\nset_option linter.unusedVariables true\ndef ignored (x : Nat) : Nat := 0\n"
                    + probe(4).split("import Lean\n", 1)[1]
                )
            with patch.dict("os.environ", {"BOOK_LEAN_EXPORT_BACKEND": "subprocess"}):
                expected = check_sort_pilot.export(probe(5))
            self.assertEqual(server.export(probe(5)), expected)
            pid = server.process.pid
            version = server.version
            with patch.object(server_module, "library_stamp", return_value="changed"):
                self.assertEqual(server.export(probe(6))["probe"]["value"], 6)
            self.assertEqual(server.process.pid, pid)
            self.assertGreater(server.version, version)

    def test_server_requests_and_other_versions_cannot_finish_a_check(self):
        server = server_module.LeanServer.__new__(server_module.LeanServer)
        server.request_id = 0
        server.messages = queue.Queue()
        server.messages.put({"id": 1, "method": "workspace/inlayHint/refresh"})
        for version, message in [(1, "stale"), (2, "current")]:
            server.messages.put(
                {
                    "method": "textDocument/publishDiagnostics",
                    "params": {
                        "uri": "file:///probe.lean",
                        "version": version,
                        "diagnostics": [{"message": message}],
                    },
                }
            )
        server.messages.put({"id": 1, "result": {}})
        with patch.object(server, "_send"), patch.object(server, "_write") as reply:
            result = server._request("textDocument/waitForDiagnostics", {}, uri="file:///probe.lean", version=2)
        self.assertEqual(result, [{"message": "current"}])
        reply.assert_called_once_with({"jsonrpc": "2.0", "id": 1, "result": None})

    def test_open_never_builds_and_mid_check_changes_discard_evidence(self):
        server = server_module.LeanServer.__new__(server_module.LeanServer)
        server.documents = {}
        server.version = 0
        server.stamp = "before"
        diagnostics = [{"severity": 3, "message": 'SORT_PILOT {"declaration":"probe","value":1}'}]
        with (
            tempfile.TemporaryDirectory() as directory,
            patch.object(server_module, "library_stamp", side_effect=["before", "after"]),
            patch.object(server, "_send") as send,
            patch.object(server, "_request", return_value=diagnostics),
        ):
            server.directory = directory
            with self.assertRaisesRegex(RuntimeError, "changed during export"):
                server.export(probe(1))
        self.assertEqual(send.call_args_list[0].args[0], "textDocument/didOpen")
        self.assertEqual(send.call_args_list[0].args[1]["dependencyBuildMode"], "never")
        self.assertEqual(send.call_args_list[-1].args[0], "textDocument/didClose")

    def test_cancelled_client_stream_close_does_not_stop_daemon(self):
        broken = MagicMock()
        broken.makefile.return_value.__exit__.side_effect = BrokenPipeError("cancelled client")
        following = MagicMock()
        listener = MagicMock()
        listener.accept.side_effect = [(broken, None), (following, None)]
        with (
            tempfile.TemporaryDirectory() as directory,
            patch.object(server_module, "SOCKET", Path(directory) / "test.sock"),
            patch.object(server_module.socket, "socket") as socket_factory,
            patch.object(server_module, "receive_frame", side_effect=[{"op": "status"}, {"op": "stop"}]),
            patch.object(server_module, "send_frame") as send,
            patch.object(server_module.os, "chmod"),
            patch("builtins.print"),
        ):
            socket_factory.return_value.__enter__.return_value = listener
            server_module.serve()
        self.assertEqual(listener.accept.call_count, 2)
        self.assertEqual(send.call_count, 2)
        self.assertEqual(send.call_args.args[1], {"result": "stopped"})

    def test_stamp_detects_transitive_compiled_artifact_changes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            project_dir = root / "sample-project"
            project_dir.mkdir()
            (project_dir / "lakefile.toml").write_text('name = "Sample"\n')
            package = project_dir / ".lake/packages/dependency/.lake/build/lib/lean/Nested"
            package.mkdir(parents=True)
            artifact = package / "Proof.olean.server"
            artifact.write_text("old")
            before = server_module.library_stamp("sample-project", root=root)
            artifact.write_text("new")
            self.assertNotEqual(server_module.library_stamp("sample-project", root=root), before)
            before = server_module.library_stamp("sample-project", root=root)
            artifact.unlink()
            self.assertNotEqual(server_module.library_stamp("sample-project", root=root), before)

    def test_resolve_project_rejects_traversal_absolute_and_non_lake_dirs(self):
        import lean_export

        name_ps, dir_ps = server_module.resolve_project("polish-space")
        self.assertEqual(name_ps, "polish-space")
        self.assertEqual(dir_ps, ROOT / "polish-space")

        name_op, dir_op = server_module.resolve_project("./operational-probability")
        self.assertEqual(name_op, "operational-probability")
        self.assertEqual(dir_op, ROOT / "operational-probability")

        for invalid in (
            "",
            "   ",
            None,
            ".",
            "../polish-space",
            "polish-space/../../outside",
            str(ROOT / "polish-space"),
            "tools",
            "nonexistent-lake-project",
        ):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                server_module.resolve_project(invalid)  # type: ignore[arg-type]

        with tempfile.TemporaryDirectory() as outside_dir, tempfile.TemporaryDirectory() as repo_dir:
            outside = Path(outside_dir)
            (outside / "lakefile.toml").write_text('name = "Outside"\n')
            fake_root = Path(repo_dir)
            (fake_root / "escape").symlink_to(outside, target_is_directory=True)
            with self.assertRaises(ValueError):
                server_module.resolve_project("escape", root=fake_root)

        with self.assertRaises(ValueError):
            lean_export.export(probe(1), project="../polish-space")
        with self.assertRaises(ValueError):
            lean_export.export(probe(1), project="tools")

    def test_daemon_registry_switches_projects_and_rejects_invalid_project_over_wire(self):
        import io

        created_projects: list[str] = []

        class FakePool:
            def __init__(self, workers=None, *, project="polish-space", root=None, stamp_ttl=0.25):
                canonical, _ = server_module.resolve_project(project, root=root)
                self.project = canonical
                self.calls: list[str] = []
                self.closed = False
                created_projects.append(canonical)

            def export(self, source: str) -> dict:
                self.calls.append(source)
                return {"probe": {"project": self.project, "count": len(self.calls)}}

            def primary_lean_pid(self) -> int:
                return 1000 + len(self.project)

            def close(self) -> None:
                self.closed = True

        with patch.object(server_module, "_DaemonServerPool", FakePool):
            registry = server_module._DaemonProjectRegistry(workers=2)
            try:
                # Default payload omits "project" -> defaults to "polish-space"
                buf1 = io.BytesIO()
                server_module._handle_export_connection(
                    registry,
                    contextlib.ExitStack(),
                    buf1,
                    {"op": "export", "source": "src1", "implementationHash": server_module.IMPLEMENTATION_HASH},
                )
                buf1.seek(0)
                self.assertEqual(
                    server_module.receive_frame(buf1),
                    {"result": {"probe": {"project": "polish-space", "count": 1}}},
                )

                # Switch to operational-probability inside the same daemon
                buf2 = io.BytesIO()
                server_module._handle_export_connection(
                    registry,
                    contextlib.ExitStack(),
                    buf2,
                    {
                        "op": "export",
                        "source": "src2",
                        "project": "operational-probability",
                        "implementationHash": server_module.IMPLEMENTATION_HASH,
                    },
                )
                buf2.seek(0)
                self.assertEqual(
                    server_module.receive_frame(buf2),
                    {"result": {"probe": {"project": "operational-probability", "count": 1}}},
                )

                # Reuse warm operational-probability pool via non-canonical "./operational-probability"
                buf3 = io.BytesIO()
                server_module._handle_export_connection(
                    registry,
                    contextlib.ExitStack(),
                    buf3,
                    {
                        "op": "export",
                        "source": "src3",
                        "project": "./operational-probability",
                        "implementationHash": server_module.IMPLEMENTATION_HASH,
                    },
                )
                buf3.seek(0)
                self.assertEqual(
                    server_module.receive_frame(buf3),
                    {"result": {"probe": {"project": "operational-probability", "count": 2}}},
                )
                self.assertEqual(created_projects, ["polish-space", "operational-probability"])
                self.assertEqual(
                    set(registry.status_projects().keys()),
                    {"polish-space", "operational-probability"},
                )

                # Reject path traversal and non-Lake directory over the wire without crashing
                for bad_proj in ("../outside", "tools"):
                    err_buf = io.BytesIO()
                    server_module._handle_export_connection(
                        registry,
                        contextlib.ExitStack(),
                        err_buf,
                        {
                            "op": "export",
                            "source": "src_bad",
                            "project": bad_proj,
                            "implementationHash": server_module.IMPLEMENTATION_HASH,
                        },
                    )
                    err_buf.seek(0)
                    err_reply = server_module.receive_frame(err_buf)
                    self.assertEqual(err_reply["kind"], "ValueError")
                    self.assertIn("error", err_reply)
            finally:
                registry.close()

    def test_live_multi_project_export_runs_in_operational_probability(self):
        import lean_export

        res_ps = lean_export.export_uncached(probe(71), project="polish-space")
        res_op = lean_export.export_uncached(probe(72), project="operational-probability")
        self.assertEqual(res_ps["probe"]["value"], 71)
        self.assertEqual(res_op["probe"]["value"], 72)

    def test_pool_isolates_value_errors_and_discards_mid_wave_build_changes(self):
        with contextlib.closing(server_module.LeanServerPool(workers=2)) as pool:
            bad = "import Lean\nexample : False := by trivial\n"
            results = pool.export_many([probe(10), bad, probe(20)])
            self.assertEqual(results[0]["probe"]["value"], 10)
            self.assertIsInstance(results[1], ValueError)
            self.assertEqual(results[2]["probe"]["value"], 20)
            with (
                patch.object(server_module, "library_stamp", side_effect=["wave_before", "wave_after"]),
                self.assertRaisesRegex(RuntimeError, "changed during export"),
            ):
                pool.export_many([probe(30), probe(40)])


if __name__ == "__main__":
    unittest.main()
