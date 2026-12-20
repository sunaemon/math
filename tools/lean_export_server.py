"""Persistent, version-synchronized Lean evidence exporter over a local socket."""

from __future__ import annotations

import argparse
import concurrent.futures
import contextlib
import errno
import fcntl
import hashlib
import json
import os
import queue
import shutil
import socket
import struct
import subprocess
import tempfile
import threading
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_PROJECT = "polish-space"
RUNTIME = Path(tempfile.gettempdir()) / f"math-lean-export-{os.getuid()}"
SOCKET = RUNTIME / (hashlib.sha256(str(ROOT).encode()).hexdigest()[:16] + ".sock")


def resolve_project(project: str = DEFAULT_PROJECT, *, root: Path | None = None) -> tuple[str, Path]:
    """Validate an in-repo Lake project path and return (canonical_rel_path, resolved_dir)."""
    if not isinstance(project, str) or not project.strip():
        raise ValueError("Lean project must be a non-empty repository-relative path")
    raw = Path(project)
    if raw.is_absolute() or ".." in raw.parts:
        raise ValueError(f"Lean project must be inside the repository: {project}")
    repo_root = (ROOT if root is None else Path(root)).resolve()
    candidate = (repo_root / raw).resolve()
    if candidate == repo_root or not candidate.is_relative_to(repo_root):
        raise ValueError(f"Lean project must be inside the repository: {project}")
    if not candidate.is_dir():
        raise ValueError(f"Missing Lean project directory: {project}")
    if not ((candidate / "lakefile.toml").is_file() or (candidate / "lakefile.lean").is_file()):
        raise ValueError(f"Directory is not a Lake project (missing lakefile.toml/lakefile.lean): {project}")
    return candidate.relative_to(repo_root).as_posix(), candidate


def implementation_hash():
    return hashlib.sha256(Path(__file__).read_bytes() + (ROOT / "tools/lean_export.py").read_bytes()).hexdigest()


IMPLEMENTATION_HASH = implementation_hash()


def read_exact(stream, length):
    chunks = []
    while length:
        chunk = stream.read(length)
        if not chunk:
            raise EOFError("Lean export connection closed")
        chunks.append(chunk)
        length -= len(chunk)
    return b"".join(chunks)


def send_frame(stream, value):
    data = json.dumps(value, ensure_ascii=False).encode()
    stream.write(struct.pack("!Q", len(data)) + data)
    stream.flush()


def receive_frame(stream):
    length = struct.unpack("!Q", read_exact(stream, 8))[0]
    return json.loads(read_exact(stream, length))


def library_stamp(project: str = DEFAULT_PROJECT, *, root: Path | None = None):
    """Check compiled inputs, including transitive package and server artifacts."""
    _, project_dir = resolve_project(project, root=root)
    roots = [project_dir / ".lake/build/lib/lean", *project_dir.glob(".lake/packages/*/.lake/build/lib/lean")]
    entries: list[str] = []
    stack = [str(p) for p in roots if p.exists()]
    while stack:
        with os.scandir(stack.pop()) as children:
            for entry in children:
                if entry.is_dir(follow_symlinks=False):
                    stack.append(entry.path)
                elif ".olean" in entry.name:
                    stat = entry.stat(follow_symlinks=False)
                    entries.append(f"{entry.path}\0{stat.st_mtime_ns}\0{stat.st_size}\0{stat.st_ctime_ns}\n")
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.lean", "lakefile.toml"):
        path = project_dir / name
        if path.exists():
            stat = path.stat()
            entries.append(f"{path}\0{stat.st_mtime_ns}\0{stat.st_size}\0{stat.st_ctime_ns}\n")
    entries.sort()
    return hashlib.sha256("".join(entries).encode("utf-8")).hexdigest()


class BuildChangedError(RuntimeError):
    """Evidence was produced while compiled dependencies changed."""


def _safe_close(stream) -> None:
    with contextlib.suppress(OSError):
        stream.close()


class LeanServer:
    project: str = DEFAULT_PROJECT
    root: Path | None = None

    def __init__(
        self,
        *,
        project: str = DEFAULT_PROJECT,
        stamp: str | None = None,
        root: Path | None = None,
    ):
        self.project, self.project_dir = resolve_project(project, root=root)
        self.root = root
        resources = contextlib.ExitStack()
        self.resources = resources
        ready = False
        try:
            self.directory = resources.enter_context(tempfile.TemporaryDirectory(prefix="book-lean-server-"))
            lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
            self._stderr_path = Path(self.directory) / "server.stderr"
            with self._stderr_path.open("wb") as err_out:
                self.process = subprocess.Popen(
                    [lake, "env", "lean", "--server"],
                    cwd=self.project_dir,
                    stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,
                    stderr=err_out,
                )
            self.resources.callback(_safe_close, self.process.stdin)
            self.resources.callback(_safe_close, self.process.stdout)
            self.resources.callback(stop_process, self.process)
            self.messages = queue.Queue()
            self.request_id = 0
            self.documents = {}
            self.version = 0
            self.stamp = library_stamp(self.project, root=self.root) if stamp is None else stamp
            threading.Thread(target=self._read, daemon=True).start()
            try:
                self._request(
                    "initialize",
                    {
                        "processId": os.getpid(),
                        "rootUri": self.project_dir.as_uri(),
                        "capabilities": {"textDocument": {"publishDiagnostics": {"versionSupport": True}}},
                    },
                )
                self._send("initialized", {})
            except (OSError, RuntimeError) as error:
                detail = self._stderr_tail()
                raise RuntimeError(f"Lean server startup failed{detail}") from error
            ready = True
        finally:
            if not ready:
                self.resources.close()

    def _stderr_tail(self) -> str:
        err_path = getattr(self, "_stderr_path", None)
        if err_path is None:
            return ""
        with contextlib.suppress(OSError):
            err_text = err_path.read_text(errors="replace").strip()
            if err_text:
                return f": {err_text}"
        return ""

    def _read(self):
        try:
            while True:
                headers = {}
                while True:
                    line = self.process.stdout.readline()
                    if not line:
                        raise EOFError("Lean language server exited")
                    if line == b"\r\n":
                        break
                    key, value = line.decode().split(":", 1)
                    headers[key.lower()] = value.strip()
                self.messages.put(json.loads(read_exact(self.process.stdout, int(headers["content-length"]))))
        except (OSError, EOFError, ValueError, KeyError) as error:
            self.messages.put({"transport_error": error})

    def _write(self, message):
        data = json.dumps(message, ensure_ascii=False).encode()
        self.process.stdin.write(f"Content-Length: {len(data)}\r\n\r\n".encode() + data)
        self.process.stdin.flush()

    def _send(self, method, params, request_id=None):
        message = {"jsonrpc": "2.0", "method": method, "params": params}
        if request_id is not None:
            message["id"] = request_id
        self._write(message)

    def _request(self, method, params, *, uri=None, version=None, timeout=600):
        self.request_id += 1
        request_id = self.request_id
        self._send(method, params, request_id)
        diagnostics = []
        deadline = time.monotonic() + timeout
        while True:
            message = self.messages.get(timeout=max(0, deadline - time.monotonic()))
            if "transport_error" in message:
                raise RuntimeError("Lean server transport failed") from message["transport_error"]
            if "method" in message and "id" in message:
                # Server requests have an independent ID space; they are not
                # responses to our waitForDiagnostics request.
                method = message["method"]
                if method == "workspace/configuration":
                    result = [None] * len(message.get("params", {}).get("items", []))
                elif method in {
                    "client/registerCapability",
                    "workspace/inlayHint/refresh",
                    "workspace/semanticTokens/refresh",
                    "window/workDoneProgress/create",
                }:
                    result = None
                else:
                    self._write(
                        {
                            "jsonrpc": "2.0",
                            "id": message["id"],
                            "error": {"code": -32601, "message": "Unsupported client method"},
                        }
                    )
                    continue
                self._write({"jsonrpc": "2.0", "id": message["id"], "result": result})
                continue
            if message.get("method") == "textDocument/publishDiagnostics":
                notification = message["params"]
                if notification.get("uri") == uri and notification.get("version") == version:
                    if notification.get("isIncremental", False):
                        raise RuntimeError("Unexpected incremental diagnostics")
                    diagnostics = notification["diagnostics"]
            if message.get("id") == request_id and "method" not in message:
                if "error" in message:
                    raise RuntimeError(f"Lean server request failed: {message['error']}")
                return diagnostics

    def reload_dependencies(self, stamp):
        for uri, _ in self.documents.values():
            self._send("textDocument/didClose", {"textDocument": {"uri": uri}})
        self.documents.clear()
        self.stamp = stamp

    def export(self, source, *, check_stamp: bool = True):
        from lean_export import parse_export_result

        if check_stamp:
            before = library_stamp(self.project, root=self.root)
            if before != self.stamp:
                self.reload_dependencies(before)
        else:
            before = self.stamp
        self.version += 1
        version = self.version
        imports = "\n".join(line for line in source.splitlines() if line.startswith("import "))
        key = hashlib.sha256(imports.encode()).hexdigest()[:16]
        try:
            if key not in self.documents:
                if len(self.documents) >= 4:
                    old = next(iter(self.documents))
                    uri, _ = self.documents.pop(old)
                    self._send("textDocument/didClose", {"textDocument": {"uri": uri}})
                path = Path(self.directory) / (key + ".lean")
                path.write_text("")
                uri = path.as_uri()
                self._send(
                    "textDocument/didOpen",
                    {
                        "textDocument": {
                            "uri": uri,
                            "languageId": "lean4",
                            "version": version,
                            "text": source,
                        },
                        "dependencyBuildMode": "never",
                    },
                )
            else:
                uri, _ = self.documents[key]
                self._send(
                    "textDocument/didChange",
                    {
                        "textDocument": {"uri": uri, "version": version},
                        "contentChanges": [{"text": source}],
                    },
                )
            self.documents[key] = (uri, version)
            diagnostics = self._request(
                "textDocument/waitForDiagnostics", {"uri": uri, "version": version}, uri=uri, version=version
            )
        except (OSError, RuntimeError) as error:
            if isinstance(error, BuildChangedError):
                raise
            proc = getattr(self, "process", None)
            rc = proc.poll() if proc is not None else None
            raise RuntimeError(f"Lean server export failed (rc={rc}){self._stderr_tail()}") from error
        if check_stamp:
            after = library_stamp(self.project, root=self.root)
            if after != before:
                self.reload_dependencies(after)
                raise BuildChangedError("Lean build changed during export; discard this evidence")
        output = []
        failed = False
        for diagnostic in diagnostics:
            severity = diagnostic.get("severity", 1)
            message = diagnostic["message"]
            if severity <= 2:
                output.append(("error: " if severity == 1 else "warning: ") + message)
                failed = True
            else:
                output.append(message)
        return parse_export_result(subprocess.CompletedProcess([], int(failed), "\n".join(output), ""))

    def close(self):
        if self.process.poll() is None:
            try:
                self._request("shutdown", None, timeout=5)
                self._write({"jsonrpc": "2.0", "method": "exit"})
                self.process.wait(timeout=5)
            except (OSError, RuntimeError, queue.Empty, subprocess.TimeoutExpired):
                pass  # ExitStack supplies a bounded terminate/kill fallback.
        self.resources.close()


def _default_pool_workers() -> int:
    cpu_half = max(1, (os.cpu_count() or 4) // 2)
    meminfo = Path("/proc/meminfo")
    if meminfo.exists():
        for line in meminfo.read_text().splitlines():
            if line.startswith("MemAvailable:"):
                kib = int(line.split()[1])
                gib = max(1, kib // (1024 * 1024))
                return min(cpu_half, max(1, gib // 4), 16)
    return min(cpu_half, 8)


class LeanServerPool:
    """Bounded pool of warm Lean language servers with wave-level library stamp checks."""

    def __init__(
        self,
        workers: int | None = None,
        *,
        project: str = DEFAULT_PROJECT,
        root: Path | None = None,
    ):
        self.project, self.project_dir = resolve_project(project, root=root)
        self.root = root
        if workers is None:
            env_workers = os.environ.get("BOOK_LEAN_WORKERS")
            workers = int(env_workers) if env_workers else _default_pool_workers()
        self.max_workers = max(1, workers)
        self.servers: list[LeanServer] = []
        self._lock = threading.Lock()

    def _ensure_servers(self, target: int, stamp: str) -> None:
        with self._lock:
            alive = []
            for srv in self.servers:
                if srv.process.poll() is not None:
                    srv.close()
                else:
                    if srv.stamp != stamp:
                        srv.reload_dependencies(stamp)
                    alive.append(srv)
            self.servers = alive
            need = min(self.max_workers, max(1, target)) - len(self.servers)
            if need > 0:
                with concurrent.futures.ThreadPoolExecutor(max_workers=need) as pool:
                    created = list(
                        pool.map(
                            lambda _: LeanServer(project=self.project, stamp=stamp, root=self.root),
                            range(need),
                        )
                    )
                self.servers.extend(created)

    def export_many(self, sources: list[str]) -> list[dict | ValueError]:
        if not sources:
            return []
        if len(sources) == 1 and not self.servers and self.root is None:
            try:
                daemon_result = export_if_running(sources[0], project=self.project)
            except PermissionError:
                daemon_result = None
            if daemon_result is not None:
                return [daemon_result]
        before = library_stamp(self.project, root=self.root)
        self._ensure_servers(len(sources), before)
        active = self.servers[: min(len(self.servers), len(sources))]
        idle: queue.Queue[LeanServer] = queue.Queue()
        for srv in active:
            idle.put(srv)

        def run_one(source: str) -> dict | ValueError:
            srv = idle.get()
            healthy = True
            try:
                return srv.export(source, check_stamp=False)
            except ValueError as error:
                return error
            except BaseException:
                healthy = False
                raise
            finally:
                if healthy:
                    idle.put(srv)

        with concurrent.futures.ThreadPoolExecutor(max_workers=len(active)) as executor:
            results = list(executor.map(run_one, sources))
        after = library_stamp(self.project, root=self.root)
        if after != before:
            with self._lock:
                for srv in self.servers:
                    if srv.process.poll() is None:
                        srv.reload_dependencies(after)
            raise BuildChangedError("Lean build changed during export; discard this evidence")
        return results

    def export_one(self, source: str) -> dict:
        result = self.export_many([source])[0]
        if isinstance(result, ValueError):
            raise result
        return result

    def close(self) -> None:
        with self._lock:
            servers, self.servers = self.servers, []
        if servers:
            with concurrent.futures.ThreadPoolExecutor(max_workers=len(servers)) as executor:
                list(executor.map(lambda s: s.close(), servers))


def stop_process(process):
    if process.poll() is None:
        process.terminate()
    try:
        process.wait(timeout=5)
    except subprocess.TimeoutExpired:
        process.kill()
        process.wait()


SOCKET_LISTEN_BACKLOG = 64


class _DaemonServerPool:
    """Thread-safe on-demand pool of warm LeanServer processes for one Lake project."""

    def __init__(
        self,
        workers: int | None = None,
        *,
        project: str = DEFAULT_PROJECT,
        root: Path | None = None,
        stamp_ttl: float = 0.25,
    ):
        self.project, self.project_dir = resolve_project(project, root=root)
        self.root = root
        if workers is None:
            env_workers = os.environ.get("BOOK_LEAN_WORKERS")
            workers = int(env_workers) if env_workers else _default_pool_workers()
        self.max_workers = max(1, workers)
        self.stamp_ttl = stamp_ttl
        self._cond = threading.Condition()
        self._idle: list[LeanServer] = []
        self._all: list[LeanServer] = []
        self._creating = 0
        self._closed = False
        self._stamp_lock = threading.Lock()
        self._cached_stamp = ""
        self._cached_stamp_at = 0.0

    def shared_stamp(self, *, force: bool = False) -> str:
        now = time.monotonic()
        with self._stamp_lock:
            if not force and self._cached_stamp and (now - self._cached_stamp_at) <= self.stamp_ttl:
                return self._cached_stamp
            stamp = library_stamp(self.project, root=self.root)
            self._cached_stamp = stamp
            self._cached_stamp_at = time.monotonic()
            return stamp

    def primary_lean_pid(self) -> int | None:
        with self._cond:
            for srv in self._all:
                if srv.process.poll() is None:
                    return srv.process.pid
        return None

    def _acquire(self, stamp: str) -> LeanServer:
        create_new = False
        with self._cond:
            while True:
                if self._closed:
                    raise RuntimeError("Lean export daemon is shutting down")
                while self._idle:
                    srv = self._idle.pop()
                    if srv.process.poll() is not None:
                        if srv in self._all:
                            self._all.remove(srv)
                        srv.close()
                        continue
                    if srv.stamp != stamp:
                        srv.reload_dependencies(stamp)
                    return srv
                if len(self._all) + self._creating < self.max_workers:
                    self._creating += 1
                    create_new = True
                    break
                self._cond.wait()

        assert create_new
        try:
            srv = LeanServer(project=self.project, stamp=stamp, root=self.root)
        except BaseException:
            with self._cond:
                self._creating -= 1
                self._cond.notify_all()
            raise
        with self._cond:
            self._creating -= 1
            if self._closed:
                srv.close()
                raise RuntimeError("Lean export daemon is shutting down")
            self._all.append(srv)
            return srv

    def _release(self, srv: LeanServer, *, healthy: bool) -> None:
        to_close: LeanServer | None = None
        with self._cond:
            if not healthy or self._closed or srv.process.poll() is not None:
                if srv in self._all:
                    self._all.remove(srv)
                to_close = srv
            else:
                self._idle.append(srv)
            self._cond.notify_all()
        if to_close is not None:
            to_close.close()

    def export(self, source: str) -> dict:
        before = self.shared_stamp()
        srv = self._acquire(before)
        healthy = True
        try:
            result = srv.export(source, check_stamp=False)
        except (ValueError, BuildChangedError):
            raise
        except BaseException:
            healthy = False
            raise
        finally:
            self._release(srv, healthy=healthy)
        after = self.shared_stamp()
        if after != before:
            self.shared_stamp(force=True)
            raise BuildChangedError("Lean build changed during export; discard this evidence")
        return result

    def close(self) -> None:
        with self._cond:
            self._closed = True
            servers = list(self._all)
            self._all.clear()
            self._idle.clear()
            self._cond.notify_all()
        if servers:
            with concurrent.futures.ThreadPoolExecutor(max_workers=len(servers)) as executor:
                list(executor.map(lambda s: s.close(), servers))


class _DaemonProjectRegistry:
    """Lazily maintains one _DaemonServerPool per validated in-repo Lake project."""

    def __init__(self, workers: int | None = None, *, root: Path | None = None, stamp_ttl: float = 0.25):
        if workers is None:
            env_workers = os.environ.get("BOOK_LEAN_WORKERS")
            workers = int(env_workers) if env_workers else _default_pool_workers()
        self.max_workers = max(1, workers)
        self.root = root
        self.stamp_ttl = stamp_ttl
        self._lock = threading.Lock()
        self._pools: dict[str, _DaemonServerPool] = {}
        self._closed = False

    def pool_for(self, project: str = DEFAULT_PROJECT) -> _DaemonServerPool:
        canonical, _ = resolve_project(project, root=self.root)
        with self._lock:
            if self._closed:
                raise RuntimeError("Lean export daemon is shutting down")
            pool = self._pools.get(canonical)
            if pool is None:
                pool = _DaemonServerPool(
                    self.max_workers,
                    project=canonical,
                    root=self.root,
                    stamp_ttl=self.stamp_ttl,
                )
                self._pools[canonical] = pool
            return pool

    def export(self, source: str, *, project: str = DEFAULT_PROJECT) -> dict:
        return self.pool_for(project).export(source)

    def status_projects(self) -> dict[str, int | None]:
        with self._lock:
            items = list(self._pools.items())
        return {name: pool.primary_lean_pid() for name, pool in items}

    def primary_lean_pid(self, project: str = DEFAULT_PROJECT) -> int | None:
        with self._lock:
            pool = self._pools.get(project)
            fallback = next(iter(self._pools.values()), None)
        target = pool or fallback
        return target.primary_lean_pid() if target is not None else None

    def close(self) -> None:
        with self._lock:
            self._closed = True
            pools = list(self._pools.values())
            self._pools.clear()
        for pool in pools:
            pool.close()


def _connect_socket(client: socket.socket) -> None:
    for attempt in range(6):
        try:
            client.connect(str(SOCKET))
            return
        except BlockingIOError:
            if attempt == 5:
                raise
            time.sleep(0.01 * (attempt + 1))
        except OSError as err:
            if err.errno == errno.EAGAIN and attempt < 5:
                time.sleep(0.01 * (attempt + 1))
                continue
            raise


def request(value):
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as client:
        client.settimeout(600)
        _connect_socket(client)
        with client.makefile("rwb") as stream:
            send_frame(stream, value)
            response = receive_frame(stream)
    if "error" in response:
        exception = ValueError if response.get("kind") == "ValueError" else RuntimeError
        raise exception(response["error"])
    return response["result"]


def export_if_running(source, *, project: str = DEFAULT_PROJECT):
    canonical_project, _ = resolve_project(project)
    try:
        return request(
            {
                "op": "export",
                "source": source,
                "project": canonical_project,
                "implementationHash": implementation_hash(),
            }
        )
    except (FileNotFoundError, ConnectionRefusedError):
        return None


def _handle_export_connection(
    registry: _DaemonProjectRegistry, stack: contextlib.ExitStack, stream, message: dict
) -> None:
    with stack:
        try:
            if message.get("implementationHash") != IMPLEMENTATION_HASH:
                raise RuntimeError("Lean export daemon code changed; restart the daemon")
            raw_project = message.get("project", DEFAULT_PROJECT)
            result = registry.export(message["source"], project=raw_project)
        except (OSError, ValueError, RuntimeError, queue.Empty, KeyError) as error:
            with contextlib.suppress(BrokenPipeError, ConnectionResetError):
                send_frame(stream, {"error": str(error), "kind": type(error).__name__})
        else:
            with contextlib.suppress(BrokenPipeError, ConnectionResetError):
                send_frame(stream, {"result": result})


def serve():
    SOCKET.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    if SOCKET.parent.is_symlink() or SOCKET.parent.stat().st_uid != os.getuid() or SOCKET.parent.stat().st_mode & 0o077:
        raise RuntimeError("Lean export runtime directory must be private to this user")
    with open(SOCKET.with_suffix(".lock"), "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        SOCKET.unlink(missing_ok=True)
        registry = _DaemonProjectRegistry()
        executor = concurrent.futures.ThreadPoolExecutor(max_workers=max(4, registry.max_workers * 2))
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as listener:
            listener.bind(str(SOCKET))
            os.chmod(SOCKET, 0o600)
            listener.listen(SOCKET_LISTEN_BACKLOG)
            print(f"Lean export daemon listening: {SOCKET} (max_workers={registry.max_workers})", flush=True)
            try:
                while True:
                    connection, _ = listener.accept()
                    # Buffered stream close may flush again after a cancelled
                    # client disconnects. Catch that exit-time error as well as
                    # failures inside the request, preserving the warm server.
                    stack = contextlib.ExitStack()
                    stack.enter_context(contextlib.suppress(BrokenPipeError, ConnectionResetError))
                    stack.enter_context(connection)
                    stream = stack.enter_context(connection.makefile("rwb"))
                    handed_off = False
                    try:
                        try:
                            message = receive_frame(stream)
                        except (BrokenPipeError, ConnectionResetError, EOFError):
                            continue
                        op = message.get("op")
                        if op == "export":
                            handed_off = True
                            executor.submit(_handle_export_connection, registry, stack.pop_all(), stream, message)
                            continue
                        try:
                            if op == "stop":
                                executor.shutdown(wait=True)
                                send_frame(stream, {"result": "stopped"})
                                break
                            if op == "status":
                                result = {
                                    "pid": os.getpid(),
                                    "leanPid": registry.primary_lean_pid(),
                                    "projects": registry.status_projects(),
                                    "implementationHash": IMPLEMENTATION_HASH,
                                    "maxWorkers": registry.max_workers,
                                }
                            else:
                                raise ValueError("Unknown daemon operation")
                        except (OSError, ValueError, RuntimeError, queue.Empty, KeyError) as error:
                            with contextlib.suppress(BrokenPipeError, ConnectionResetError):
                                send_frame(stream, {"error": str(error), "kind": type(error).__name__})
                        else:
                            with contextlib.suppress(BrokenPipeError, ConnectionResetError):
                                send_frame(stream, {"result": result})
                    finally:
                        if not handed_off:
                            stack.close()
            finally:
                executor.shutdown(wait=True)
                registry.close()
                SOCKET.unlink(missing_ok=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=["serve", "status", "stop"])
    parser.add_argument(
        "--check-current",
        action="store_true",
        help="For status: exit non-zero if the running daemon was started from older code",
    )
    args = parser.parse_args()
    if args.operation == "serve":
        serve()
    else:
        res = request({"op": args.operation})
        print(json.dumps(res))
        if args.operation == "status" and args.check_current and res.get("implementationHash") != IMPLEMENTATION_HASH:
            raise SystemExit(1)
