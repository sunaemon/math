#!/usr/bin/env python3
"""Unix-domain-socket to loopback-TCP relay for sandboxed formalization-viewer.

Allows the viewer container to run with `--network=none` (no external network
interfaces, only private 127.0.0.1 loopback) while OpenSSH forwards a local
port to `/run-viewer/viewer.sock`.
"""

from __future__ import annotations

import argparse
import asyncio
import contextlib
import os
import signal
from pathlib import Path


async def _pipe(reader: asyncio.StreamReader, writer: asyncio.StreamWriter) -> None:
    try:
        while chunk := await reader.read(65536):
            writer.write(chunk)
            await writer.drain()
    except ConnectionError:
        pass
    finally:
        with contextlib.suppress(Exception):
            writer.close()
            await writer.wait_closed()


async def _connect_with_retry(
    host: str, port: int, attempts: int = 40
) -> tuple[asyncio.StreamReader, asyncio.StreamWriter]:
    last_err: OSError | None = None
    for _ in range(attempts):
        try:
            return await asyncio.open_connection(host, port)
        except OSError as exc:
            last_err = exc
            await asyncio.sleep(0.25)
    assert last_err is not None
    raise last_err


async def _run(sock_path: Path, host: str, port: int) -> None:
    sock_path.unlink(missing_ok=True)

    async def handle_client(client_r: asyncio.StreamReader, client_w: asyncio.StreamWriter) -> None:
        try:
            upstream_r, upstream_w = await _connect_with_retry(host, port)
        except OSError:
            client_w.close()
            with contextlib.suppress(Exception):
                await client_w.wait_closed()
            return
        await asyncio.gather(_pipe(client_r, upstream_w), _pipe(upstream_r, client_w))

    server = await asyncio.start_unix_server(handle_client, path=str(sock_path))
    os.chmod(sock_path, 0o600)
    stop_event = asyncio.Event()
    loop = asyncio.get_running_loop()
    for sig in (signal.SIGINT, signal.SIGTERM):
        with contextlib.suppress(NotImplementedError):
            loop.add_signal_handler(sig, stop_event.set)
    try:
        await stop_event.wait()
    finally:
        server.close()
        await server.wait_closed()
        sock_path.unlink(missing_ok=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--socket", required=True, type=Path)
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", required=True, type=int)
    args = parser.parse_args()
    asyncio.run(_run(args.socket, args.host, args.port))


if __name__ == "__main__":
    main()
