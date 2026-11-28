#!/usr/bin/env bash
set -euo pipefail
make formalization-viewer BOOKLINK_OPEN_BROWSER=0 BOOKLINK_PROJECT=polish-space-ja BOOKLINK_VIEWER_PORT=18766 ESBUILD=/viewer-proxy/esbuild.sh &
viewer=$!
mise exec -- python tools/remote-sandbox/unix_tcp_bridge.py --socket /run-viewer/viewer-18766.sock --host 127.0.0.1 --port 18766 &
relay=$!
trap 'kill "$viewer" "$relay" 2>/dev/null || true' EXIT
trap 'exit 0' TERM INT
wait -n "$viewer" "$relay"
