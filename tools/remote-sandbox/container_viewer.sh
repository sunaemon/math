#!/usr/bin/env bash
# Runs inside the `--network=none` Docker sandbox container to launch
# formalization-viewer on private loopback 127.0.0.1:${port} and bridge it to
# `/run-viewer/viewer-${port}.sock` for OpenSSH local-socket forwarding.
set -euo pipefail

port="${1:?missing port}"
project="${2:-}"

viewer_args=(
  formalization-viewer
  "BOOKLINK_OPEN_BROWSER=0"
  "BOOKLINK_VIEWER_HOST=127.0.0.1"
  "BOOKLINK_VIEWER_PORT=${port}"
)
if [ -n "${project}" ]; then
  viewer_args+=("BOOKLINK_PROJECT=${project}")
fi

make "${viewer_args[@]}" &
viewer_pid=$!

cleanup() {
  kill "${viewer_pid}" 2>/dev/null || true
}
trap cleanup EXIT INT TERM

exec mise exec -- python tools/remote-sandbox/unix_tcp_bridge.py \
  --socket "/run-viewer/viewer-${port}.sock" \
  --host 127.0.0.1 \
  --port "${port}"
