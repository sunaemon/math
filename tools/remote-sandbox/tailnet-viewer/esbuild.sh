#!/usr/bin/env bash
set -euo pipefail
args=()
for arg; do
  if [[ "$arg" == --watch ]]; then arg=--watch=forever; fi
  args+=("$arg")
done
exec mise exec -- esbuild "${args[@]}"
