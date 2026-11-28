#!/usr/bin/env bash
# Build the public English mount (plus legacy /polish-space-ch1/ redirect), upload it, and trigger lightweight CD.
set -euo pipefail
cd "$(dirname "$0")/.."
tag="${1:?Usage: tools/publish_pages_local.sh RELEASE_TAG [--without-hover]}"
flags=
case "${2:-}" in
"") ;;
--without-hover) flags=--skip-lsp-cache ;;
*)
  echo "Unknown option: $2" >&2
  exit 2
  ;;
esac
make chapter-pdfs BOOKS="polish-space-book"
site=build/pages-local
make dist BOOKLINK_PROJECT=polish-space BOOKLINK_DIST_DIR="$site" BOOKLINK_DIST_FLAGS="$flags"
# The canonical checkout points at the private source repo; public links use its export.
python3 - "$site" "$flags" <<'PY'
import json
import shutil
from pathlib import Path
import sys
path = Path(sys.argv[1]) / "polish-space" / "manifest.json"
data = json.loads(path.read_text())
data["repository"] = "https://github.com/sunaemon/math"
path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
if sys.argv[2] == "--skip-lsp-cache":
    shutil.rmtree(path.parent / "lsp-cache", ignore_errors=True)
PY
COPYFILE_DISABLE=1 tar -czf build/pages.tar.gz -C "$site" .
digest="$(shasum -a 256 build/pages.tar.gz | cut -d ' ' -f 1)"
gh release create "$tag" build/pages.tar.gz --repo sunaemon/math --target main \
  --title "Web viewer assets: $tag" --notes "Locally built English viewer. SHA-256: $digest" --prerelease
gh workflow run deploy-pages.yml --repo sunaemon/math \
  -f "artifact_tag=$tag" -f "sha256=$digest"
printf 'Deployment requested: %s (%s)\n' "$tag" "$digest"
