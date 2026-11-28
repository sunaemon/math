#!/usr/bin/env bash
# Run on the Linux host that already has the remote build sandbox.
set -euo pipefail
umask 077

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
workspace="$(cd "$script_dir/../../.." && pwd)"
sandbox="$(dirname "$workspace")"
case "$workspace" in
"$HOME"/.cache/math-remote-sandbox/*/workspace) ;;
*)
  echo "Run this script from the synced remote build workspace on the Tailscale host." >&2
  exit 2
  ;;
esac

setup="$HOME/.config/math-private-viewer"
viewer=math-private-tailnet-viewer
proxy=math-private-tailnet-proxy
image="math-remote-sandbox:$(sha256sum "$workspace/tools/remote-sandbox/Dockerfile" | cut -c1-12)"
runtime=/sandbox-home/.local/share/mise/installs/node/26/bin/node
viewer_socket="$sandbox/run/viewer-18766.sock"

docker image inspect "$image" >/dev/null
if [[ ! -x "$sandbox/home${runtime#/sandbox-home}" || ! -d "$sandbox/run" ]]; then
  echo "Provision the remote viewer and its Node runtime with the existing remote sandbox first." >&2
  exit 2
fi

update_proxy_only=false
if [[ "${1:-}" == "--update-proxy" ]]; then
  update_proxy_only=true
  shift
fi

if [[ "$update_proxy_only" != true ]]; then
  for name in "$viewer" "$proxy"; do
    if docker container inspect "$name" >/dev/null 2>&1; then
      echo "Container $name already exists. Pass --update-proxy to refresh proxy config/code, or use docker restart." >&2
      exit 2
    fi
  done
fi

config="$(mktemp)"
trap 'rm -f "$config"' EXIT
PREFERRED_VIEWER_HOST="${PREFERRED_VIEWER_HOST:-}" PREFERRED_VIEWER_PORT="${PREFERRED_VIEWER_PORT:-8765}" \
  tailscale status --json | python3 -c '
import json, os, sys
status = json.load(sys.stdin)
if status["BackendState"] != "Running" or not status["Self"]["DNSName"]:
    raise SystemExit("Tailscale must be connected with a MagicDNS name")
node = status["Self"]
uid = node["UserID"]
login = status["User"][str(uid)]["LoginName"]
pref_host = os.environ.get("PREFERRED_VIEWER_HOST", "").strip().rstrip(".")
pref_port = int(os.environ.get("PREFERRED_VIEWER_PORT", "8765"))
if not pref_host:
    for peer in (status.get("Peer") or {}).values():
        if peer.get("UserID") == uid and (peer.get("HostName") or "").lower() in ("sophia", "sophie"):
            dns_name = (peer.get("DNSName") or "").rstrip(".")
            if dns_name:
                pref_host = dns_name
                break
out = {"hostname": node["DNSName"].rstrip("."), "login": login}
if pref_host and pref_host != "none":
    out["preferredUpstream"] = {"hostname": pref_host, "port": pref_port}
print(json.dumps(out))' >"$config"

# Reuse the tailnet-only HTTPS route. Its upstream must be this host's own
# MagicDNS name on port 8765, so no Tailscale privilege is needed here.
tailscale serve status --json | python3 -c '
import json, sys
host = json.load(open(sys.argv[1]))["hostname"]
status = json.load(sys.stdin)
key = f"{host}:443"
handler = (status.get("Web") or {}).get(key, {}).get("Handlers", {}).get("/", {})
allowed = {f"http://{host}:8765", f"http://{host}:8765/"}
if handler.get("Proxy") not in allowed or (status.get("AllowFunnel") or {}).get(key):
    raise SystemExit(f"Configure tailnet-only Serve on {key} to proxy / to http://{host}:8765")
' "$config"

install -d -m 700 "$setup"
install -m 600 "$config" "$setup/config.json"
install -m 600 "$script_dir/proxy.mjs" "$setup/"
install -m 700 "$script_dir/viewer.sh" "$script_dir/esbuild.sh" "$setup/"

if [[ "$update_proxy_only" == true ]]; then
  docker restart "$proxy" >/dev/null
  hostname="$(python3 -c 'import json, sys; print(json.load(sys.stdin)["hostname"])' <"$config")"
  printf 'Updated tailnet proxy: https://%s/\n' "$hostname"
  exit 0
fi

uid_gid="$(id -u):$(id -g)"
docker run -di --name "$viewer" --restart unless-stopped --init --user "$uid_gid" \
  --cap-drop=ALL --security-opt=no-new-privileges --pids-limit=4096 --network=none \
  --tmpfs /tmp:rw,exec,nosuid,nodev,size=4g \
  -v "$workspace:/workspace:rw" -v "$sandbox/home:/sandbox-home:rw" \
  -v "$sandbox/run:/run-viewer:rw" -v "$setup:/viewer-proxy:ro" \
  -w /workspace -e HOME=/sandbox-home -e USER=sandbox -e IN_REMOTE_SANDBOX=1 \
  -e GIT_CONFIG_NOSYSTEM=1 -e MISE_TRUSTED_CONFIG_PATHS=/workspace \
  -e PATH=/sandbox-home/.local/bin:/sandbox-home/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin \
  "$image" bash /viewer-proxy/viewer.sh

ready=false
for ((attempt = 0; attempt < 60; attempt++)); do
  if curl -qfsSI --max-time 2 --unix-socket "$viewer_socket" http://127.0.0.1/polish-space-ja/ >/dev/null 2>&1; then
    ready=true
    break
  fi
  sleep 1
done
if [[ "$ready" != true ]]; then
  echo "Viewer did not become ready. Check docker logs $viewer." >&2
  exit 1
fi

docker run -d --name "$proxy" --restart unless-stopped --init --user "$uid_gid" \
  --cap-drop=ALL --security-opt=no-new-privileges --read-only --network=host --pids-limit=100 \
  -v "$sandbox/run:/run-viewer:ro" -v "$sandbox/home:/sandbox-home:ro" -v "$setup:/viewer-proxy:ro" \
  "$image" "$runtime" /viewer-proxy/proxy.mjs
hostname="$(python3 -c 'import json, sys; print(json.load(sys.stdin)["hostname"])' <"$config")"
printf 'Book viewer: https://%s/polish-space-ja/?v=1&pdfMode=chapter\n' "$hostname"
