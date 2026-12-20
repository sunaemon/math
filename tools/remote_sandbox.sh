#!/usr/bin/env bash
# Execute repository builds, validations, and formalization-viewer on a remote
# SSH host strictly inside a hardened Docker container sandbox:
#   - Unprivileged host UID:GID (`--user $(id -u):$(id -g)`)
#   - `--cap-drop=ALL` and `--security-opt=no-new-privileges`
#   - Isolated container HOME and workspace under `~/.cache/math-remote-sandbox/`
#     (never mounts the remote user's $HOME, ~/.ssh, credentials, or docker.sock)
#   - `--network=none` by default for `make` and `viewer` (`setup` or explicit
#     `make --allow-network` enables outbound bridge networking only when needed)
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
SELF="$0"
DOCKERFILE_PATH="${ROOT_DIR}/tools/remote-sandbox/Dockerfile"

usage() {
  cat <<'EOF' >&2
Usage:
  tools/remote_sandbox.sh <host> setup
  tools/remote_sandbox.sh <host> make [--allow-network] [--pull-sources] [MAKE_ARGS...]
  tools/remote_sandbox.sh <host> viewer [--port PORT] [--project PROJECT]
  tools/remote_sandbox.sh <host> sync
  tools/remote_sandbox.sh <host> pull
  tools/remote_sandbox.sh <host> pull-pdfs
  tools/remote_sandbox.sh <host> pull-files <relpath>...
EOF
  exit 2
}

REMOTE_HOST="${1:-}"
[ -n "${REMOTE_HOST}" ] || usage
shift

if [[ ! "${REMOTE_HOST}" =~ ^[A-Za-z0-9._-]+$ || "${REMOTE_HOST}" == -* ]]; then
  printf "Error: invalid SSH host '%s'.\n" "${REMOTE_HOST}" >&2
  exit 2
fi

SUBCMD="${1:-}"
[ -n "${SUBCMD}" ] || usage
shift

SANDBOX_SLUG="${REMOTE_SANDBOX_NAME:-$(basename "${ROOT_DIR}")}"
if [[ ! "${SANDBOX_SLUG}" =~ ^[A-Za-z0-9._-]+$ ]]; then
  printf "Error: invalid sandbox name '%s'.\n" "${SANDBOX_SLUG}" >&2
  exit 2
fi
REMOTE_BASE=".cache/math-remote-sandbox/${SANDBOX_SLUG}"
REMOTE_WORKSPACE="${REMOTE_BASE}/workspace"

IMAGE_HASH="$(shasum -a 256 "${DOCKERFILE_PATH}" | awk '{print substr($1, 1, 12)}')"
IMAGE_TAG="math-remote-sandbox:${IMAGE_HASH}"

SSH_CTL_DIR="/tmp/math-remote-ssh-$(id -u)"
mkdir -p "${SSH_CTL_DIR}"
chmod 700 "${SSH_CTL_DIR}"
MAKE_LOCK_FILE="${SSH_CTL_DIR}/make-${SANDBOX_SLUG}.pid"
SSH_MUX_OPTS=(
  -o BatchMode=yes
  -o ControlMaster=auto
  -o "ControlPath=${SSH_CTL_DIR}/%C"
  -o ControlPersist=60s
)
RSYNC_SSH="ssh -o BatchMode=yes -o ControlMaster=auto -o ControlPath=${SSH_CTL_DIR}/%C -o ControlPersist=60s"

quote_arg() {
  printf "'%s'" "$(printf '%s' "$1" | sed "s/'/'\\\\''/g")"
}

ensure_remote_dirs() {
  {
    printf 'set -euo pipefail\nrel_base=%s\n' "$(quote_arg "${REMOTE_BASE}")"
    cat <<'EOF'
base="$HOME/$rel_base"
mkdir -p -m 700 "$base" "$base/workspace" "$base/home" "$base/run"
EOF
  } | ssh "${SSH_MUX_OPTS[@]}" "${REMOTE_HOST}" bash
}

RSYNC_EXCLUDES=(
  --exclude='/.local.mk'
  --exclude='.git/hooks/'
  --exclude='.git/worktrees/'
  --exclude='.DS_Store'
  --exclude='.claude/worktrees/'
  --exclude='.*_cache/'
  --exclude='/output/'
  --exclude='build/'
  --exclude='dist/'
  --exclude='dist-newstyle/'
  --exclude='.lake/'
  --exclude='.texlive/'
  --exclude='/tools/formalization-viewer/server/node_modules/'
  --exclude='.ghc.environment.*'
  --exclude='__pycache__/'
  --exclude='*.pyc'
)

sync_to_remote() {
  if [ ! -d "${ROOT_DIR}/.git" ]; then
    echo "Error: remote_sandbox.sh requires a checkout with a .git directory (not a linked worktree file)." >&2
    exit 2
  fi
  ensure_remote_dirs
  local synced_changes
  synced_changes="$(rsync -azi --delete -e "${RSYNC_SSH}" "${RSYNC_EXCLUDES[@]}" "${ROOT_DIR}/" "${REMOTE_HOST}:${REMOTE_WORKSPACE}/")"
  if printf '%s\n' "${synced_changes}" | grep -q '\.lean$'; then
    {
      printf 'set -euo pipefail\nrel_ws=%s\n' "$(quote_arg "${REMOTE_WORKSPACE}")"
      cat <<'EOF'
rm -f "$HOME/$rel_ws"/build/booklink-filter-sourcemap*.json
EOF
    } | ssh "${SSH_MUX_OPTS[@]}" "${REMOTE_HOST}" bash
  fi

  local status_json rel_status
  for status_json in "${ROOT_DIR}"/*/l10n/translation-status.json; do
    [ -f "${status_json}" ] || continue
    rel_status="${status_json#"${ROOT_DIR}/"}"
    rsync -azc -e "${RSYNC_SSH}" "${status_json}" "${REMOTE_HOST}:${REMOTE_WORKSPACE}/${rel_status}"
  done
}

pull_sources_from_remote() {
  rsync -az -e "${RSYNC_SSH}" --exclude='/.git/' "${RSYNC_EXCLUDES[@]}" \
    "${REMOTE_HOST}:${REMOTE_WORKSPACE}/" "${ROOT_DIR}/"
}

pull_files() {
  local rel
  for rel in "$@"; do
    case "${rel}" in
    /* | *..*)
      continue
      ;;
    esac
    mkdir -p "$(dirname "${ROOT_DIR}/${rel}")"
    rsync -az -e "${RSYNC_SSH}" "${REMOTE_HOST}:${REMOTE_WORKSPACE}/${rel}" "${ROOT_DIR}/${rel}"
  done
}

pull_validation_reports() {
  mkdir -p "${ROOT_DIR}/build/validation"
  {
    printf 'set -euo pipefail\nrel_ws=%s\n' "$(quote_arg "${REMOTE_WORKSPACE}")"
    cat <<'EOF'
cd "$HOME/$rel_ws"
files=()
if [ -d build/validation ]; then
  while IFS= read -r f; do
    [ -n "$f" ] && files+=("$f")
  done < <(find build/validation -mindepth 2 -maxdepth 2 -name report.json -mmin -60 2>/dev/null)
fi
if [ "${#files[@]}" -gt 0 ]; then
  tar -czf - "${files[@]}"
else
  tar -czf - -T /dev/null
fi
EOF
  } | ssh "${SSH_MUX_OPTS[@]}" "${REMOTE_HOST}" bash | tar -xzf - -C "${ROOT_DIR}"
}

pull_l10n_from_remote() {
  local manifest book_dir rel_book
  for manifest in "${ROOT_DIR}"/*/manifest.json; do
    [ -f "${manifest}" ] || continue
    book_dir="$(dirname "${manifest}")"
    [ -d "${book_dir}/src" ] || continue
    rel_book="$(basename "${book_dir}")"
    if [ -d "${book_dir}/l10n" ]; then
      rsync -az -e "${RSYNC_SSH}" "${REMOTE_HOST}:${REMOTE_WORKSPACE}/${rel_book}/l10n/" "${book_dir}/l10n/"
      if [ -f "${book_dir}/l10n/translation-status.json" ]; then
        rsync -azc -e "${RSYNC_SSH}" \
          "${REMOTE_HOST}:${REMOTE_WORKSPACE}/${rel_book}/l10n/translation-status.json" \
          "${book_dir}/l10n/translation-status.json"
      fi
      rsync -az --delete -e "${RSYNC_SSH}" "${REMOTE_HOST}:${REMOTE_WORKSPACE}/${rel_book}/src/" "${book_dir}/src/"
    fi
  done
}

pull_from_remote() {
  pull_validation_reports
  pull_l10n_from_remote
}

pull_debug_pdfs() {
  local manifest book_dir rel_book
  for manifest in "${ROOT_DIR}"/*/manifest.json; do
    [ -f "${manifest}" ] || continue
    book_dir="$(dirname "${manifest}")"
    [ -d "${book_dir}/src" ] || continue
    rel_book="$(basename "${book_dir}")"
    mkdir -p "${book_dir}/build"
    rsync -az -e "${RSYNC_SSH}" \
      --include='*-debug.pdf' \
      --include='*-sourcemap.json' \
      --exclude='*' \
      "${REMOTE_HOST}:${REMOTE_WORKSPACE}/${rel_book}/build/" "${book_dir}/build/"
  done
}

ensure_remote_image() {
  {
    printf 'set -euo pipefail\n'
    printf 'rel_ws=%s\n' "$(quote_arg "${REMOTE_WORKSPACE}")"
    printf 'img=%s\n' "$(quote_arg "${IMAGE_TAG}")"
    cat <<'EOF'
ws="$HOME/$rel_ws"
if ! docker image inspect "$img" >/dev/null 2>&1; then
  docker build -t "$img" -f "$ws/tools/remote-sandbox/Dockerfile" "$ws/tools/remote-sandbox"
fi
EOF
  } | ssh "${SSH_MUX_OPTS[@]}" "${REMOTE_HOST}" bash
}

run_in_sandbox() {
  local network_mode="$1"
  local inner_script="$2"
  {
    printf 'set -euo pipefail\n'
    printf 'rel_base=%s\n' "$(quote_arg "${REMOTE_BASE}")"
    printf 'img=%s\n' "$(quote_arg "${IMAGE_TAG}")"
    printf 'net=%s\n' "$(quote_arg "${network_mode}")"
    printf 'workers=%s\n' "$(quote_arg "${BOOK_LEAN_WORKERS:-}")"
    cat <<'EOF'
base="$HOME/$rel_base"
if ! docker image inspect "$img" >/dev/null 2>&1; then
  docker build -t "$img" -f "$base/workspace/tools/remote-sandbox/Dockerfile" "$base/workspace/tools/remote-sandbox"
fi
uid="$(id -u)"
gid="$(id -g)"
extra_env=()
if [ -n "$workers" ]; then
  extra_env+=(-e "BOOK_LEAN_WORKERS=$workers")
fi
docker run --rm -i --init \
  --user "${uid}:${gid}" \
  --cap-drop=ALL \
  --security-opt=no-new-privileges \
  --pids-limit=4096 \
  --network="$net" \
  --tmpfs /tmp:rw,exec,nosuid,nodev,size=4g \
  -v "$base/workspace:/workspace:rw" \
  -v "$base/home:/sandbox-home:rw" \
  -w /workspace \
  -e HOME=/sandbox-home \
  -e USER=sandbox \
  -e IN_REMOTE_SANDBOX=1 \
  -e GIT_CONFIG_NOSYSTEM=1 \
  -e MISE_TRUSTED_CONFIG_PATHS=/workspace \
  -e PATH="/sandbox-home/.local/bin:/sandbox-home/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin" \
  "${extra_env[@]}" \
  "$img" \
  bash -se <<'SANDBOX_EOF'
EOF
    printf '%s\nSANDBOX_EOF\n' "${inner_script}"
  } | ssh "${SSH_MUX_OPTS[@]}" "${REMOTE_HOST}" bash
}

run_setup() {
  sync_to_remote
  local script
  script="$(
    cat <<'EOF'
set -euo pipefail
./setup.sh --run
./setup.sh --doctor
make lean
make build/book-filter viewer-build viewer-node-types
EOF
  )"
  run_in_sandbox "bridge" "${script}"
}

run_make() {
  local network_mode="none"
  local pull_sources=0
  while [ $# -gt 0 ]; do
    case "$1" in
    --allow-network)
      network_mode="bridge"
      shift
      ;;
    --pull-sources)
      pull_sources=1
      shift
      ;;
    *)
      break
      ;;
    esac
  done
  printf '%s\n' "$$" >"${MAKE_LOCK_FILE}"
  cleanup_make_lock() {
    rm -f "${MAKE_LOCK_FILE}"
  }
  trap cleanup_make_lock EXIT INT TERM
  sync_to_remote
  local quoted_args=""
  local pull_l10n=0
  local has_jobs=0
  case " ${MAKEFLAGS:-} " in
  *" -j"* | *" --jobs"*)
    has_jobs=1
    ;;
  esac
  local arg
  for arg in "$@"; do
    case "${arg}" in
    translation-ja-*)
      pull_l10n=1
      has_jobs=1
      ;;
    validate-* | lint | lint-fix | format | test*)
      has_jobs=1
      ;;
    -j* | --jobs*)
      has_jobs=1
      ;;
    esac
    quoted_args="${quoted_args} $(quote_arg "${arg}")"
  done
  local inner_cmd="set -euo pipefail; exec make${quoted_args}"
  if [ "${has_jobs}" -eq 0 ]; then
    inner_cmd="set -euo pipefail; jobs=\$(nproc 2>/dev/null || echo 4); if [ \"\$jobs\" -gt 8 ]; then jobs=8; fi; if [ \"\$jobs\" -lt 1 ]; then jobs=1; fi; exec make -j\"\$jobs\"${quoted_args}"
  fi
  local status=0
  run_in_sandbox "${network_mode}" "${inner_cmd}" || status=$?
  pull_validation_reports
  if [ "${pull_l10n}" -eq 1 ] && [ "${status}" -eq 0 ]; then
    pull_l10n_from_remote
  fi
  if [ "${pull_sources}" -eq 1 ] && [ "${status}" -eq 0 ]; then
    pull_sources_from_remote
  fi
  sleep 0.5
  rm -f "${MAKE_LOCK_FILE}"
  trap - EXIT INT TERM
  return "${status}"
}

start_live_sync() {
  WATCH_PID=""
  if command -v mise >/dev/null 2>&1 && mise exec -- watchexec --version >/dev/null 2>&1; then
    mise exec -- watchexec \
      --postpone \
      --debounce 300ms \
      --stop-timeout 0s \
      --quiet \
      --ignore '.local.mk' \
      --ignore '.git/**' \
      --ignore 'output/**' \
      --ignore '**/build/**' \
      --ignore '**/.lake/**' \
      --ignore '.texlive/**' \
      -- "${SELF}" "${REMOTE_HOST}" sync &
    WATCH_PID=$!
  elif command -v fswatch >/dev/null 2>&1; then
    (
      fswatch -o \
        --exclude='/\.local\.mk$' \
        --exclude='\.git' \
        --exclude='/output/' \
        --exclude='/build/' \
        --exclude='\.lake/' \
        --exclude='\.texlive/' \
        "${ROOT_DIR}" | while read -r _; do
        sync_to_remote || true
      done
    ) &
    WATCH_PID=$!
  fi
}

pick_free_local_port() {
  python3 - "$1" <<'EOF'
import socket, sys

preferred = int(sys.argv[1])

def port_in_use(port: int) -> bool:
    for family, addr in ((socket.AF_INET, "127.0.0.1"), (socket.AF_INET6, "::1")):
        try:
            with socket.socket(family, socket.SOCK_STREAM) as probe:
                probe.settimeout(0.1)
                if probe.connect_ex((addr, port)) == 0:
                    return True
        except OSError:
            pass
    return False

def try_bind(port: int):
    if port > 0 and port_in_use(port):
        return None
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        try:
            s.bind(("127.0.0.1", port))
            return s.getsockname()[1]
        except OSError:
            return None

chosen = try_bind(preferred) if preferred > 0 else None
if chosen is None:
    chosen = try_bind(0)
if chosen is None:
    raise SystemExit("Error: unable to allocate a local port on 127.0.0.1")
print(chosen)
EOF
}

run_viewer() {
  local preferred_port="${BOOKLINK_VIEWER_PORT:-8765}"
  local project="${BOOKLINK_PROJECT:-}"
  while [ $# -gt 0 ]; do
    case "$1" in
    --port)
      preferred_port="${2:-}"
      shift 2
      ;;
    --project)
      project="${2:-}"
      shift 2
      ;;
    *)
      usage
      ;;
    esac
  done
  if [[ ! "${preferred_port}" =~ ^[0-9]+$ ]]; then
    printf "Error: invalid viewer port '%s'.\n" "${preferred_port}" >&2
    exit 2
  fi
  if [[ -n "${project}" && ! "${project}" =~ ^[A-Za-z0-9._-]+$ ]]; then
    printf "Error: invalid viewer project '%s'.\n" "${project}" >&2
    exit 2
  fi

  local port
  port="$(pick_free_local_port "${preferred_port}")"

  sync_to_remote
  ensure_remote_image

  local remote_home
  remote_home="$(
    ssh "${SSH_MUX_OPTS[@]}" "${REMOTE_HOST}" bash <<'EOF'
printf '%s' "$HOME"
EOF
  )"
  local remote_sock="${remote_home}/${REMOTE_BASE}/run/viewer-${port}.sock"

  WATCH_PID=""
  OPEN_PID=""
  start_live_sync
  cleanup_viewer() {
    if [ -n "${OPEN_PID}" ]; then
      kill "${OPEN_PID}" 2>/dev/null || true
    fi
    if [ -n "${WATCH_PID}" ]; then
      kill "${WATCH_PID}" 2>/dev/null || true
    fi
  }
  trap cleanup_viewer EXIT INT TERM

  if [ "${BOOKLINK_OPEN_BROWSER:-1}" != "0" ]; then
    (
      for _ in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do
        if python3 -c "import socket; s = socket.create_connection(('127.0.0.1', ${port}), timeout=0.3); s.close()" 2>/dev/null; then
          python3 -m webbrowser "http://127.0.0.1:${port}/" >/dev/null 2>&1 || true
          break
        fi
        sleep 0.5
      done
    ) &
    OPEN_PID=$!
  fi

  echo "Forwarding http://127.0.0.1:${port}/ -> ${REMOTE_HOST} Docker sandbox (--network=none)"
  local remote_cmd
  remote_cmd="set -euo pipefail; base=\"\$HOME/${REMOTE_BASE}\"; rm -f \"\$base/run/viewer-${port}.sock\"; exec docker run --rm -it --init --user \"\$(id -u):\$(id -g)\" --cap-drop=ALL --security-opt=no-new-privileges --pids-limit=4096 --network=none --tmpfs /tmp:rw,exec,nosuid,nodev,size=4g -v \"\$base/workspace:/workspace:rw\" -v \"\$base/home:/sandbox-home:rw\" -v \"\$base/run:/run-viewer:rw\" -w /workspace -e HOME=/sandbox-home -e USER=sandbox -e IN_REMOTE_SANDBOX=1 -e GIT_CONFIG_NOSYSTEM=1 -e MISE_TRUSTED_CONFIG_PATHS=/workspace -e PATH=/sandbox-home/.local/bin:/sandbox-home/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin ${IMAGE_TAG} bash /workspace/tools/remote-sandbox/container_viewer.sh ${port} \"${project}\""
  ssh -t \
    -o ControlMaster=no \
    -o ControlPath=none \
    -o ExitOnForwardFailure=yes \
    -o StreamLocalBindUnlink=yes \
    -L "127.0.0.1:${port}:${remote_sock}" \
    "${REMOTE_HOST}" \
    "bash -c $(quote_arg "${remote_cmd}")"
}

case "${SUBCMD}" in
setup)
  run_setup "$@"
  ;;
make)
  run_make "$@"
  ;;
viewer)
  run_viewer "$@"
  ;;
sync)
  if [ -f "${MAKE_LOCK_FILE}" ]; then
    lock_pid="$(cat "${MAKE_LOCK_FILE}" 2>/dev/null || true)"
    if [ -n "${lock_pid}" ] && kill -0 "${lock_pid}" 2>/dev/null; then
      exit 0
    fi
  fi
  sync_to_remote
  ;;
pull)
  pull_from_remote
  ;;
pull-pdfs)
  pull_debug_pdfs
  ;;
pull-files)
  pull_files "$@"
  ;;
*)
  usage
  ;;
esac
