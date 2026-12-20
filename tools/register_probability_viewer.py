"""Register both editions in the existing macOS viewer's restricted build wrapper."""

import argparse
import ast
import json
import os
import plistlib
import subprocess
import tempfile
import time
from pathlib import Path
from urllib.request import ProxyHandler, build_opener

ROOT = Path(__file__).resolve().parents[1]
SERVICE = "net.tail1004.math-viewer-chapters"
EDITIONS = {
    "operational-probability": "operational-probability-book",
    "operational-probability-ja": "operational-probability-book-ja",
}


def register(source: str) -> str:
    """Only extend the literal stems dictionary; keep the existing target checks."""
    matches = [
        node
        for node in ast.parse(source).body
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "stems" for t in node.targets)
    ]
    if len(matches) != 1 or not isinstance(matches[0].value, ast.Dict):
        raise ValueError("Unrecognized viewer allowlist")
    table = matches[0].value
    current = ast.literal_eval(table)
    if any(current.get(key, stem) != stem for key, stem in EDITIONS.items()):
        raise ValueError("Conflicting viewer targets")
    lines = source.splitlines(keepends=True)
    additions = [f'    "{key}": "{stem}",\n' for key, stem in EDITIONS.items() if key not in current]
    lines[table.lineno : table.lineno] = additions
    result = "".join(lines)
    if ast.literal_eval(next(node.value for node in ast.parse(result).body if node.lineno == table.lineno)) != {
        **current,
        **EDITIONS,
    }:
        raise ValueError("Unexpected viewer wrapper format")
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the configuration without making changes")
    args = parser.parse_args()
    plist = Path.home() / "Library/LaunchAgents" / (SERVICE + ".plist")
    service = plistlib.loads(plist.read_bytes())
    if service["Label"] != SERVICE or Path(service["WorkingDirectory"]).resolve() != ROOT:
        raise SystemExit("The installed viewer does not serve this checkout")
    env = service["EnvironmentVariables"]
    port = int(env["BOOKLINK_VIEWER_PORT"])
    wrapper = Path(env["BOOKLINK_MAKE"])
    if wrapper != Path.home() / ".local/share/math-private-viewer/build-viewer-pdf" or wrapper.is_symlink():
        raise SystemExit("Unexpected build wrapper")
    original = wrapper.read_text()
    updated = register(original)
    for directory, stem in EDITIONS.items():
        manifest = json.loads((ROOT / directory / "manifest.json").read_text())
        if manifest["pdf"] != f"build/{stem}-debug.pdf" or manifest["mount"] != "/" + directory:
            raise SystemExit(f"Unexpected manifest for {directory}")
        for field in ("sourceMap", "pdf"):
            if not (ROOT / directory / manifest[field]).is_file():
                raise SystemExit(f"Missing {directory}/{manifest[field]}")
    if args.check:
        print("Ready to register" if original != updated else "Already registered", *EDITIONS)
        return
    if original != updated:
        with tempfile.NamedTemporaryFile(dir=wrapper.parent, mode="w", delete=False) as out:
            out.write(updated)
        pending = Path(out.name)
        try:
            pending.chmod(wrapper.stat().st_mode & 0o777)
            if wrapper.read_text() != original:
                raise SystemExit("Build wrapper changed during registration")
            pending.replace(wrapper)
        finally:
            pending.unlink(missing_ok=True)
    subprocess.run(["launchctl", "kickstart", "-k", f"gui/{os.getuid()}/{SERVICE}"], check=True)
    base = f"http://127.0.0.1:{port}"
    client = build_opener(ProxyHandler({}))
    for _ in range(30):
        try:
            with client.open(base + "/projects.json", timeout=2) as response:
                if EDITIONS.keys() <= {item["dir"] for item in json.load(response)}:
                    break
        except OSError:
            pass
        time.sleep(0.5)
    else:
        raise SystemExit("Viewer did not list both editions after restart")
    for directory in EDITIONS:
        url = f"{base}/{directory}/"
        with client.open(url + "manifest.json", timeout=5) as response:
            manifest = json.load(response)
        for field in ("bookManifest", "sourceMap", "pdf", "leanRootModule"):
            with client.open(url + manifest[field], timeout=5) as response:
                if not response.read(1):
                    raise SystemExit(f"Empty response for {directory}/{field}")
        print(url)


if __name__ == "__main__":
    main()
