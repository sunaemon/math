"""Library for reading shared book build configuration and chaptered book manifests."""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

CONFIG_PATH = Path(__file__).resolve().with_name("book-build-config.json")
_FALLBACK_BUILD_CONFIG: dict[str, Any] = {
    "manifest": {"stemPattern": r"^[A-Za-z0-9][A-Za-z0-9_-]*$"},
    "pandoc": {
        "chapterDivisionFlag": "--top-level-division=chapter",
        "chapterDivisionDocumentClasses": ["ltjsbook"],
        "chapterDivisionStemSuffixes": ["-ja"],
        "boxlinks": True,
        "hyperrefBorderOptions": [
            "pdfborder={0 0 1}",
            "linkbordercolor={1 0 0}",
            "citebordercolor={1 0 0}",
            "urlbordercolor={1 0 0}",
            "filebordercolor={1 0 0}",
            "runbordercolor={1 0 0}",
            "menubordercolor={1 0 0}",
        ],
    },
}


def load_build_config(config_path: Path = CONFIG_PATH) -> dict[str, Any]:
    if not config_path.is_file():
        return _FALLBACK_BUILD_CONFIG
    return json.loads(config_path.read_text(encoding="utf-8"))


BUILD_CONFIG: dict[str, Any] = load_build_config()
STEM_PATTERN = re.compile(str(BUILD_CONFIG["manifest"]["stemPattern"]))
DOCUMENTCLASS_RE = re.compile(r"^documentclass:\s*['\"]?([A-Za-z0-9_-]+)['\"]?\s*$", re.MULTILINE)


class ManifestError(ValueError):
    """The contents of a book manifest are invalid."""


def pandoc_hyperlink_border_flags(config: dict[str, Any] = BUILD_CONFIG) -> list[str]:
    pandoc_cfg = config["pandoc"]
    flags: list[str] = []
    if pandoc_cfg.get("boxlinks"):
        flags.extend(["-V", "boxlinks=true"])
    for opt in pandoc_cfg["hyperrefBorderOptions"]:
        flags.extend(["-V", f"hyperrefoptions={opt}"])
    return flags


def needs_chapter_division_flag(stem: str, master_text: str, config: dict[str, Any] = BUILD_CONFIG) -> bool:
    pandoc_cfg = config["pandoc"]
    for suffix in pandoc_cfg.get("chapterDivisionStemSuffixes", []):
        if stem.endswith(suffix):
            return True
    classes = set(pandoc_cfg.get("chapterDivisionDocumentClasses", []))
    match = DOCUMENTCLASS_RE.search(master_text)
    return bool(match and match.group(1) in classes)


def require_string(value: Any, field: str) -> str:
    if not isinstance(value, str):
        raise ManifestError(f"{field} must be a string")
    return value


def require_string_list(value: Any, field: str) -> list[str]:
    if not isinstance(value, list) or not all(isinstance(item, str) for item in value):
        raise ManifestError(f"{field} must be a list of strings")
    return value


def read_manifest(path: Path) -> tuple[str, list[str]]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError as exc:
        raise ManifestError(f"manifest does not exist: {path}") from exc
    except json.JSONDecodeError as exc:
        raise ManifestError(f"invalid JSON in {path}: {exc}") from exc

    if not isinstance(data, dict):
        raise ManifestError("manifest root must be an object")
    source = require_string(data.get("source"), "source")
    chapters = require_string_list(data.get("chapters"), "chapters")
    return source, chapters


def book_stem(path: Path) -> str:
    """Return the shared Make-safe artifact stem, rejecting invalid names."""
    if not STEM_PATTERN.fullmatch(path.stem):
        raise ManifestError(f"book stem must match {STEM_PATTERN.pattern}: {path}")
    return path.stem


def read_book_manifest(path: Path) -> tuple[str, str, list[str]]:
    """Read an artifact-bearing book and validate its master source identity."""
    stem = book_stem(path)
    source, chapters = read_manifest(path)
    if Path(source).stem != stem:
        raise ManifestError(f"{path}: source file must be named {stem}.md, got {source}")
    return stem, source, chapters
