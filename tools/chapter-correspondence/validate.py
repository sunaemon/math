"""Build and check a registered chapter's complete expression correspondence.

Reports include every formula. A successful exit requires reviewed source and
rules, current Lean evidence, complete typing, and checked operator arguments.
This command never grants or refreshes interpretation approval.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
from contextlib import ExitStack, contextmanager
from pathlib import Path

import operator_evidence as operators
from lean_export import cached_probes, parallel_exports
from lean_probe_cache import Environment, ProbeCache, atomic_json, digest, read_json

chapter = operators.chapter
CHAPTER_CACHE_SCHEMA = 2


@contextmanager
def warm_export_fallback(project: str = "polish-space"):
    """Lazily reuse a bounded pool of in-process LeanServers for uncached probes."""
    if os.environ.get("BOOK_LEAN_EXPORT_BACKEND", "auto") != "auto":
        yield
        return
    from lean_export_server import LeanServerPool

    pool = LeanServerPool(project=project)
    try:
        with parallel_exports(pool):
            yield
    finally:
        pool.close()


def coverage_result(formulas, evidence):
    """Return all gate failures and the number of individually verified formulas."""
    findings = []
    failed = set()

    def issue(index, message):
        failed.add(index)
        findings.append(f"Formula {index}: {message}")

    review = formulas.get("reviewCoverage", {})
    if review.get("pending") or review.get("removed"):
        findings.append(
            f"Interpretation review pending for {len(review['pending'])} formulas and {review['removed']} removals"
        )
    elif formulas["reviewStatus"] != "reviewed":
        findings.append("Interpretation review is stale")
    rows = formulas["formulas"]
    if not rows:
        findings.append("No source formulas")
    inventory = [row["index"] for row in rows]
    contiguous = inventory == list(range(len(rows)))
    if not contiguous:
        findings.append("Source formula indices are not contiguous")
    for row in rows:
        index = row["index"]
        if row.get("reviewStatus", formulas["reviewStatus"]) != "reviewed":
            issue(index, "interpretation pending review")
        if row["syntaxStatus"] != "parsed" or row["typeStatus"] != "typechecked":
            issue(index, "parsing or Lean typing incomplete")
        if any(part["typeStatus"] != "typechecked" for part in row.get("expressionFragments", [])):
            issue(index, "fragment typing incomplete")
        if any(variable["status"] != "resolved" for variable in row["variables"]):
            issue(index, "unresolved source variable")
    if any(scope["status"] != "matched" for scope in formulas["scopeContexts"]):
        findings.append("Unresolved proof-local scope")
    if (
        evidence["sourceHash"] != formulas["sourceHash"]
        or evidence["interpretationRulesHash"] != formulas["interpretationRulesHash"]
    ):
        findings.append("Operator evidence does not belong to this formula report")
    aligned = inventory == [row["formulaIndex"] for row in evidence["formulas"]]
    if not aligned:
        findings.append("Operator inventory omitted, duplicated, or reordered source formulas")
    for row in evidence["formulas"]:
        index = row["formulaIndex"]
        if row["unresolved"] or row["untracedOperators"]:
            issue(index, "unresolved expressions or untraced operators")
        for node in row["nodes"]:
            if (
                node.get("targetStatus") != "matched"
                or node.get("operandStatus") != "matched"
                or node.get("implicitArgumentStatus") not in {"matched", "not-required"}
                or node.get("requirementStatus") not in {"proved", "not-required"}
            ):
                issue(index, f"unchecked operator at {node['operatorStart']}")
    return findings, len(rows) - len(failed) if contiguous and aligned else 0


def coverage_findings(formulas, evidence):
    return coverage_result(formulas, evidence)[0]


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chapter", default="polish-spaces")
    parser.add_argument("--full", action="store_true", help="Execute every Lean probe without reading cached evidence")
    args = parser.parse_args()
    operators.configure(args.chapter)
    config = chapter.CONFIG
    base = chapter.ROOT / "build/validation"
    base.mkdir(parents=True, exist_ok=True)
    output = Path(tempfile.mkdtemp(prefix=f"correspondence-{config.name}-", dir=base))
    summary = {"chapter": config.name, "passed": False, "findings": [], "artifacts": {}}
    started = time.monotonic()
    resources = ExitStack()
    probe_cache = None
    reused_chapter_cache = False
    print("Correspondence report:", output / "report.json", flush=True)
    try:
        subprocess.run(["make", "build/book-filter"], cwd=chapter.ROOT, check=True)
        subprocess.run(
            ["make", "validate-lean", "LEAN_PROJECTS=" + config.project, "LEAN_MODULES=" + " ".join(config.modules)],
            cwd=chapter.ROOT,
            check=True,
        )
        cache_dir = chapter.ROOT / "build/chapter-correspondence/cache"
        environment = Environment(chapter.ROOT / config.project, cache_dir)
        imports = (*config.modules, "Lean")
        dependencies = environment.snapshot(imports)
        write_json(output / "dependencies.json", dependencies)
        summary["artifacts"]["dependencies"] = "dependencies.json"
        text = config.source.read_text()
        if not config.pilot and re.search(r"\\(?:vars|infer\w*|assume|signature)\s*\{", text):
            raise ValueError("Migrated chapter still contains legacy sort declarations")
        review_bytes = config.review.read_bytes()
        source_hash = hashlib.sha256(text.encode()).hexdigest()
        rules_hash = chapter.rules_hash()
        review_hash = hashlib.sha256(review_bytes).hexdigest()
        use_chapter_cache = not args.full and os.environ.get("VALIDATE_CACHE", "1") != "0"
        chapter_cache_key = digest(
            [
                CHAPTER_CACHE_SCHEMA,
                config.name,
                source_hash,
                config.fingerprint,
                rules_hash,
                operators.LOADED_EXTRACTOR_HASH,
                review_hash,
                dependencies["fingerprint"],
            ]
        )
        chapter_cache_dir = chapter.ROOT / "build/tool-cache/correspondence" / config.name / chapter_cache_key
        if use_chapter_cache and (chapter_cache_dir / "summary.json").is_file():
            cached_summary = read_json(chapter_cache_dir / "summary.json")
            cached_formulas = read_json(chapter_cache_dir / "formulas.json")
            cached_operators = read_json(chapter_cache_dir / "operators.json")
            cached_probe_list = read_json(chapter_cache_dir / "probes.json")
            if (
                isinstance(cached_summary, dict)
                and cached_summary.get("chapterCacheKey") == chapter_cache_key
                and isinstance(cached_formulas, dict)
                and isinstance(cached_operators, dict)
                and isinstance(cached_probe_list, list)
                and not coverage_findings(cached_formulas, cached_operators)
            ):
                shutil.copy2(chapter_cache_dir / "formulas.json", output / "formulas.json")
                shutil.copy2(chapter_cache_dir / "operators.json", output / "operators.json")
                shutil.copy2(chapter_cache_dir / "probes.json", output / "probes.json")
                distinct_keys = {
                    item["probeKey"] for item in cached_probe_list if isinstance(item, dict) and "probeKey" in item
                }
                summary.update(
                    passed=True,
                    findings=[],
                    coverage=cached_summary["coverage"],
                    reviewCoverage=cached_formulas["reviewCoverage"],
                    sourceHash=source_hash,
                    configurationHash=config.fingerprint,
                    interpretationRulesHash=rules_hash,
                    operatorExtractorHash=operators.LOADED_EXTRACTOR_HASH,
                    reviewHash=review_hash,
                    cache={
                        "reusedProbes": len(cached_probe_list),
                        "executedProbes": 0,
                        "distinctProbes": len(distinct_keys),
                        "forced": False,
                        "environmentHash": dependencies["fingerprint"],
                        "chapterCache": "hit",
                    },
                )
                summary["artifacts"].update(
                    formulas="formulas.json",
                    operators="operators.json",
                    probes="probes.json",
                )
                reused_chapter_cache = True
                print(
                    f"Dependency environment: {len(dependencies['modules'])} modules; reused verified chapter cache",
                    flush=True,
                )

        if not reused_chapter_cache:
            probe_cache = ProbeCache(cache_dir / "probes", dependencies, force=args.full)
            resources.enter_context(cached_probes(probe_cache))
            resources.enter_context(warm_export_fallback(config.project))
            print(
                f"Dependency environment: {len(dependencies['modules'])} modules; "
                + ("full probe execution" if args.full else "reuse unchanged probes"),
                flush=True,
            )
            scopes = chapter.scopes(text)
            records = chapter.evidence(chapter.source_declarations(scopes) | chapter.INTERPRETATION_DECLARATIONS)
            trusted = chapter.review_plan(json.loads(review_bytes), text, scopes, records)
            summary["reviewCoverage"] = trusted.summary()
            if not trusted.complete:
                write_json(output / "review-candidate.json", trusted.candidate)
                summary["artifacts"]["candidate"] = "review-candidate.json"
            print(
                "Checking all source expressions; interpretation review:",
                "current" if trusted.complete else "stale",
                flush=True,
            )
            formulas = chapter.report(text, scopes, records, trusted=trusted)
            write_json(output / "formulas.json", formulas)
            summary["artifacts"]["formulas"] = "formulas.json"

            def progress(done, total):
                if done % 10 == 0 or done == total:
                    print(f"Inspected operators in {done}/{total} formulas", flush=True)

            evidence = operators.inspect_chapter_report(formulas, progress, validated=True)
            write_json(output / "operators.json", evidence)
            summary["artifacts"]["operators"] = "operators.json"
            summary["findings"], complete_count = coverage_result(formulas, evidence)
            summary["coverage"] = {
                "completeFormulas": complete_count,
                "parsing": formulas["parsing"],
                "variables": formulas["variableResolution"],
                "expressions": formulas["expressionTypes"],
                "interpretationUnits": sum(
                    len(row.get("expressionFragments", [])) or 1 for row in formulas["formulas"]
                ),
                "operators": evidence["summary"],
            }
            # Recheck the live dependencies after the long Lean inspection. Never
            # combine a fresh header with evidence from a changing source tree.
            operators.assert_current_code()
            operators.validate_inventory(formulas)
            if config.review.read_bytes() != review_bytes:
                raise ValueError("Interpretation review changed during validation")
            summary.update(
                sourceHash=formulas["sourceHash"],
                configurationHash=config.fingerprint,
                interpretationRulesHash=chapter.rules_hash(),
                operatorExtractorHash=operators.LOADED_EXTRACTOR_HASH,
                reviewHash=hashlib.sha256(review_bytes).hexdigest(),
            )
            if environment.snapshot(imports)["fingerprint"] != dependencies["fingerprint"]:
                raise ValueError("Lean sources or compiled dependencies changed during validation; discard this run")
            summary["passed"] = not summary["findings"]
            if summary["passed"] and use_chapter_cache and probe_cache is not None:
                chapter_cache_dir.mkdir(parents=True, exist_ok=True)
                shutil.copy2(output / "formulas.json", chapter_cache_dir / "formulas.json")
                shutil.copy2(output / "operators.json", chapter_cache_dir / "operators.json")
                atomic_json(chapter_cache_dir / "probes.json", probe_cache.requests)
                atomic_json(
                    chapter_cache_dir / "summary.json",
                    {
                        "chapterCacheKey": chapter_cache_key,
                        "coverage": summary["coverage"],
                    },
                )
    except KeyboardInterrupt:
        summary["findings"].append("Validation interrupted; no complete evidence produced")
    except (ValueError, RuntimeError, OSError, KeyError, subprocess.CalledProcessError) as error:
        summary["findings"].append(str(error))
    finally:
        resources.close()
        if probe_cache is not None:
            summary["cache"] = probe_cache.statistics()
            write_json(output / "probes.json", probe_cache.requests)
            summary["artifacts"]["probes"] = "probes.json"
        summary["elapsedSeconds"] = round(time.monotonic() - started, 2)
        write_json(output / "report.json", summary)
        print(json.dumps(summary, ensure_ascii=False, indent=2), flush=True)
    raise SystemExit(0 if summary["passed"] else 1)


if __name__ == "__main__":
    main()
