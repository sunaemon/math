"""Position-independent review units. Validation never writes an approval."""

import hashlib
import json
from collections import Counter
from dataclasses import dataclass

from native import request


def digest(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def fingerprints(records):
    return {
        name: hashlib.sha256((record["signature"] + "\n" + record["body"]).encode()).hexdigest()
        for name, record in records.items()
    }


def scope_content(scope):
    # Coordinates are regenerated. Keep the exact premise text and all selectors.
    content = {k: v for k, v in scope.items() if k not in ("start", "end")}
    if "restrictions" in content:
        content["restrictions"] = [
            dict(entry, source={"text": entry["source"]["text"]}) if "source" in entry else entry
            for entry in content["restrictions"]
        ]
    return content


@dataclass
class ReviewPlan:
    candidate: dict
    matched: list[bool]
    removed: int

    @property
    def complete(self):
        return bool(self.matched) and all(self.matched) and not self.removed

    def summary(self):
        return {
            "reused": sum(self.matched),
            "pending": [i for i, ok in enumerate(self.matched) if not ok],
            "removed": self.removed,
        }


def _basis(source, key, names):
    return {
        "sourceHash": key,
        "rulesHash": source.get("rulesHash", ""),
        "leanFingerprints": {n: source["leanFingerprints"][n] for n in names if n in source["leanFingerprints"]},
    }


def plan(review, text, scopes, rows, records, rules, shared):
    """One approval per occurrence, including multiplicity in the same scope.

    The native core selects scope dependencies and compares review bases.
    Only position-independent keys enter the ledger. A stale/new occurrence
    never borrows another occurrence's approval. A deletion needs review too.
    """
    hashes = fingerprints(records)
    dependencies = {}
    for scope in scopes:
        names = request({"action": "scopeDeclarations", "scopes": [scope]})["declarations"]
        dependencies[scope["scope"]] = (digest(scope_content(scope)), set(names))
    units = []
    available = Counter(review.get("units", []))
    matched = []
    common = set(shared).intersection(records)
    for row in rows:
        active = [dependencies[s["scope"]] for s in scopes if s["start"] <= row["start"] < s["end"]]
        names = common.union(*(names for _, names in active))
        names.update(name.split("@", 1)[0] for name in list(names))
        if not names.issubset(hashes):
            raise ValueError("Missing Lean review dependencies: " + ", ".join(sorted(names - hashes.keys())))
        key = digest([text[row["start"] : row["end"]], [scope for scope, _ in active]])
        units.append(key)
        present = available[key] > 0
        if present:
            available[key] -= 1
        if not present or review.get("schemaVersion") != 2:
            matched.append(False)
            continue

        current = {"rulesHash": rules, "leanFingerprints": hashes}
        matched.append(
            request(
                {
                    "action": "reviewMatches",
                    "recorded": _basis(review, key, names),
                    "current": _basis(current, key, names),
                }
            )["matched"]
        )
    candidate = {"schemaVersion": 2, "rulesHash": rules, "leanFingerprints": hashes, "units": units}
    return ReviewPlan(candidate, matched, sum(available.values()))
