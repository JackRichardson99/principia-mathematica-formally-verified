#!/usr/bin/env python3
"""Check Section A research metadata, not the validity of Lean proofs."""
import csv
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
KINDS = {"theorem", "definition", "primitive", "primitive-rule"}
STATES = {"todo", "transcribed", "stated", "proved", "landed"}
CLAIMED = {"proved", "landed"}
CONTROLS = {"Principia.detach", "Principia.E001_printed"}
REQUIRED = {"pm_id", "chapter", "kind", "status", "lean_name", "deps_pm"}


def read_inputs(root=ROOT):
    with (root / "ledger/ledger-m1.csv").open(encoding="utf-8-sig", newline="") as handle:
        reader = csv.DictReader(handle)
        if not REQUIRED <= set(reader.fieldnames or []):
            raise ValueError("Missing required ledger columns")
        rows = list(reader)
    with (root / "comparator.json").open(encoding="utf-8") as handle:
        config = json.load(handle)
    return rows, config


def validate(rows, config):
    errors = []
    ids = [row["pm_id"] for row in rows]
    if not ids or any(not item for item in ids):
        errors.append("Missing or empty PM identifier")
    duplicates = [item for item, count in Counter(ids).items() if count > 1]
    if duplicates:
        errors.append(f"Duplicate PM identifier(s): {duplicates}")
    names = [row["lean_name"] for row in rows if row["lean_name"]]
    if len(names) != len(set(names)):
        errors.append("Duplicate ledger Lean name")
    positions = {item: index for index, item in enumerate(ids)}
    expected_theorems, expected_definitions = set(), set()
    for i, row in enumerate(rows):
        pm = row["pm_id"]
        kind, status = row["kind"], row["status"]
        if kind not in KINDS:
            errors.append(f"{pm}: unknown kind {kind!r}")
        if status not in STATES:
            errors.append(f"{pm}: unknown status {status!r}")
        for dep in row["deps_pm"].split():
            if dep not in positions:
                errors.append(f"{pm}: unknown historical dependency {dep}")
            elif positions[dep] >= i:
                errors.append(f"{pm}: historical self/forward dependency {dep}; review the source and document any exception")
        if status in CLAIMED and kind in {"theorem", "definition"}:
            if not row["lean_name"]:
                errors.append(f"{pm}: claimed {kind} lacks a Lean name")
                continue
            name = "Principia." + row["lean_name"]
            (expected_theorems if kind == "theorem" else expected_definitions).add(name)

    def targets(field):
        items = config.get(field, [])
        if not isinstance(items, list) or any(not isinstance(item, str) for item in items):
            errors.append(f"Invalid {field}: expected a list of declaration names")
            return set()
        if len(items) != len(set(items)):
            errors.append(f"Duplicate declaration in {field}")
        return set(items)

    actual_theorems = targets("theorem_names")
    actual_definitions = targets("definition_names")
    if actual_theorems & actual_definitions:
        errors.append("A comparator declaration is both theorem and definition")
    if expected_theorems & CONTROLS:
        errors.append("A comparator control is credited as a numbered theorem")
    for label, expected, actual in [
        ("theorem", expected_theorems | CONTROLS, actual_theorems),
        ("definition", expected_definitions, actual_definitions),
    ]:
        if expected - actual:
            errors.append(f"Missing {label} target(s): {sorted(expected - actual)}")
        if actual - expected:
            errors.append(f"Unaccounted {label} target(s): {sorted(actual - expected)}")
    return errors


def main():
    try:
        rows, config = read_inputs()
        errors = validate(rows, config)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        raise SystemExit(f"Ledger integrity failed: {exc}") from exc
    if errors:
        raise SystemExit("Ledger integrity failed:\n- " + "\n- ".join(errors))
    by_kind = Counter(row["kind"] for row in rows)
    proved = sum(row["kind"] == "theorem" and row["status"] in CLAIMED for row in rows)
    refs = sum(len(row["deps_pm"].split()) for row in rows)
    print(f"Metadata aligned: {len(rows)} entries, {refs} historical dependency references")
    print(f"Numbered theorem targets: {proved}/{by_kind['theorem']}; controls: {len(CONTROLS)}")
    print(f"Compared definitions: {len(config.get('definition_names', []))}")
    print("This is a metadata check only; consult the comparator run for proof evidence.")


if __name__ == "__main__":
    main()
