#!/usr/bin/env python3
"""Compare the formal dependency graph with PM-MATS citations and scripts/lean_refs.py (CL-010).

Usage: python3 Research/Dependencies/compare_dependencies.py

Reads Research/Dependencies/formal-dependencies.csv (from FormalDeps.lean) and the
ledger's deps_pm column, which records PM-MATS's list of propositions each printed
demonstration cites. Writes dependency-comparison.csv and prints a summary.
The PM-MATS list is a secondary index of the printed citations, not a transcription
of the page; see CL-012.
"""
import csv
import importlib.util
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
LEFT_OUT = {"∗1·01", "∗1·1", "∗1·11", "∗2·33", "∗3·01", "∗3·02", "∗4·01", "∗4·02", "∗4·34"}


def pm(ref):
    return ref.replace("*", "∗").replace(".", "·")


def main():
    spec = importlib.util.spec_from_file_location("lean_refs", ROOT / "scripts" / "lean_refs.py")
    lean_refs = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lean_refs)
    bodies, rules = lean_refs.load(ROOT / "Solution.lean")

    printed = {}
    with open(ROOT / "ledger" / "ledger-m1.csv", encoding="utf-8-sig", newline="") as stream:
        for row in csv.DictReader(stream):
            if row["kind"] == "theorem":
                printed[row["lean_name"]] = {pm(d) for d in row["deps_pm"].split()} - LEFT_OUT

    rows, textual = [], []
    with open(HERE / "formal-dependencies.csv", encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            name = row["lean_name"]
            direct = set(row["direct_refs"].split())
            expanded = set(row["expanded_refs"].split()) - {"subst"}
            numbered_direct = {r for r in direct if r.startswith("∗")}
            cited = printed.get(name, set())
            scanned = lean_refs.references(name, bodies, rules)
            if scanned != expanded:
                textual.append((name, sorted(scanned - expanded), sorted(expanded - scanned)))
            rows.append({
                "lean_name": name, "pm_id": row["pm_id"],
                "pm_mats_citations": " ".join(sorted(cited)),
                "formal_direct": " ".join(sorted(direct)),
                "direct_not_cited": " ".join(sorted(numbered_direct - cited)),
                "cited_not_direct": " ".join(sorted(cited - numbered_direct)),
                "cited_not_expanded": " ".join(sorted(cited - expanded)),
                "uses_substitution": "yes" if "subst" in direct else "",
                "helpers": " ".join(sorted(r[5:] for r in direct if r.startswith("rule:"))),
            })
    with open(HERE / "dependency-comparison.csv", "w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)

    kinds = Counter()
    for r in rows:
        extra, missing, unreached = r["direct_not_cited"].split(), r["cited_not_direct"].split(), r["cited_not_expanded"].split()
        if not extra and not missing:
            kinds["same numbered citations"] += 1
        elif not missing:
            kinds["cited set used; formal proof adds steps"] += 1
        elif not unreached:
            kinds["cited set reached only through helpers"] += 1
        else:
            kinds["some citation not used at all"] += 1
    print(f"{len(rows)} theorems compared with PM-MATS citations:")
    for k, v in kinds.most_common():
        print(f"  {v:3d}  {k}")
    print("Most frequent formal steps not cited:", Counter(x for r in rows for x in r["direct_not_cited"].split()).most_common(8))
    print("Most frequent citations not used at all:", Counter(x for r in rows for x in r["cited_not_expanded"].split()).most_common(8))
    print(f"lean_refs.py (textual) disagrees with the elaborated terms for {len(textual)} theorem(s):")
    for name, extra, missing in textual:
        print(f"  {name}: textual only {extra}, elaborated only {missing}")


if __name__ == "__main__":
    main()
