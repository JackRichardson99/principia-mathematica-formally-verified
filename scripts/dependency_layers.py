#!/usr/bin/env python3
"""Print the dependency layers of Section A entries (CL-127).

Usage: python3 scripts/dependency_layers.py [PM_ID ...]   e.g. 3.3 3.37

For each entry it prints three layers that the repository can compute:

  ledger   the ledger's deps_pm (filled from PM-MATS; an editorial resolution
           of the printed citations, not the printed text itself)
  direct   the numbered propositions the Lean proof in Solution.lean names,
           computed by scripts/lean_refs.py
  closure  the transitive closure of `direct` through the Lean proofs

The printed citations themselves (names such as "Transp" and bracketed
numbers) are not in any machine-readable file here; they are recorded by hand
in ledger/corrections/ with their page source.
"""
import csv
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import lean_refs  # noqa: E402


def star(dot):
    a, b = dot.lstrip("*").split(".")
    return f"∗{a}·{b}"


def key(s):
    a, b = s.lstrip("∗").split("·")
    return (int(a), b)


def main(ids):
    bodies, rules = lean_refs.load()
    memo = {}
    rows = {r["pm_id"]: r for r in csv.DictReader(open(ROOT / "ledger" / "ledger-m1.csv", encoding="utf-8"))}

    def direct(name):
        return lean_refs.references(name, bodies, rules, memo)

    def closure(name):
        seen, todo = set(), list(direct(name))
        while todo:
            s = todo.pop()
            if s in seen:
                continue
            seen.add(s)
            n = "PM_" + s.lstrip("∗").replace("·", "_")
            if n in bodies:
                todo.extend(direct(n))
        return seen

    for pm in ids:
        row = rows["*" + pm]
        name = row["lean_name"]
        print(pm)
        print("  ledger :", " ".join(star(d) for d in row["deps_pm"].split()))
        print("  direct :", " ".join(sorted(direct(name), key=key)))
        print("  closure:", " ".join(sorted(closure(name), key=key)))


if __name__ == "__main__":
    main(sys.argv[1:] or ["3.3"])
