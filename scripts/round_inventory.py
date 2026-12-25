#!/usr/bin/env python3
"""CC-145: inventories of the draft pull requests of CC-125 to CC-143, read from their commits.

Writes, in handover/cc-145:
  CHANGED-FILES.csv       every file that each pull request changes against the one below it
  THEOREMS.csv            every theorem that is new in CC-125 to CC-142, with its axioms as recorded
  HISTORICAL-CLASSES.csv  every route that has a class of CC-126
Nothing is judged here: the records of each pull request are copied, with the commit they come from.
`--check` writes nothing and fails if a file differs. The commits must have been fetched.
"""
import csv, io, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "handover" / "cc-145"
# pull request, head, the commit below it, its record of theorems, its table of classes
ROUND = [
    (191, "0a7ae8afaef1cad0b0c681e264337bbbff8962fd", "4218bf56", None, None),
    (192, "ad5fc30f52b0f3c40cc0beac605fefbc499ed37e", "dac647e7", "cc-137", None),
    (193, "af09d9c079e39c804a50840a14bc42c939bdb2fd", "63ee72f0", "cc-126", "ROUTE-CLASSES.csv"),
    (194, "8e4cf743887f933276c394516aa63b1be15f7676", "803c2970", None, None),        # the graph; the handover is a later commit
    (195, "a74fe8680866942cef2ad82b946590a359e08d3b", "63ee72f0", "cc-142", "STAR-22-ROUTES.csv"),
    (196, "da0372d9faa7e0805d0a9147eb4dad05983b2f09", "dac647e7", "cc-135", None)]


def git(*a):
    return subprocess.run(["git", "-C", str(ROOT), *a], check=True, capture_output=True, encoding="utf8").stdout


def read(commit, path):
    return list(csv.DictReader(io.StringIO(git("show", f"{commit}:{path}").lstrip("\ufeff"))))


def main():
    files, theorems, classes = [], [], []
    for pr, head, below, record, table in ROUND:
        c = head[:7]
        kind = dict(x.split("\t")[::-1] for x in git("-c", "core.quotepath=off", "diff", "--name-status", "--no-renames", below, head).splitlines())
        for line in git("-c", "core.quotepath=off", "diff", "--numstat", "--no-renames", below, head).splitlines():
            more, less, path = line.split("\t")
            files.append([f"#{pr}", c, below[:7], {"A": "new", "M": "changed", "D": "deleted"}[kind[path]], more, less, path])
        if record:
            for r in read(head, f"handover/{record}/VERIFIED-DECLARATIONS.csv"):
                theorems.append([f"#{pr}", c, r.get("assignment") or record.upper(), r["declaration"], r["file"], r["axioms"]])
        if table:
            for r in read(head, f"handover/{record}/{table}"):
                classes.append([r["number"], r["page"], r["class"], r["basis"], r["class_before"], r["emendations"], r["uncited"], r["inherits"],
                                r["lean_route"], r["lean_other_proof"], r["reason"], f"#{pr}", c])
    tables = {
        "CHANGED-FILES.csv": (["pull_request", "commit", "against", "change", "added", "removed", "path"], files),
        "THEOREMS.csv": (["pull_request", "commit", "assignment", "declaration", "file", "axioms"], theorems),
        "HISTORICAL-CLASSES.csv": (["number", "page", "class", "basis", "class_before", "emendations", "uncited", "inherits", "lean_route",
                                    "lean_other_proof", "reason", "pull_request", "commit"], classes)}
    bad = []
    for name, (head, rows) in tables.items():
        b = io.StringIO()
        w = csv.writer(b, lineterminator="\n")
        w.writerows([head, *rows])
        if "--check" not in sys.argv:
            (OUT / name).write_text(b.getvalue(), encoding="utf8")
        elif not (OUT / name).exists() or (OUT / name).read_text(encoding="utf8") != b.getvalue():
            bad.append(name)
        print(f"{name}: {len(rows)} rows")
    if bad:
        sys.exit(f"differ from the commits: {', '.join(bad)}")


if __name__ == "__main__":
    main()
