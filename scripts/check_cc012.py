#!/usr/bin/env python3
"""Compile the modules of the CC programme and compare every axiom report with
the records in handover/cc-012, cc-027, cc-044, cc-065, cc-090, cc-120, cc-116, cc-142, cc-142-rest, cc-142-audit, cc-167, star24, star25, star30, star31, star32, star33, star34, star35, star36, star37, cc-126, audit-186, fidelity-standard, cc-124, cc-135, cc-137-prefix, cc-135-2, cc-151, cc-155, cc-152-2, cc-177, cc-189 (exactly, in both directions).

Fails on an error, warning or sorry, on a theorem without a report, on a report
that differs from the record, and on `axiom`, `sorry` or `admit` in a source.
Run from the repository root after `lake build Solution`.
"""
import csv, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "Research")
OUT = os.path.join(ROOT, ".lake", "build", "lib", "lean", "Research")
RECORDS = [os.path.join(ROOT, "handover", d, "VERIFIED-DECLARATIONS.csv") for d in ("cc-012", "cc-027", "cc-044", "cc-065", "cc-090", "cc-120", "cc-116", "cc-142", "cc-142-rest", "cc-142-audit", "cc-167", "star24", "star25", "star30", "star31", "star32", "star33", "star34", "star35", "star36", "star37", "cc-126", "audit-186", "fidelity-standard", "cc-124", "cc-135", "cc-137-prefix", "cc-135-2", "cc-151", "cc-155", "cc-152-2", "cc-177", "cc-189")]


def imports(m):
    with open(os.path.join(SRC, m + ".lean"), encoding="utf8") as f:
        return ["/".join(p) for p in re.findall(r"^import Research\.(M\d)\.(\w+)", f.read(), re.M)]


def compare(record, seen):
    """Differences between the recorded and the reported axioms, in both directions."""
    bad = []
    for n, r in record.items():
        if seen.get(n) != r["axioms"]:
            bad.append(f"{n}: recorded [{r['axioms']}], found [{seen.get(n)}]")
    bad += [f"{n}: not in the record" for n in seen if n not in record]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for n, a in seen.items():
        if a != "none" and not set(a.split(", ")) <= allowed:
            bad.append(f"{n}: axiom outside propext, Classical.choice, Quot.sound")
    return bad


def main():
    record = {}
    for path in RECORDS:
        with open(path, encoding="utf8", newline="") as f:
            for r in csv.DictReader(f):
                if r["declaration"] in record:
                    print(f"{r['declaration']}: recorded twice")
                    return 1
                record[r["declaration"]] = r
    mods = sorted({r["file"][len("Research/"):-5] for r in record.values()})
    level = {}

    def depth(m):
        if m not in level:
            level[m] = 1 + max([depth(d) for d in imports(m)], default=0)
        return level[m]

    for m in mods:
        depth(m)
    for m in level:
        os.makedirs(os.path.dirname(os.path.join(OUT, m)), exist_ok=True)
    logs, bad = {}, []

    def build(m):
        r = subprocess.run(["lake", "env", "lean", "-o", os.path.join(OUT, m + ".olean"),
                            os.path.join(SRC, m + ".lean")], cwd=ROOT, capture_output=True, text=True)
        logs[m] = r.stdout + r.stderr
        return m, r.returncode

    with ThreadPoolExecutor(os.cpu_count() or 2) as pool:
        for n in range(1, max(level.values()) + 1):
            for m, code in pool.map(build, [m for m in level if level[m] == n]):
                if code:
                    bad.append(f"{m}: exit code {code}\n{logs[m][:2000]}")
            if bad:
                break
    seen = {}
    for m in mods:
        log = logs.get(m, "")
        with open(os.path.join(SRC, m + ".lean"), encoding="utf8") as f:
            text = f.read()
        if re.search(r"error|warning|sorry", log):
            bad.append(f"{m}: error, warning or sorry in the output")
        code = re.sub(r"/-[\s\S]*?-/", "", text)
        code = re.sub(r"--.*", "", code)
        if re.search(r"^\s*axiom\b|\bsorry\b|\badmit\b|native_decide", code, re.M):
            bad.append(f"{m}: axiom, sorry, admit or native_decide in the source")
        for name, rest in re.findall(
                r"^'(\S+)' (does not depend on any axioms|depends on axioms: \[[^\]]*\])", log, re.M):
            seen[name] = "none" if rest.startswith("does") else rest.split("[")[1][:-1]
        if len(re.findall(r"^(?:theorem|lemma) ", code, re.M)) != text.count("#print axioms"):
            bad.append(f"{m}: a theorem has no axiom report")
    bad += compare(record, seen)
    if bad:
        print("\n".join(bad))
        return 1
    print(f"{len(mods)} modules ({len(level)} with dependencies), {len(seen)} declarations: "
          "every axiom report matches the record")
    return 0


if __name__ == "__main__":
    sys.exit(main())
