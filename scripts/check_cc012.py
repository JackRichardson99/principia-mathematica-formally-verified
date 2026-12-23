#!/usr/bin/env python3
"""Compile the CC-002 to CC-010 modules and compare every axiom report with
handover/cc-012/VERIFIED-DECLARATIONS.csv (exactly, in both directions).

Fails on an error, warning or sorry, on a theorem without a report, on a report
that differs from the record, and on `axiom`, `sorry` or `admit` in a source.
Run from the repository root after `lake build Solution`.
"""
import csv, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "Research", "M2")
OUT = os.path.join(ROOT, ".lake", "build", "lib", "lean", "Research", "M2")
RECORD = os.path.join(ROOT, "handover", "cc-012", "VERIFIED-DECLARATIONS.csv")


def imports(m):
    with open(os.path.join(SRC, m + ".lean"), encoding="utf8") as f:
        return re.findall(r"^import Research\.M2\.(\w+)", f.read(), re.M)


def main():
    with open(RECORD, encoding="utf8", newline="") as f:
        record = {r["declaration"]: r for r in csv.DictReader(f)}
    mods = sorted({os.path.basename(r["file"])[:-5] for r in record.values()})
    level = {}

    def depth(m):
        if m not in level:
            level[m] = 1 + max([depth(d) for d in imports(m)], default=0)
        return level[m]

    for m in mods:
        depth(m)
    os.makedirs(OUT, exist_ok=True)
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
    for n, r in record.items():
        if seen.get(n) != r["axioms"]:
            bad.append(f"{n}: recorded [{r['axioms']}], found [{seen.get(n)}]")
    bad += [f"{n}: not in the record" for n in seen if n not in record]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for n, a in seen.items():
        if a != "none" and not set(a.split(", ")) <= allowed:
            bad.append(f"{n}: axiom outside propext, Classical.choice, Quot.sound")
    if bad:
        print("\n".join(bad))
        return 1
    print(f"{len(mods)} modules ({len(level)} with dependencies), {len(seen)} declarations: "
          "every axiom report matches the record")
    return 0


if __name__ == "__main__":
    sys.exit(main())
