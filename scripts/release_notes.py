#!/usr/bin/env python3
"""Draft the evidence section of a release from the repository's own records.

Usage: python3 scripts/release_notes.py RUN_URL [--version vX.Y.Z]

Prints Markdown with the exact commit, toolchain, workflow run, accepted axioms,
named theorem and definition targets, and ledger counts by chapter, kind and status,
as Research/Methodology/README.md requires. It does not tag or publish anything:
only maintainers publish a release, after review of its scope.
"""
import argparse
import csv
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RUN = re.compile(r"^https://github\.com/[^/]+/[^/]+/actions/runs/\d+$")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("run_url", help="URL of the passing Comparator run for this commit")
    parser.add_argument("--version", default=None, help="proposed tag, e.g. v0.2.0")
    args = parser.parse_args(argv)
    if not RUN.match(args.run_url):
        parser.error("run_url must be a GitHub Actions run URL")
    if args.version is not None and not re.fullmatch(r"v0\.\d+\.\d+", args.version):
        parser.error("version must follow the v0.x.y convention")

    commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, check=True,
                            capture_output=True, text=True).stdout.strip()
    dirty = subprocess.run(["git", "status", "--porcelain"], cwd=ROOT, check=True,
                           capture_output=True, text=True).stdout.strip()
    if dirty:
        print("warning: the working tree has uncommitted changes", file=sys.stderr)
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    config = json.loads((ROOT / "comparator.json").read_text())
    rows = list(csv.DictReader((ROOT / "ledger" / "ledger-m1.csv").open(newline="", encoding="utf-8")))

    theorems = config["theorem_names"]
    definitions = config["definition_names"]
    numbered = {"Principia." + r["lean_name"] for r in rows
                if r["kind"] == "theorem" and r["status"] in {"proved", "landed"}} & set(theorems)
    controls = [t for t in theorems if t not in numbered]
    total = sum(r["kind"] == "theorem" for r in rows)

    out = []
    title = f"Release {args.version}" if args.version else "Release draft"
    out.append(f"# {title}\n")
    out.append(f"- **Commit:** `{commit}`")
    out.append(f"- **Toolchain:** `{toolchain}`")
    out.append(f"- **Comparator run:** {args.run_url}")
    out.append(f"- **Accepted axioms:** {', '.join(f'`{a}`' for a in config['permitted_axioms'])}")
    out.append(f"- **Numbered theorem entries checked:** {len(numbered)} of {total} in the ledger")
    out.append(f"- **Targets:** {len(theorems)} theorems ({len(numbered)} numbered, "
               f"{len(controls)} controls or editorial variants) and {len(definitions)} definitions\n")
    out.append("## Ledger by chapter\n")
    kinds = sorted({r["kind"] for r in rows})
    out.append("| Chapter | " + " | ".join(kinds) + " | Status |")
    out.append("| --- | " + " | ".join("---:" for _ in kinds) + " | --- |")
    for chapter in sorted({r["chapter"] for r in rows}, key=lambda c: int(c.strip("*"))):
        sub = [r for r in rows if r["chapter"] == chapter]
        k = Counter(r["kind"] for r in sub)
        s = Counter(r["status"] for r in sub)
        status = ", ".join(f"{n} {st}" for st, n in sorted(s.items()))
        out.append(f"| ∗{chapter.strip('*')} | " + " | ".join(str(k[x]) for x in kinds) + f" | {status} |")
    out.append("\n## Controls and editorial variants\n")
    out += [f"- `{c}`" for c in controls]
    out.append("\n## Definitions\n")
    out += [f"- `{d}`" for d in definitions]
    out.append("\n## Theorem targets\n")
    out.append(", ".join(f"`{t.removeprefix('Principia.')}`" for t in theorems if t in numbered))
    out.append("\n## Qualifications\n")
    out.append("A passing comparator is evidence of the Lean statement and proof in the pinned model, "
               "not of historical fidelity or of a complete formalization of PM. "
               "Fill in the fidelity qualifications and open obligations from the chapter reports before publishing.")
    print("\n".join(out))
    return 0


if __name__ == "__main__":
    sys.exit(main())
