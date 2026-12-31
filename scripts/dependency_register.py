#!/usr/bin/env python3
"""Build ledger/corrections/DEPENDENCY-REGISTER.csv (CL-136).

Usage: python3 scripts/dependency_register.py [--check]

For every Section A theorem whose ledger `deps_pm` (PM-MATS, as corrected in
ledger/corrections/CORRECTIONS.csv) names a numbered proposition that its Lean
proof does not use directly, and for every entry corrected so far, write one row
that keeps four layers apart:

  pm_mats_original  deps_pm as filled from PM-MATS (before any correction)
  ledger_current    deps_pm now
  lean_direct       propositions the Lean proof names (scripts/lean_refs.py)
  in_closure        the ledger-only propositions that the Lean proof reaches
                    transitively

and classifies the difference. The printed citations themselves are not in a
machine-readable public file; the classes say which printed family name is at
issue. Nothing here changes the ledger: corrections are listed in
CORRECTIONS.csv and made by hand. With --check, fail if the CSV is stale.
"""
import csv
import io
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import lean_refs  # noqa: E402

SKIP = {"∗1·01", "∗1·11", "∗3·01", "∗3·02", "∗4·01", "∗4·02", "∗4·34", "∗2·33"}
TRANSP = {"∗2·03", "∗2·15", "∗2·16", "∗2·17"}
SYLL = {"∗2·05", "∗2·06"}
# CL-012 (private) listed these 26 as having a printed citation unused by the
# Lean term on main; recorded here so the two comparisons can be read together.
CL012 = ["3.24", "2.38", "3.3", "3.45", "3.48", "4.2", "4.32", "4.37", "4.38", "4.39", "4.72",
         "4.78", "4.79", "5.6", "5.7", "5.16", "5.18", "5.23", "5.31", "5.33", "5.36", "5.42",
         "5.44", "5.54", "5.71", "5.75"]
# Decided cases in which the family name alone does not settle the proposition.
RETAINED = {
    "5.54": ("none: ∗2·03 is kept provisionally (CL-161, Decision 4). Both ∗2·03 and ∗2·16 give a complete route, "
             "and the bracket prints no intermediate lines. The earlier proposal was to replace ∗2·03 by ∗2·16",
             "retained provisionally 2026-12-23 (CL-161, Decision 4); both routes checked in Lean"),
}
LEAN = {
    "5.54": "DependencyProposals.prem554_by_2_03; prem554_by_2_16; route554_by_2_03",
    "3.37": "CitationFamilies.line337_is_2_16; line337_not_2_03; line337_not_2_15; line337_not_2_17",
    "3.3": "Star33Dependencies.line2_by_2_15; line5_by_2_17; line2_not_2_03; line5_not_2_03",
    "3.33": "CitationFamilies.syll_333_distinct",
    "3.41": "CitationFamilies.syll_341",
    "3.42": "CitationFamilies.syll_342",
}


def star(d):
    a, b = d.lstrip("*").split(".")
    return f"∗{a}·{b}"


def key(s):
    a, b = s.lstrip("∗").split("·")
    return (int(a), b)


def fmt(xs):
    return " ".join(sorted(xs, key=key))


def build():
    bodies, rules = lean_refs.load()
    memo = {}

    def direct(n):
        return lean_refs.references(n, bodies, rules, memo)

    def closure(n):
        seen, todo = set(), list(direct(n))
        while todo:
            s = todo.pop()
            if s in seen:
                continue
            seen.add(s)
            nm = "PM_" + s.lstrip("∗").replace("·", "_")
            if nm in bodies:
                todo.extend(direct(nm))
        return seen

    corr = {r["pm_id"]: r for r in csv.DictReader(open(ROOT / "ledger/corrections/CORRECTIONS.csv", encoding="utf-8"))}
    out = []
    for r in csv.DictReader(open(ROOT / "ledger/ledger-m1.csv", encoding="utf-8")):
        if r["kind"] != "theorem":
            continue
        pm = r["pm_id"].lstrip("*")
        orig = corr[r["pm_id"]]["before"] if r["pm_id"] in corr else r["deps_pm"]
        cur = {star(d) for d in r["deps_pm"].split()} - SKIP
        org = {star(d) for d in orig.split()} - SKIP
        d = direct(r["lean_name"])
        miss_orig = org - d
        if not miss_orig and r["pm_id"] not in corr:
            continue
        c = closure(r["lean_name"])
        miss_cur = cur - d
        if miss_orig <= TRANSP and (d & (TRANSP - {"∗2·03"})):
            cls = "Transp family: PM-MATS reads Transp as ∗2·03; the Lean proof uses " + fmt(d & (TRANSP - {"∗2·03"}))
            prop = "replace ∗2·03 by " + fmt(d & (TRANSP - {"∗2·03"}))
        elif miss_orig <= SYLL and "∗2·06" in d:
            cls = "Syll family: PM-MATS reads Syll as ∗2·05; the Lean proof uses ∗2·06"
            prop = "replace ∗2·05 by ∗2·06"
        elif miss_orig and miss_orig <= c:
            cls = "transitive only: the Lean route reaches " + fmt(miss_orig) + " through other propositions"
            prop = "none (route difference, recorded in the chapter classification)"
        elif miss_orig:
            cls = "not used: the Lean route does not reach " + fmt(miss_orig - c)
            prop = "none (route difference; needs a page reading)"
        else:
            cls = ""
            prop = ""
        if pm in RETAINED:
            prop, status = RETAINED[pm]
        elif r["pm_id"] in corr:
            status = "corrected " + corr[r["pm_id"]]["date"] + " (" + corr[r["pm_id"]]["cl"] + ")"
        elif pm in LEAN:
            status = "proposed; step checked in Lean"
        elif prop.startswith("replace"):
            status = "proposed; the step is identified by the chapter classification, not by a Lean check"
        else:
            status = "no change proposed"
        out.append({
            "pm_id": r["pm_id"], "page": r["page"],
            "pm_mats_original": fmt({star(x) for x in orig.split()}),
            "ledger_current": fmt({star(x) for x in r["deps_pm"].split()}),
            "lean_direct": fmt(d),
            "ledger_only_original": fmt(miss_orig),
            "ledger_only_current": fmt(miss_cur),
            "in_closure": fmt(miss_orig & c),
            "class": cls, "proposed_change": prop, "status": status,
            "lean_evidence": LEAN.get(pm, ""),
            "in_cl012_list": "yes" if pm in CL012 else "no",
        })
    seen = {r["pm_id"].lstrip("*") for r in out}
    for pm in CL012:
        if pm not in seen:
            row = {k: "" for k in out[0]}
            row.update(pm_id="*" + pm, status="no ledger-vs-Lean difference on this branch", in_cl012_list="yes")
            row["class"] = ("no ledger-vs-Lean difference; CL-012 compared the printed citations with the "
                            "Lean proof on main, a separate layer kept in the private register")
            out.append(row)
    out.sort(key=lambda r: (int(r["pm_id"].lstrip("*").split(".")[0]), r["pm_id"].split(".")[1]))
    buf = io.StringIO()
    w = csv.DictWriter(buf, fieldnames=list(out[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(out)
    return buf.getvalue(), out


def main():
    text, rows = build()
    path = ROOT / "ledger/corrections/DEPENDENCY-REGISTER.csv"
    if "--check" in sys.argv:
        if path.read_text(encoding="utf-8") != text:
            raise SystemExit("DEPENDENCY-REGISTER.csv is stale: run scripts/dependency_register.py")
        print(f"dependency register up to date ({len(rows)} rows)")
        return
    path.write_text(text, encoding="utf-8")
    print(f"wrote {len(rows)} rows")


if __name__ == "__main__":
    main()
