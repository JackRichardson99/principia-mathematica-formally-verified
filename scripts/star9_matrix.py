#!/usr/bin/env python3
"""CL-141: build the 49-entry ∗9 completion matrix from the committed tables.
Experimental, AI-drafted, pending review. Run with --check to compare with the
committed CSV instead of writing it. Counts are computed, never typed."""
import csv, io, os, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
READY = os.path.join(ROOT, "handover", "programme-v", "SECTION-B-READINESS.csv")
LEVELS = os.path.join(ROOT, "Research", "M2", "STAR-9-GENERALITY-LEVELS.csv")
COINC = os.path.join(ROOT, "Research", "M2", "COINCIDENT-NAME-RESULTS.csv")
OUT = os.path.join(ROOT, "Research", "M2", "STAR-9-COMPLETION-MATRIX.csv")
COLS = ["entry", "historical_class", "fixed_name_derivation", "distinct_names",
        "any_type_correct_names", "values_for_real_variables", "semantic_status", "evidence"]

def rows():
    levels = {r["entry"]: r for r in csv.DictReader(open(LEVELS, encoding="utf-8"))}
    coinc = {r["entry"]: r for r in csv.DictReader(open(COINC, encoding="utf-8"))}
    out = []
    for r in csv.DictReader(open(READY, encoding="utf-8")):
        e, cls = r["entry"], r["historical_class"]
        oc = r["original_calculus"]
        if cls in ("Df", "Pp", "verbal definition"):
            fixed = distinct = anyn = vals = "not applicable (" + cls + ")"
            ev = r["supporting_declarations"]
        else:
            fixed = "yes" if oc == "verified historical route" else oc
            lv = levels.get(e)
            if lv is None:
                distinct = anyn = "not established"
                ev = r["supporting_declarations"]
            else:
                distinct = "yes" if lv["level2_injective_renaming"].startswith("proved") else "not established"
                if e in coinc:
                    anyn = "yes (given supply of fresh names)"
                    ev = lv["lean_evidence"] + "; " + coinc[e]["coincident_theorem"]
                elif lv["level3_name_substitution"].startswith("established"):
                    anyn = "yes (types already distinct)"
                    ev = lv["lean_evidence"]
                else:
                    anyn = "not established"
                    ev = lv["lean_evidence"]
            vals = "not established"
        out.append({"entry": e, "historical_class": cls, "fixed_name_derivation": fixed,
                    "distinct_names": distinct, "any_type_correct_names": anyn,
                    "values_for_real_variables": vals, "semantic_status": r["semantic_status"],
                    "evidence": ev})
    return out

def render(rs):
    b = io.StringIO()
    w = csv.DictWriter(b, COLS, lineterminator="\n"); w.writeheader(); w.writerows(rs)
    return b.getvalue()

def summary(rs):
    a = [r for r in rs if r["historical_class"] not in ("Df", "Pp", "verbal definition")]
    def n(col, pred): return sum(1 for r in a if pred(r[col]))
    return {"entries": len(rs), "assertions": len(a),
            "fixed_name_derivation": n("fixed_name_derivation", lambda v: v == "yes"),
            "distinct_names": n("distinct_names", lambda v: v == "yes"),
            "any_type_correct_names": n("any_type_correct_names", lambda v: v.startswith("yes")),
            "values_for_real_variables": n("values_for_real_variables", lambda v: v.startswith("yes"))}

if __name__ == "__main__":
    rs = rows(); text = render(rs)
    if "--check" in sys.argv:
        ok = open(OUT, encoding="utf-8").read() == text
        print("matrix up to date" if ok else "matrix differs from the tables"); sys.exit(0 if ok else 1)
    open(OUT, "w", encoding="utf-8", newline="").write(text)
    s = summary(rs)
    print(s)
