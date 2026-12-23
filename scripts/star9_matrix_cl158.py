#!/usr/bin/env python3
"""CL-158: the 49-entry ∗9 matrix, one column per level. Experimental, AI-drafted,
pending review. Built from committed tables plus the CL-153 corrections, which
are listed in OVERRIDES with their Lean evidence. --check compares with the
committed CSV. Counts are computed, never typed."""
import csv, io, os, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
READY = os.path.join(ROOT, "handover", "programme-v", "SECTION-B-READINESS.csv")
LEVELS = os.path.join(ROOT, "Research", "M2", "STAR-9-GENERALITY-LEVELS.csv")
COINC = os.path.join(ROOT, "Research", "M2", "COINCIDENT-NAME-RESULTS.csv")
OUT = os.path.join(ROOT, "Research", "M2", "STAR-9-COMPLETION-MATRIX-CL158.csv")
COLS = ["entry", "historical_class", "source_transcription", "historical_proof_reconstruction",
        "fixed_name_verification", "injective_renaming", "permitted_name_coincidence",
        "arbitrary_predicate_substitution", "semantic_verification", "calculus_dependencies",
        "historical_fidelity", "remaining_assumptions", "evidence"]
NA = ("Df", "Pp", "verbal definition")
# CL-153: entries missing from the generality table whose statements are already general.
OVERRIDES = {
    "∗9·2": {"injective_renaming": "yes (schematic statement)",
              "permitted_name_coincidence": "yes (schematic statement)",
              "arbitrary_predicate_substitution": "yes for elementary bodies only (the statement is schematic in the body, with an elementary instance)",
              "evidence_add": "pm92_derived"},
    "∗9·21": {"injective_renaming": "yes",
               "permitted_name_coincidence": "yes (no supply needed)",
               "evidence_add": "Star9Remaining.pm921_any, pm921_identified"},
}

def rows():
    levels = {r["entry"]: r for r in csv.DictReader(open(LEVELS, encoding="utf-8"))}
    coinc = {r["entry"]: r for r in csv.DictReader(open(COINC, encoding="utf-8"))}
    out = []
    for r in csv.DictReader(open(READY, encoding="utf-8")):
        e, cls = r["entry"], r["historical_class"]
        row = {"entry": e, "historical_class": cls,
               "source_transcription": "transcribed in the ledger and readiness table (page images not re-read)",
               "historical_proof_reconstruction": r["original_calculus"],
               "semantic_verification": r["semantic_status"],
               "calculus_dependencies": "original: " + r["original_calculus"] + "; extended: " + r["extended_calculus"] + "; generalized ∗9·11: " + r["generalized_star_9_11_calculus"],
               "historical_fidelity": r["historical_fidelity"],
               "remaining_assumptions": r["remaining_assumptions"],
               "evidence": r["supporting_declarations"]}
        if cls in NA:
            for c in ("fixed_name_verification", "injective_renaming", "permitted_name_coincidence", "arbitrary_predicate_substitution"):
                row[c] = "not applicable (" + cls + ")"
        else:
            row["fixed_name_verification"] = "yes" if r["original_calculus"] == "verified historical route" else r["original_calculus"]
            lv = levels.get(e)
            inj = "yes" if lv and lv["level2_injective_renaming"].startswith("proved") else "not established"
            if e in coinc:
                co = "yes (given a supply of fresh names)"
                row["evidence"] += "; " + coinc[e]["coincident_theorem"]
            elif lv and lv["level3_name_substitution"].startswith("established"):
                co = "yes (names of different types)"
            else:
                co = "not established"
            row["injective_renaming"] = inj
            row["permitted_name_coincidence"] = co
            row["arbitrary_predicate_substitution"] = "not established (the traces are not recorded in TraceW)"
            if e in OVERRIDES:
                o = OVERRIDES[e]
                for k, v in o.items():
                    if k == "evidence_add":
                        row["evidence"] += "; " + v
                    else:
                        row[k] = v
        out.append(row)
    return out

def render(rs):
    b = io.StringIO(); w = csv.DictWriter(b, COLS, lineterminator="\n"); w.writeheader(); w.writerows(rs)
    return b.getvalue()

def totals(rs):
    a = [r for r in rs if r["historical_class"] not in NA]
    t = {"entries": len(rs), "definitions": sum(r["historical_class"] == "Df" for r in rs),
         "primitive propositions": sum(r["historical_class"] == "Pp" for r in rs),
         "verbal definitions": sum(r["historical_class"] == "verbal definition" for r in rs),
         "other assertions": len(a)}
    for c in ("fixed_name_verification", "injective_renaming", "permitted_name_coincidence", "arbitrary_predicate_substitution"):
        t[c] = sum(r[c].startswith("yes") for r in a)
    return t

if __name__ == "__main__":
    rs = rows(); text = render(rs)
    if "--check" in sys.argv:
        ok = open(OUT, encoding="utf-8").read() == text
        print("matrix up to date" if ok else "matrix differs from the tables"); sys.exit(0 if ok else 1)
    open(OUT, "w", encoding="utf-8", newline="").write(text)
    print(totals(rs))
