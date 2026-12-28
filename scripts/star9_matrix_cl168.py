#!/usr/bin/env python3
"""CL-165, CL-166, CL-168: the TraceI correspondence, the predicate-substitution
matrix and the per-level ∗9 completion matrix. Experimental, AI-drafted,
pending review. Built from the CL-158 matrix and the declarations of
Research/M2/TraceIStar9Subst.lean. Counts are computed, never typed.
--check compares the three CSVs with the committed files."""
import csv, io, os, re, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
M2 = os.path.join(ROOT, "Research", "M2")
CL158 = os.path.join(M2, "STAR-9-COMPLETION-MATRIX-CL158.csv")
SUBST = os.path.join(M2, "TraceIStar9Subst.lean")
NA = ("Df", "Pp", "verbal definition")

# entry: (TraceI name in Subst9, original declaration, source context, moved names, kept individuals)
C21 = "x (0) individual; f (1), g (2) predicates"
C23 = "x (0) individual; f (1) predicate"
C3 = "x (0) individual; p (1) proposition; f (2) predicate"
C4 = "x (0) individual; p (1), r (3) propositions; f (2) predicate"
ENTRIES = {
    "∗9·21": ("pm921", "Scope921.traced", C21, "f, g", "x"),
    "∗9·22": ("pm922", "Scope922.traced_result", C21, "f, g", "x"),
    "∗9·23": ("pm923", "Identity.pm923", C23, "f", "x"),
    "∗9·24": ("pm924", "Identity.pm924", C23, "f", "x"),
    "∗9·25": ("pm925", "Scope925.pm925", C3, "p, f", "x"),
    "∗9·3": ("pm93", "Star93.pm93", "x (0), b (2) individuals; f (1) predicate", "f", "x, b"),
    "∗9·32": ("pm932", "Scope932.Printed.printed32", C3, "p, f", "x"),
    "∗9·33": ("pm933", "Scope932.existential", C3, "p, f", "x"),
    "∗9·34": ("pm934", "Scope934.add_routes", C3, "p, f", "x"),
    "∗9·35": ("pm935", "Scope934.add_routes", C3, "p, f", "x"),
    "∗9·36": ("pm936", "Scope936.reversals", C3, "p, f", "x"),
    "∗9·361": ("pm9361", "Scope936.reversals", C3, "p, f", "x"),
    "∗9·37": ("pm937", "Scope936.reversals", C3, "p, f", "x"),
    "∗9·371": ("pm9371", "Scope936.reversals", C3, "p, f", "x"),
    "∗9·4": ("pm94", "Scope94.assoc_routes", C4, "p, f, r", "x"),
    "∗9·401": ("pm9401", "Scope94.assoc_routes", C4, "p, f, r", "x"),
    "∗9·41": ("pm941", "Scope94.assoc_routes", C4, "p, f, r", "x"),
    "∗9·411": ("pm9411", "Scope94.assoc_routes", C4, "p, f, r", "x"),
    "∗9·42": ("pm942", "Scope94.assoc_routes", C4, "p, f, r", "x"),
    "∗9·421": ("pm9421", "Scope94.assoc_routes", C4, "p, f, r", "x"),
    "∗9·5": ("pm95", "Scope95.sum_routes", C4, "p, f, r", "x"),
    "∗9·501": ("pm9501", "Scope95.sum_routes", C4, "p, f, r", "x"),
    "∗9·51": ("pm951", "Star951.routes51", C4, "p, f, r", "x"),
    "∗9·511": ("pm9511", "Star951.routes51", C4, "p, f, r", "x"),
    "∗9·52": ("pm952", "Star951.routes52", C4, "p, f, r", "x"),
    "∗9·521": ("pm9521", "Star951.routes52", C4, "p, f, r", "x"),
}
PILOTS = {"∗9·23": "Pilot.pilot923", "∗9·24": "Pilot.pilot924", "∗9·21": "Pilot.pilot921; Pilot.pilot921_coincident",
          "∗9·5": "Pilot.pilot95", "∗9·501": "Pilot.pilot95", "∗9·3": "Pilot.pilot93"}

def subst_names():
    return set(re.findall(r"^theorem (\S+)", open(SUBST, encoding="utf-8").read(), re.M))

def correspondence():
    names = subst_names(); out = []
    for e, (n, orig, ctx, moved, kept) in ENTRIES.items():
        for suffix in ("_I", "_trace", "_subst"):
            assert n + suffix in names, n + suffix
        out.append({"entry": e, "original_trace_declaration": "M2.SectionB." + orig,
                    "tracei_declaration": "M2.SectionB.IndRecord." + orig,
                    "tracei_statement": "Subst9." + n + "_I (original goal, TraceI)",
                    "erasure": "Subst9." + n + "_trace",
                    "source_context": ctx,
                    "witness_record": "individuals only (TraceI: every ∗9·1, ∗9·11, ∗10·1 and generalization step is at type ind)",
                    "how_checked": "verbatim copy by scripts/tracei_star9.py elaborates; goal stated with the SectionB definition"})
    out.append({"entry": "∗9·2", "original_trace_declaration": "M2.SectionB.pm92_derived",
                "tracei_declaration": "M2.SectionB.IndRecord.pm92_derived",
                "tracei_statement": "IndRecord.pm92_derived (fixed to the individual type)",
                "erasure": "TraceI.toTrace", "source_context": "any context; any name x of type ind",
                "witness_record": "the instantiated name x (individual)",
                "how_checked": "copy with the type fixed to ind (change 2 of the generator); the original is stated for any type"})
    return out

def substitution():
    out = []
    for e, (n, orig, ctx, moved, kept) in ENTRIES.items():
        extra = "; the individual b (2) is also kept and appears in no other image" if e == "∗9·3" else ""
        out.append({"entry": e, "theorem": "Subst9." + n + "_subst", "moved_names": moved, "kept_names": kept,
                    "elementary_images": "any elementary closed term of the name's type in the target context (names applied to names, e.g. R(c, ·) for f, S(c) for p)",
                    "side_conditions": "σ keeps each individual of the source context; no image of another name mentions it" + extra,
                    "with_supply": "TraceI.subst_fresh: in a source context with unboundedly many individuals, only 'keep the individuals' remains",
                    "compound_images": "not covered: a compound formula for a predicate name is not a term substitution",
                    "quantified_images": "not covered",
                    "capture_check": "condition of TraceI.subst; PredSubst.Examples.capture_breaks shows it is needed",
                    "lifting_check": "sb_lift, sb_shift, sb_insertOuter, sb_instantiate (PredSubst)",
                    "type_check": "Admissible.typed: each image has the name's type",
                    "repeated_substitution": "simultaneous: images are not substituted again; sequential substitution is the composition (sb_comp_act)",
                    "pilot": PILOTS.get(e, "")})
    return out

def matrix():
    rs = list(csv.DictReader(open(CL158, encoding="utf-8")))
    out = []
    for r in rs:
        e, cls = r["entry"], r["historical_class"]
        row = {"entry": e, "historical_class": cls}
        if cls in NA:
            for c in LEVELS: row[c] = "not applicable (" + cls + ")"
        else:
            row["fixed_names"] = r["fixed_name_verification"]
            row["injective_renaming"] = r["injective_renaming"]
            row["coincident_names"] = r["permitted_name_coincidence"]
            if e in ENTRIES:
                row["elementary_predicate_substitution"] = "yes: Subst9." + ENTRIES[e][0] + "_subst (keep the individuals; no other image mentions them)"
            elif e == "∗9·2":
                row["elementary_predicate_substitution"] = "yes: schematic in the body (pm92_derived), at the individual type"
            else:
                row["elementary_predicate_substitution"] = "not established (" + ("extended calculus only" if e == "∗9·31" else "partially formalized") + ")"
            if e == "∗9·2":
                row["compound_predicate_substitution"] = "yes for compound elementary bodies (pm92_derived takes any body whose instance is elementary)"
            else:
                row["compound_predicate_substitution"] = "not established (needs formula substitution)"
            row["quantified_predicate_substitution"] = "not established"
            row["full_historical_generality"] = "not established (needs formula substitution and the ramified types)"
        out.append(row)
    return out

LEVELS = ["fixed_names", "injective_renaming", "coincident_names", "elementary_predicate_substitution",
          "compound_predicate_substitution", "quantified_predicate_substitution", "full_historical_generality"]

def render(rows, cols):
    b = io.StringIO(); w = csv.DictWriter(b, cols, lineterminator="\n"); w.writeheader(); w.writerows(rows)
    return b.getvalue()

def outputs():
    c = correspondence(); s = substitution(); m = matrix()
    return {os.path.join(M2, "TRACEW-CORRESPONDENCE.csv"): render(c, list(c[0].keys())),
            os.path.join(M2, "PREDICATE-SUBSTITUTION-MATRIX.csv"): render(s, list(s[0].keys())),
            os.path.join(M2, "STAR-9-COMPLETION-MATRIX-CL168.csv"): render(m, ["entry", "historical_class"] + LEVELS)}

def totals():
    m = matrix(); a = [r for r in m if r["historical_class"] not in NA]
    t = {"entries": len(m), "other assertions": len(a)}
    for c in LEVELS: t[c] = sum(r[c].startswith("yes") for r in a)
    return t

if __name__ == "__main__":
    outs = outputs()
    if "--check" in sys.argv:
        bad = [p for p, t in outs.items() if open(p, encoding="utf-8").read() != t]
        if bad: sys.exit("out of date: " + ", ".join(os.path.basename(p) for p in bad))
        print("CL-168 matrices up to date", totals())
    else:
        for p, t in outs.items(): open(p, "w", encoding="utf-8").write(t)
        print(totals())
