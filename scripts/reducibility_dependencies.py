#!/usr/bin/env python3
"""Register which theory of reducibility each ∗12 and ∗13 result uses (CC-040).

    reducibility_dependencies.py           rewrite the register
    reducibility_dependencies.py --check   fail if the committed register differs

Input: `scripts/reducibility_scan.lean`, which reads the theory of every
derivability claim off the elaborated Lean statements, and the table MAP below,
which says which theorems formalize which printed entry. The status is computed;
it is never typed in. Rules, in this order:

  proved necessary       a theorem says that A does not derive the entry (this is
                         about the calculus and the instances the theorem names)
  reducibility-free proof exists   a claim in no axioms, or in theory A
  current proof uses …   the weakest of B, C, D with a claim, and no countermodel
  undetermined           no claim either way

`undetermined` never means "not derivable".
"""
import csv, os, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "handover", "cc-044", "REDUCIBILITY-DEPENDENCIES")
RANK = {"none": 0, "any": 0, "A": 1, "A+": 1, "B": 2, "C": 2, "D": 3}
USES = {"none": "none", "any": "none", "A": "restricted comprehension", "A+": "restricted comprehension",
        "B": "∗12·1", "C": "∗12·11", "D": "∗12·1 and ∗12·11"}
FIELDS = ["entry", "scope", "status", "calculus", "current_proofs", "countermodel_theorem", "printed_proof_uses", "note"]
Q = "x, y individuals; ψ a function variable of order n ≥ 2"
# entry: scope, theorems for it, theorems against A (and against more), what the printed proof uses, note
MAP = [
 ("∗12·1", "individuals, source order n ≥ 2", ["pm121_all", "unary_from_binary"], ["A_not_unary"], "primitive", "follows from ∗12·11 with binary comprehension in a rich context"),
 ("∗12·1", "source order = order of the argument + 1", ["reducibility_at_predicative"], [], "primitive", "φ is its own witness"),
 ("∗12·1", "argument type of order ≥ 1, source order above the predicative one", ["pm121_all"], [], "primitive", "whether A derives it is open"),
 ("∗12·11", "individuals, source order n ≥ 2", ["pm1211_all"], ["A_not_binary"], "primitive", "B does not derive it either: B_not_binary"),
 ("∗13·1", "any type", ["star13_1"], [], "none", ""),
 ("∗13·101", "ψ predicative", ["star13_101_predicative"], [], "∗12·1", "instantiation of the definition"),
 ("∗13·101", Q, ["star13_101", "star13_101_binary"], ["star13_101_needs_reducibility"], "∗12·1", "sufficient, not equivalent: A with ∗13·101 does not derive ∗12·1 (star13_101_not_reducibility)"),
 ("∗13·11", "any type", ["star13_11"], [], "none", "printed: ∗10·22, then the instance ∼φ"),
 ("∗13·12", Q, ["pm13_12"], ["star13_12_needs"], "∗12·1, through ∗13·101", "printed proof puts ∼ψ for ψ in ∗13·101"),
 ("∗13·13", Q, ["pm13_13"], ["star13_13_needs"], "∗12·1, through ∗13·101", ""),
 ("∗13·14", Q, ["pm13_14"], ["star13_14_needs"], "∗12·1, through ∗13·13", ""),
 ("∗13·15", "any type", ["star13_15"], [], "none", ""),
 ("∗13·16", "any type", ["star13_16", "star13_16_iff"], [], "none", "comprehension cannot be dropped: star13_16_needs_comprehension"),
 ("∗13·17", "any type", ["star13_17"], [], "none", ""),
 ("∗13·171", "any type", ["star13_171"], [], "none", ""),
 ("∗13·172", "any type", ["star13_172"], [], "none", ""),
 ("∗13·18", "any type", ["star13_18"], [], "none", ""),
 ("∗13·181", "any type", ["star13_181"], [], "none", ""),
 ("∗13·182", "any type", ["star13_182"], [], "none", ""),
 ("∗13·183", "any type", ["star13_183"], [], "none", ""),
 ("∗13·19", "any type", ["star13_19"], [], "none", ""),
 ("∗13·191", Q, ["pm13_191"], ["star13_191_needs"], "∗12·1, through ∗13·12", ""),
 ("∗13·192", Q, [], [], "∗12·1, through ∗13·13", "not formalized"),
 ("∗13·193", Q, ["pm13_193"], ["star13_193_needs"], "∗12·1, through ∗13·13", ""),
 ("∗13·194", Q, ["pm13_194"], ["star13_194_needs"], "∗12·1, through ∗13·13", ""),
 ("∗13·195", Q, ["pm13_195"], ["star13_195_needs"], "∗12·1, through ∗13·13", ""),
 ("∗13·196", Q, ["pm13_196"], ["star13_196_needs"], "∗12·1, through ∗13·195", ""),
 ("∗13·21", Q, [], [], "∗12·1, through ∗13·191", "not formalized"),
 ("∗13·22", Q, [], [], "∗12·1, through ∗13·195", "not formalized"),
 ("∗13·3", "any type", ["star13_3"], [], "∗12·1, through ∗13·101", "a tautology once types are fixed; PM's point about significance is not captured"),
 ("identities of higher degree (p. 60)", "higher degree to lower", ["degree_down"], [], "none", ""),
 ("identities of higher degree (p. 60)", "degree 1 to degree n ≥ 2, individuals", ["degree_collapse"], ["degree_not_up"], "“an axiom”", "PM: “we cannot, without the help of an axiom”"),
]


def scan():
    r = subprocess.run(["lake", "env", "lean", "scripts/reducibility_scan.lean"], cwd=ROOT, capture_output=True, text=True)
    if r.returncode or "error" in r.stderr:
        sys.exit(r.stdout[-3000:] + r.stderr[-3000:])
    out = {}
    for line in r.stdout.splitlines():
        if line.startswith("DEP|"):
            _, name, theory, sign, side = line.split("|")
            out.setdefault(name.removeprefix("M3."), []).append((theory, sign, side))
    return out


def rows(found):
    result = []
    for entry, scope, pos, neg, printed, note in MAP:
        proofs = []
        for t in pos:
            cl = [c for c in found.get(t, []) if c[1] == "+"]
            if len(cl) != 1 or cl[0][0] not in RANK:
                sys.exit(f"{t}: expected one derivability claim in a known theory, found {found.get(t)}")
            if "∗12" in cl[0][2]:
                sys.exit(f"{t}: reducibility enters as a hypothesis ({cl[0][2]})")
            if "represented" in cl[0][2]:
                sys.exit(f"{t}: conditional on a represented matrix; register an unconditional theorem")
            proofs.append((t, cl[0][0]))
        for t in neg:
            if [c[:2] for c in found.get(t, [])] != [("A", "-")]:
                sys.exit(f"{t}: expected one claim of underivability in A, found {found.get(t)}")
        best = min(proofs, key=lambda p: RANK[p[1]], default=None)
        if neg and best and RANK[best[1]] < 2:
            sys.exit(f"{entry}: both a proof in A and a countermodel to A")
        if neg:
            status = f"proved necessary relative to A: some axiom beyond comprehension is needed; the current proof uses {USES[best[1]]}" if best else "not derivable in A; no proof registered"
        elif best and RANK[best[1]] < 2:
            status = "reducibility-free proof exists"
        elif best:
            status = f"current proof uses {USES[best[1]]}; necessity undetermined"
        else:
            status = "undetermined"
        result.append(dict(zip(FIELDS, [
            entry, scope, status, "RTrace, restricted comprehension (theory A) and extensions",
            "; ".join(f"M3.{t} [{'no axioms' if th in ('any', 'none') else 'theory ' + th[0]}: {USES[th]}]" for t, th in proofs) or "—",
            "; ".join("M3." + t for t in neg) or "—", printed, note or "—"])))
    return result


def render(rs):
    import io
    b = io.StringIO()
    w = csv.DictWriter(b, FIELDS, lineterminator="\n")
    w.writeheader(); w.writerows(rs)
    md = ["# Dependence on reducibility", "",
          "Generated by `scripts/reducibility_dependencies.py`; do not edit. Provisional, pending review by Codex.", "",
          "“Necessary” means: a theorem shows that theory A (restricted comprehension, no axiom of",
          "reducibility) does not derive the entry at the stated scope. It is a fact about this",
          "calculus, not about PM's own system, and it does not say that the added axiom must be ∗12·1",
          "itself: ∗13·101 is weaker than ∗12·1. “Undetermined” makes no claim either way.", "",
          "| Entry | Scope | Status | Proofs | Countermodel | Printed proof uses | Note |", "|---|---|---|---|---|---|---|"]
    md += ["| " + " | ".join(r[k] for k in ("entry", "scope", "status", "current_proofs", "countermodel_theorem", "printed_proof_uses", "note")) + " |" for r in rs]
    return {".csv": b.getvalue(), ".md": "\n".join(md) + "\n"}


def main():
    out = render(rows(scan()))
    if "--check" in sys.argv:
        bad = [e for e, t in out.items() if not os.path.exists(OUT + e) or open(OUT + e, encoding="utf8").read() != t]
        if bad:
            sys.exit(f"REDUCIBILITY-DEPENDENCIES{'/'.join(bad)} differs from the Lean statements")
        print(f"{len(MAP)} entries: the register matches the Lean statements")
    else:
        os.makedirs(os.path.dirname(OUT), exist_ok=True)
        for e, t in out.items():
            with open(OUT + e, "w", encoding="utf8", newline="") as f:
                f.write(t)
        print(f"{len(MAP)} entries written")


if __name__ == "__main__":
    main()
