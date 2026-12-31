#!/usr/bin/env python3
"""CC-157: which propositions of ∗9, ∗10 and ∗11 the calculus of the printed practice (`Prac`) proves.

Takes the entries from scripts/hist_table.py and writes
  Research/M2/PracticeTable.lean                    one theorem for each formula that `HistX` does not prove, and
  handover/cc-151/STAR-9-10-11-RECONSTRUCTIONS.csv  the table of all of them under each calculus.
The verdicts written here are only a guess: Lean proves each of them.
`--check` writes nothing and fails if either file differs.
"""
import csv, io, os, re, sys

import hist_table as first
import hist_table_2 as second

ROOT = first.ROOT
LEAN = os.path.join(first.M2, "PracticeTable.lean")
TABLE = os.path.join(ROOT, "handover", "cc-151", "STAR-9-10-11-RECONSTRUCTIONS.csv")
# ∗11: the formulas that do not need a variable inside another quantifier's scope. The rest of ∗11 does.
YES11 = {"11·26", "11·61", "11·53", "11·54", "11·56", "11·57", "11·58"}
SEP = {"11·53", "11·54", "11·56", "11·57", "11·58"}
HEAD = """import Research.M2.PracticeExact

/-
CC-157 · The propositions of ∗9 to ∗11 in the calculus of the printed practice.
Experimental, AI-drafted, pending review by Codex.

`p…` : a theorem of `Prac`, for any elementary letters.
`n…` : not a theorem of `Prac` when the letters are atoms: `R f` is an atom f(x, y), `P f` an atom f(x), `C f`
       an atom without variables. For other letters it can be one, as when φ(x, y) is χx ∨ ψy.
What `HistX` proves is left out, since `Prac` contains it (`histX_prac`).
`_f` and `_b` are the two halves of an equivalence.

Written by `scripts/practice_table.py`; Lean checks every line.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X S11B S11 Multi

variable {G : Ctx} {A : F}

theorem in_prac (sup : GenX.Supply G) (h : Fine G A) (g : GTrace G A) (f : Fl (inner A)) : Prac G A := (prac_iff sup h f).2.2.mp g
theorem not_in_prac (h : ¬ Ap (inner A)) : ¬ Prac G A := fun d => h (prac_ap d)
abbrev R (f : Nat) : F := .atom (app (app (free f) (bound 1)) (bound 0))
abbrev P (f : Nat) : F := .atom (app (free f) (bound 0))
abbrev C (f : Nat) : F := .atom (free f)
abbrev R3 (f : Nat) : F := .atom (app (app (app (free f) (bound 2)) (bound 1)) (bound 0))
/-- The condition of `prac_iff` for a formula and its negation. -/
def Both (p : F) : Prop := Fl (inner p) ∧ Fl' (inner p)
theorem both_neg (h : Both A) : Both (.neg A) := ⟨h.2, h.1⟩
theorem both_disj {B : F} (h : Both A) (k : Both B) : Both (disj A B) := ⟨⟨h.1, k.1⟩, h.2, k.2⟩
theorem both_one (c : Q) {a : F} (h : Plain a) : Both (.bind c .ind a) := by
  simp only [Both, inner, inner_plain h]; exact fl_sink_plain c h
/-- Two variables in different parts: the quantifiers part. -/
theorem inner_sep (c c' : Q) (a b : F) : inner (.bind c .ind (.bind c' .ind (disj (shift a) (insertOuter b)))) = disj (inner (.bind c .ind a)) (inner (.bind c' .ind b)) := by
  simp only [inner, inner_apply]
  rw [sink_right, ← sink_apply]; exact sink_left _ _ _
theorem both_imp (c c' : Q) {a b : F} (h : Plain a) (k : Plain b) : Both (.bind c .ind (.bind c' .ind (disj (.neg (shift a)) (insertOuter b)))) := by
  have e := inner_sep c c' (.neg a) b
  have : Both (disj (.bind c .ind (.neg a)) (.bind c' .ind b)) := both_disj (both_one c (a := .neg a) h) (both_one c' k)
  unfold Both at this ⊢
  exact (show inner (.bind c .ind (.bind c' .ind (disj (.neg (shift a)) (insertOuter b)))) = _ from e) ▸ this
theorem both_and (c c' : Q) {a b : F} (h : Plain a) (k : Plain b) : Both (.bind c .ind (.bind c' .ind (.neg (disj (.neg (shift a)) (.neg (insertOuter b)))))) := by
  have e : inner (.bind c .ind (.bind c' .ind (.neg (disj (.neg (shift a)) (.neg (insertOuter b)))))) = .neg (inner (.bind (flipQ c) .ind (.bind (flipQ c') .ind (disj (shift (.neg a)) (insertOuter (.neg b)))))) := by
    simp only [inner, sink_neg]; rfl
  have := both_neg (show Both _ from both_disj (both_one (flipQ c) (a := .neg a) h) (both_one (flipQ c') (a := .neg b) k))
  unfold Both at this ⊢
  rw [e, inner_sep]; exact this
theorem fl_of {p : F} (h : Plain p) : Fl p ∧ Fl' p := ⟨(fe_fl p).1 (fe_plain h), (fe_fl p).2 (fe_plain h)⟩
theorem fl_one {p : F} (h : Plain p) (c : Q) : Fl (.bind c .ind p) ∧ Fl' (.bind c .ind p) := by
  cases c
  · exact ⟨(fl_of h).1, h⟩
  · exact ⟨h, (fl_of h).2⟩
theorem plain_shift {p : F} (h : Plain p) : Plain (shift p) := plain_app plainAct_weak h
theorem plain_ins {p : F} (h : Plain p) : Plain (insertOuter p) := plain_app (plainAct_under plainAct_weak) h
theorem plain_swap {p : F} (h : Plain p) : Plain (applyF swapA p) := plain_app (s := swapA) ⟨fun _ => trivial, fun | 0 | 1 | _+2 => trivial⟩ h
theorem fl_yes {p : F} (h : Plain p) : Fl p := (fl_of h).1
theorem fl_no {p : F} (h : Plain p) : Fl' p := (fl_of h).2
/-- Elementary, from the hypotheses on the letters. -/
macro "pl" : tactic => `(tactic| simp only [Plain, plain_shift, plain_ins, plain_swap, inst_plain, and_true, *])
/-- The condition, for ∃ and ∀ before separate parts. -/
macro "fl_sep" : tactic => `(tactic| (refine And.left (b := Fl' (inner _)) (show Both _ from ?_); repeat' first
  | exact both_imp _ _ (by assumption) (by assumption) | exact both_and _ _ (by assumption) (by assumption)
  | exact both_one _ (by assumption) | with_reducible refine both_neg ?_ | with_reducible refine both_disj ?_ ?_))
/-- The same, read off the letters. -/
macro "fl" : tactic => `(tactic| (refine (fl_inner _).1 ?_; simp_all only [Fl, Fl', Plain, plain_shift, plain_ins, plain_swap, inst_plain, fl_yes, fl_no, and_true]))
/-- Compute the pushed-in form of a formula with atoms for letters, and find the variable that is in another's scope. -/
macro "no_ap" : tactic => `(tactic| (
  simp [inner, sink, go, un, GenX.Uses, UsesT, applyF, act, openA, flipQ, Ap, Ap', Out, weak, swapA, renA, rot, under, liftT, ren, s2, at2, shift, insertOuter]))
"""


def atoms(e):
    """The letters of an entry, taken as atoms."""
    out, i = {}, 0
    for h in e["hyps"]:
        m = re.match(r"h\\w+ : (Fine G|Body G|B2 G) (\\w+)$".replace("\\\\", "\\"), h)
        if m:
            out[m[2]] = ({"Fine G": "C", "Body G": "P", "B2 G": "R"}[m[1]], f"f{i}")
            i += 1
        m = re.match(r"hu : BN G 3 u$", h)
        if m:
            out["u"] = ("R3", f"f{i}")
            i += 1
    return out


def verdict(e, suffix):
    """H, X (in HistX only), P (in Prac) or N."""
    f = e["forms"][suffix]
    if f["verdict"] == "H":
        return "H"
    if f["prefix"].count("∃") <= 1:
        return "X"
    if e["no"].startswith("11") and e["no"] not in YES11:
        return "N"
    return "P"


def lean_text(ents):
    second.lean_text(ents)      # fills in the prefixes and the earlier verdicts
    out = [HEAD]
    for e in ents:
        args = re.sub(r"(^| )_", r"\1", " ".join(h.split(" : ")[0].split()[0] for h in e["hyps"]))
        hyps = " ".join(f"({h.lstrip('_')})" for h in e["hyps"])
        letters = [m[1] for h in e["hyps"] if (m := re.match(r"h\w+ : (?:Fine G|Body G|B2 G|BN G 3) (\w+)$", h))]
        names = [m[1] for h in e["hyps"] if (m := re.match(r"h\w : G (\w) =", h))]
        vars_ = "{" + " ".join(letters) + " : F}" + (" {" + " ".join(names) + " : Nat}" if names else "")
        plain = " ".join(f"(l{v} : Plain {v})" for v in letters)
        fine = "fine2" if e["decl"].startswith("S11.") else "fine"
        known = f"first | known ({e['decl']} sup {args}) | known ({e['decl']} {args})"
        for suffix, half, stmt in [("", "", e["stmt"])] + first.halves(e["stmt"]):
            f, v = e["forms"][suffix], verdict(e, suffix)
            f["prac"] = v
            if v in "HX":
                continue
            name = f["third"] = ("p" if v == "P" else "n") + e["id"] + suffix
            if v == "P":
                tac = f"refine {half} sup (by {fine}) (by {fine}) ?_; {known}" if half else known
                fl = "(by fl_sep)" if e["no"] in SEP else "(by fl)"
                out.append(f"theorem {name} (sup : GenX.Supply G) {vars_} {hyps} {plain} : Prac G ({stmt}) := by\n"
                           f"  exact in_prac sup (by {fine}) (by {tac}) {fl}")
            else:
                at = atoms(e)
                nats = " ".join(x for _, x in at.values()) + "".join(" " + n for n in names)
                s = re.sub(r"\b[a-zA-Z]\w*\b", lambda m: f"({at[m[0]][0]} {at[m[0]][1]})" if m[0] in at else m[0], stmt)
                out.append(f"theorem {name} ({nats} : Nat) : ¬ Prac G ({s}) := not_in_prac (by no_ap)")
    out.append("end M2.SectionB.Hist\n")
    text = "\n".join(out)
    return text + "".join(f"\n#print axioms M2.SectionB.Hist.{n}" for n in re.findall(r"^theorem (\w+)", text, re.M)) + "\n"


def table_text(ents):
    buf = io.StringIO()
    out = csv.writer(buf, lineterminator="\n")
    out.writerow(["entry", "part", "statement", "prefix", "in_Hist", "in_HistX", "in_Prac", "in_Stage",
                  "letters_of_the_Prac_verdict", "repetitions_of_9_at_least", "lean_verdicts"])
    for e in ents:
        for suffix, _, stmt in [("", "", e["stmt"])] + first.halves(e["stmt"]):
            f = e["forms"][suffix]
            n, v, h = f["prefix"].count("∃"), f["prac"], f["verdict"]
            out.writerow(["∗" + e["no"], {"": "whole", "_f": "⊃", "_b": "⊂"}[suffix], stmt, f["prefix"] or "none",
                          "yes" if v == "H" else "no", "yes" if v in "HX" else "no", "no" if v == "N" else "yes",
                          "no" if h == "N" else "yes", "atoms" if v == "N" else "any elementary",
                          0 if v == "H" else max(1, n // 2), "; ".join(f[k] for k in ("lean", "second", "third") if k in f)])
    return buf.getvalue()


def main():
    ents = first.entries()
    bad = 0
    for path, text in ((LEAN, lean_text(ents)), (TABLE, table_text(ents))):
        if "--check" in sys.argv:
            with open(path, encoding="utf8", newline="") as f:
                if f.read() != text:
                    print(f"{os.path.relpath(path, ROOT)} differs from what the script writes")
                    bad = 1
        else:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf8", newline="") as f:
                f.write(text)
    for what, some in (("formulas", [f for e in ents for f in e["forms"].values()]), ("whole propositions", [e["forms"][""] for e in ents])):
        n = [sum(f["prac"] == v for f in some) for v in "HXPN"]
        print(f"{len(some)} {what}: {n[0]} in Hist, {n[1]} more in HistX, {n[2]} more in Prac, {n[3]} not in Prac for atomic letters; "
              f"{sum(f['verdict'] != 'N' for f in some)} in Stage")
    return bad


if __name__ == "__main__":
    sys.exit(main())
