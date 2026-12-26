#!/usr/bin/env python3
"""CC-134, second round: the propositions of ∗9, ∗10 and ∗11 outside the restricted calculus, in
`HistX` and in `Hist911`, and the least number of repetitions of ∗9 they need.

Takes the entries from scripts/hist_table.py and writes
  Research/M2/HistTable2.lean                     a verdict theorem for each entry and each half, and
  handover/cc-135-2/STAR-9-10-11-CALCULI.csv      the table.
Lean proves every verdict. `--check` writes nothing and fails if either file differs.
"""
import csv, io, os, re, sys
import hist_table as first

ROOT = first.ROOT
LEAN = os.path.join(ROOT, "Research", "M2", "HistTable2.lean")
TABLE = os.path.join(ROOT, "handover", "cc-135-2", "STAR-9-10-11-CALCULI.csv")

HEAD = """import Research.M2.HistTable
import Research.M2.HistRepeat

/-
CC-134, second round · The entries of `HistTable` that are not theorems of the restricted calculus.
Experimental, AI-drafted, pending review by Codex. The statements are the same, with elementary letters.

`f…` : a theorem of `HistX`, so that wider scope definitions are enough.
`g…` : not a theorem of `Hist911`, so that not even generalized ∗9·11 is enough without ∗9·1
       at quantified functions. `Hist911` contains `HistX`.
`_f` and `_b` are the two halves of an equivalence.

Written by `scripts/hist_table_2.py`; Lean checks every line.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X S11B S11 Multi

variable {G : Ctx} {A B : F}

theorem in_histX (sup : GenX.Supply G) (h : Fine G A) (g : GTrace G A) (c : (cnt A).1 ≤ 1) (f : Free A) : HistX G A :=
  (histX_of_free sup _ _ (Nat.le_refl _) h c f (gtrace_valid g)).1
theorem not_in_911 (h : Fine G A) (c : 1 < (cnt A).1) (s : ¬ Shape A) : ¬ Hist911 G A := not_hist911 h.good.nonvac c s
/-- No ∀ under an ∃, computed from the letters. -/
macro "free" : tactic => `(tactic| (simp only [Free, Free', free_apply, cnt, cnt_apply, *]; decide))
/-- Admissible, for three quantifiers of one kind before a matrix. -/
macro "triple" : tactic => `(tactic| repeat' first
  | exact BN.alls (n := 3) (by assumption) | exact BN.alls (n := 3) (bn_rot (by assumption))
  | exact BN.exs (n := 3) (by assumption) | exact BN.exs (n := 3) (bn_rot (by assumption))
  | apply Fine.neg | apply Fine.disj)
macro "one_ex" : tactic => `(tactic| (simp only [cnt, cnt_apply, *]; decide))
/-- **Half of ∗11·7, (∃x, y).φ(x, y) ∨ φ(y, x) .⊃. (∃x, y).φ(x, y)**, is of that form, but its two quantifiers on
    the left stand before a disjunction whose sides both have both variables. -/
theorem not_117_911 {u : F} (hu : B2 G u) (l : Plain u) : ¬ Hist911 G (E2 (u ∨' swap u) ⇒ E2 u) := fun d => by
  have ls : Plain (swap u) := plain_app (s := swapA) ⟨fun _ => True.intro, fun | 0 | 1 | _+2 => True.intro⟩ l
  have i : GenX.Uses 0 (swap u) := uses_swap0 hu.o
  have o : GenX.Uses 1 (swap u) := uses_swap1 hu.i
  have c := cnt_plain l
  have cs := cnt_plain ls
  have e : inner (E2 (u ∨' swap u)) = E2 (u ∨' swap u) := by
    simp only [inner, inner_plain l, inner_plain ls, sink, go, GenX.Uses, hu.i, i, hu.o, true_or, ite_true]
  have e' : inner (E2 u) = sink exist .ind (sink exist .ind u) := by simp only [inner, inner_plain l]
  have n : (cnt (inner (E2 u))).1 = 2 := by
    have v : NonVac (E2 u) := (hu.bn.exs (n := 2)).good.nonvac
    rw [cnt_inner v]; simp only [cnt, c]
  rcases hist911_form d with k | ⟨_, k⟩
  · have k : (cnt (inner (E2 (u ∨' swap u)))).2 + (cnt (inner (E2 u))).1 ≤ 1 := k
    omega
  · have k : _ ∧ 2 * (cnt (inner (E2 u))).1 ≤ _ ∧ (2 * (cnt (inner (E2 u))).1 < (cnt (inner (E2 (u ∨' swap u)))).1 + 2 ∨ IsOr (inner (E2 (u ∨' swap u)))) := k
    rw [n, e] at k
    rcases k.2.2 with h | ⟨_, _, h⟩
    · simp only [cnt, c, cs] at h; omega
    · cases h
"""


def lean_text(ents):
    first.lean_text(ents)      # fills in the prefixes and verdicts
    out = [HEAD]
    for e in ents:
        extra = ["ou : GenX.Uses 0 u"] if e["no"] in ("9·1", "10·24") else []
        args = re.sub(r"(^| )_", r"\1", " ".join(h.split(" : ")[0].split()[0] for h in e["hyps"]))
        hyps = " ".join(f"({h.lstrip('_')})" for h in e["hyps"] + extra)
        letters = [m[1] for h in e["hyps"] if (m := re.match(r"h\w+ : (?:Fine G|Body G|B2 G|BN G 3) (\w+)$", h))]
        names = [m[1] for h in e["hyps"] if (m := re.match(r"h\w : G (\w) =", h))]
        vars_ = "{" + " ".join(letters) + " : F}" + (" {" + " ".join(names) + " : Nat}" if names else "")
        plain = " ".join(f"(l{v} : Plain {v})" for v in letters)
        cnt = " ".join(f"have e{v} := cnt_plain l{v};" for v in letters)
        fre = " ".join(f"have f{v} := free_plain l{v}; have a{v} := f{v}.1; have b{v} := f{v}.2;" for v in letters)
        fine = "fine2" if e["decl"].startswith("S11.") else "fine"
        if e["no"] in ("11·21", "11·24", "11·27"):
            fine = "triple"
        known = f"first | known ({e['decl']} sup {args}) | known ({e['decl']} {args})"
        for suffix, half, stmt in [("", "", e["stmt"])] + first.halves(e["stmt"]):
            f = e["forms"][suffix]
            if f["verdict"] == "H":
                continue
            name = ("g" if f["prefix"].count("∃") > 1 else "f") + e["id"] + suffix
            f["second"] = name
            head = f"theorem {name} (sup : GenX.Supply G) {vars_} {hyps} {plain} : "
            if name[0] == "f":
                tac = f"refine {half} sup (by {fine}) (by {fine}) ?_; {known}" if half else known
                out.append(f"{head}HistX G ({stmt}) := by\n  {cnt} {fre}\n  exact in_histX sup (by {fine}) (by {tac}) (by one_ex) (by free)")
            elif e["no"] == "9·3":
                out.append(f"theorem {name} {vars_} (ou : GenX.Uses 0 u) {plain} : ¬ Hist911 G ({stmt}) := not_93_911 ou lu")
            elif (e["no"], suffix) == ("11·7", "_f"):      # of the form of ∗9·11, done by hand
                out.append(f"theorem {name} {vars_} {re.sub(r'[(](?=[a-z])', '(_', hyps)} {plain} : ¬ Hist911 G ({stmt}) := by\n"
                           f"  exact not_117_911 _hu lu")
            else:
                # the hypotheses are found by `fine`; underscores, since some are not needed
                head = f"theorem {name} {vars_} {re.sub(r'[(](?=[a-z])', '(_', hyps)} {plain} : "
                out.append(f"{head}¬ Hist911 G ({stmt}) := by\n  {cnt} exact not_in_911 (by {fine}) (by two_ex) (by no_shape)")
    out.append("end M2.SectionB.Hist\n")
    text = "\n".join(out)
    return text + "".join(f"\n#print axioms M2.SectionB.Hist.{n}" for n in re.findall(r"^theorem (\w+)", text, re.M)) + "\n"


def table_text(ents):
    buf = io.StringIO()
    out = csv.writer(buf, lineterminator="\n")
    out.writerow(["entry", "part", "statement_elementary_letters", "prefix", "in_Hist", "in_Stage", "in_HistX",
                  "in_Hist911", "repetitions_of_9_at_least", "lean_verdicts"])
    for e in ents:
        for suffix, _, stmt in [("", "", e["stmt"])] + first.halves(e["stmt"]):
            f = e["forms"][suffix]
            n = f["prefix"].count("∃")
            v = f["verdict"]
            x = "yes" if n <= 1 else "no"
            least = 0 if v == "H" else max(1, n // 2)     # 2n+1 ≥ the number of ∃, by rep_cnt
            out.writerow(["∗" + e["no"], {"": "whole", "_f": "⊃", "_b": "⊂"}[suffix], stmt, f["prefix"] or "none",
                          "yes" if v == "H" else "no", "no" if v == "N" else "yes", x, x, least,
                          "; ".join([f["lean"]] + ([f["second"]] if "second" in f else []))])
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
    forms = [f for e in ents for f in e["forms"].values()]
    print(f"{len(forms)} formulas: {sum(f['verdict'] == 'H' for f in forms)} in Hist, "
          f"{sum(f.get('second', '-')[0] == 'f' for f in forms)} more in HistX, "
          f"{sum(f.get('second', '-')[0] == 'g' for f in forms)} not in Hist911")
    return bad


if __name__ == "__main__":
    sys.exit(main())
