#!/usr/bin/env python3
"""Regression controls for the ramified calculus M3 (CC-043, CC-065, CC-090, CC-120, CC-167).

Each control names a defect D as a Lean proposition and checks two things:
  baseline  the calculus as it stands proves ¬ D;
  mutant    with one definition changed as shown, D itself becomes provable.
So the guard is not idle: the change it guards against is one it would notice.
A mutant is compiled from a changed copy of one source file in a temporary
directory. Other theorems of that file may break; only the proof of D is judged,
and it must not depend on `sorryAx`.

The last controls check the checkers: a wrong axiom record, a recorded theorem
that is missing, and a wrong theory in the reducibility register are rejected.
Run after `check_cc012.py`, which builds the modules.
"""
import os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
M3 = os.path.join(ROOT, "Research", "M3")
OPEN = """
namespace M3.Regression
open M3 M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q
"""
CTX = "abbrev G0 (n : Nat) : RCtx := fun i => if i = 0 then some (one .ind n) else none\n"
# name, module, original text, changed text, defect D, proof of ¬D now, proof of D in the mutant
CONTROLS = [
    ("improper order assignment", "RamifiedTypes",
     "WFA as ∧ maxOrder as < n", "WFA as ∧ maxOrder as ≤ n",
     "WF (.pred (.cons (.pred (.cons .ind .nil) 1) .nil) 1)",
     "improper_order (a := one .ind 1) (Nat.le_refl 1)",
     "⟨⟨⟨⟨trivial, trivial⟩, by decide⟩, trivial⟩, by decide⟩"),
    ("accidental cumulative typing", "RamifiedCalculus",
     "  | idx {B i a} : B i = some a → RHas G B (bound i) a\n",
     "  | idx {B i a} : B i = some a → RHas G B (bound i) a\n  | up {B t r n m} : RHas G B t (.pred r n) → n ≤ m → RHas G B t (.pred r m)\n",
     "RHas (G0 1) rnil (free 0) (one .ind 2)",
     "fun h => absurd (no_reclassification (.var (y := 0) rfl : RHas (G0 1) rnil (free 0) (one .ind 1)) h) (by decide)",
     ".up (n := 1) (.var rfl) (by decide)"),
    ("unjustified order lowering", "RamifiedCalculus",
     "  | idx {B i a} : B i = some a → RHas G B (bound i) a\n",
     "  | idx {B i a} : B i = some a → RHas G B (bound i) a\n  | down {B t r n m} : RHas G B t (.pred r n) → m ≤ n → RHas G B t (.pred r m)\n",
     "RHas (G0 2) rnil (free 0) (one .ind 1)",
     "no_downgrade (m := 2) rfl (by decide)",
     ".down (n := 2) (.var rfl) (by decide)"),
    ("comprehension over a bound variable of too high order", "RamifiedCalculus",
     "max (order a + 1) (ordF G (rpush a B) p)", "max (order a) (ordF G (rpush a B) p)",
     "Admissible (G0 1) .ind 1 (.bind exist (one .ind 1) (.atom (app (bound 0) (bound 1))))",
     "invalid_comprehension (Nat.le_refl 1)",
     "⟨⟨⟨trivial, trivial⟩, by decide⟩, ⟨⟨⟨trivial, trivial⟩, by decide⟩, 1, .ap (.idx rfl) (.idx rfl)⟩, by decide⟩"),
    ("comprehension over a parameter of too high order", "RamifiedCalculus",
     "ord : ordF G (rpush a rnil) p ≤ n", "ord : ordF G (rpush a rnil) p ≤ n + 1",
     "Admissible (G0 2) .ind 1 (.atom (app (free 0) (bound 0)))",
     "invalid_parameter (m := 2) rfl (by decide)",
     "⟨⟨⟨trivial, trivial⟩, by decide⟩, ⟨2, .ap (.var rfl) (.idx rfl)⟩, by decide⟩"),
    ("reducibility hidden in theory A", "Reducibility",
     "abbrev ThA (G : RCtx) := Theory G false false", "abbrev ThA (G : RCtx) := Theory G true false",
     "RTrace (G0 2) (ThA (G0 2)) (pm121 .ind 0)",
     "A_not_unary (n := 2) rfl (by decide)",
     ".ax (.inr (.inl ⟨rfl, .mk (n := 2) rfl⟩))"),
    ("vacuous semantic hypothesis", "RamifiedCalculus",
     "  ∀ i a, G i = some a → ∃ v : Dom α (erase a), S a v ∧ σ i = some ⟨erase a, v⟩\n",
     "  (∀ i a, G i = some a → ∃ v : Dom α (erase a), S a v ∧ σ i = some ⟨erase a, v⟩) ∧ False\n",
     "∀ σ, ¬ RMod (α := Bool) (fun _ _ => True) (G0 1) σ",
     "fun h => (full_model (G := G0 1) true).elim fun σ m => h σ fun i b e => (m i b e).imp fun _ k => ⟨trivial, k.2⟩",
     "fun _ m => m.2"),
    ("non-predicative apparent variable in the restricted fragment", "RestrictedVariables",
     "  | .bind _ a p => Predicative a ∧ PBound p\n", "  | .bind _ a p => WF a ∧ PBound p\n",
     "PBound (.bind exist (one .ind 2) (.atom (app (bound 0) (free 0))))",
     "fun h => absurd h.1.2 (by decide)",
     "⟨⟨⟨trivial, trivial⟩, by decide⟩, trivial⟩"),
    ("quantified expression counted as a matrix", "MatrixPredicativity",
     "  | .bind _ _ _ => False\n\n/-- Strict", "  | .bind _ _ p => Matrix p\n\n/-- Strict",
     "Matrix (.bind exist .ind (.atom (bound 0)))",
     "id", "trivial"),
    ("reducibility hidden in comprehension at every arity", "Symmetry",
     "ord : ordF G (pushN as rnil) p ≤ n\n", "ord : ordF G (pushN as rnil) p ≤ n + 1\n",
     "AdmissibleN (G0 2) (.cons .ind .nil) 1 (.atom (app (free 0) (bound 0)))",
     "fun h => absurd h.ord (by decide)",
     "⟨⟨⟨trivial, trivial⟩, by decide⟩, ⟨2, .ap (.var rfl) (.idx rfl)⟩, by decide⟩"),
    ("function variable bound in the first-order language", "FirstOrder",
     "  | .bind _ a p => a = .ind ∧ IndB p\n", "  | .bind _ _ p => IndB p\n",
     "IndB (.bind univ (one .ind 1) (.atom (bound 0)))",
     "fun h => by cases h.1", "trivial"),
    ("∗12·1 for every expression under the name of the function-letter form", "Historical",
     "  | .letters => HRed G\n", "  | .letters => ERed G\n",
     "RedAx (G0 2) .letters 1 (compN (.cons .ind .nil) 1 (.neg (.atom (app (free 0) (bound 0)))))",
     "fun h => by\n    generalize e : compN (.cons .ind .nil) 1 (.neg (.atom (app (free 0) (bound 0)))) = u at h\n"
     "    cases h with\n    | mk l a k => injection e with _ e1 e2; injection e1 with e3 _; subst e3; injection e2 with _ _ e2; simp [allN, rapply] at e2",
     ".mk rfl ⟨trivial, trivial⟩ ⟨2, .ap (.var rfl) (.idx rfl)⟩ trivial"),
    ("strict comprehension at a quantified expression", "Historical",
     "PredicativeA as → Matrix p → HMat G", "PredicativeA as → PBound p → HMat G",
     "HMat (G0 1) (compN (.cons .ind .nil) 1 (.bind exist .ind (.atom (app (free 0) (bound 0)))))",
     "fun h => by\n    generalize e : compN (.cons .ind .nil) 1 (.bind exist .ind (.atom (app (free 0) (bound 0)))) = u at h\n"
     "    cases h with\n    | @mk as p l a k => injection e with _ e1 e2; injection e1 with e3 _; subst e3; injection e2 with _ _ e2; cases p with | bind => exact k | _ => simp [allN, rapply] at e2",
     ".mk ⟨⟨⟨trivial, trivial⟩, by decide⟩, ⟨trivial, 1, .ap (.var rfl) (.idx rfl)⟩, by decide⟩ ⟨trivial, trivial⟩ ⟨trivial, trivial⟩"),
    ("description without the condition of uniqueness", "Descriptions",
     ".ex a (.conj (isThe a (elim φ)) (elim ψ))\n", ".ex a (.conj (elim φ) (elim ψ))\n",
     "elim (.scope .ind (.base (.atom (app (free 0) (bound 0)))) (.base (.atom (bound 0)))) = .ex .ind (.conj (.atom (app (free 0) (bound 0))) (.atom (bound 0)))",
     "fun h => by cases h", "rfl"),
    ("arguments of any order allowed under the name of the hereditary restriction", "RamifiedTypes",
     "PredicativeA as ∧ n = maxOrder as + 1", "True ∧ n = maxOrder as + 1",
     "Predicative (.pred (.cons (.pred (.cons .ind .nil) 2) .nil) 3)",
     "fun h => absurd h.1.1.2 (by decide)", "⟨trivial, by decide⟩"),
    ("class symbol without the condition φ!x .≡ₓ. ψx", "Classes",
     ".bind .exist (cl as) (.conj (allD as (.iff (.base (cv as)) (dapply (undN (lenA as) weak) (celim ψ)))) (celim f))\n",
     ".bind .exist (cl as) (celim f)\n",
     "cel (.cls (.cons .ind .nil) (.base (.atom (app (free 0) (bound 0)))) (.base (.atom (app (bound 0) (free 1))))) = .ex (cl (.cons .ind .nil)) (.atom (app (bound 0) (free 1)))",
     "fun h => by cases h", "rfl"),
    ("capture of a variable when a class symbol is eliminated", "Classes",
     ".bind .exist (cl as) (.conj (allD as (.iff (.base (cv as)) (dapply (undN (lenA as) weak) (celim ψ)))) (celim f))\n",
     ".bind .exist (cl as) (.conj (allD as (.iff (.base (cv as)) (celim ψ))) (celim f))\n",
     "cel (.cls (.cons .ind .nil) (.base (.atom (app (bound 1) (bound 0)))) (.base (.atom (app (bound 0) (free 1))))) = .ex (cl (.cons .ind .nil)) (.conj (.all .ind (.iff (.atom (app (bound 1) (bound 0))) (.atom (app (bound 1) (bound 0))))) (.atom (app (bound 0) (free 1))))",
     "fun h => by cases h", "rfl"),
    ("arguments of a relation reversed when its symbol is eliminated", "Classes",
     "abbrev cv (as : Args) : RF := .atom (sp (lenA as) (bound (lenA as)))\n",
     "abbrev cv (as : Args) : RF := .atom (match as with | .cons _ (.cons _ .nil) => app (app (bound 2) (bound 0)) (bound 1) | _ => sp (lenA as) (bound (lenA as)))\n",
     "cel (.cls (.cons .ind (.cons .ind .nil)) (.base (.atom (app (app (bound 2) (bound 1)) (bound 0)))) (.base (.atom (app (app (bound 0) (free 1)) (free 2))))) = .ex (cl (.cons .ind (.cons .ind .nil))) (.conj (.all .ind (.all .ind (.iff (.atom (app (app (bound 2) (bound 0)) (bound 1))) (.atom (app (app (bound 3) (bound 1)) (bound 0)))))) (.atom (app (app (bound 0) (free 1)) (free 2))))",
     "fun h => by cases h", "rfl"),
    ("relation symbol eliminated as if it were a class symbol, with one variable to pass and not two", "Classes",
     ".bind .exist (cl as) (.conj (allD as (.iff (.base (cv as)) (dapply (undN (lenA as) weak) (celim ψ)))) (celim f))\n",
     ".bind .exist (cl as) (.conj (allD as (.iff (.base (cv as)) (dapply (undN 1 weak) (celim ψ)))) (celim f))\n",
     "cel (.cls (.cons .ind (.cons .ind .nil)) (.base (.atom (app (app (bound 2) (bound 1)) (bound 0)))) (.base (.atom (app (app (bound 0) (free 1)) (free 2))))) = .ex (cl (.cons .ind (.cons .ind .nil))) (.conj (.all .ind (.all .ind (.iff (.atom (app (app (bound 2) (bound 1)) (bound 0))) (.atom (app (app (bound 3) (bound 2)) (bound 0)))))) (.atom (app (app (bound 0) (free 1)) (free 2))))",
     "fun h => by cases h", "rfl"),
]


def lean(text):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "Control.lean")
        with open(p, "w", encoding="utf8") as f:
            f.write(text)
        r = subprocess.run(["lake", "env", "lean", p], cwd=ROOT, capture_output=True, text=True)
    out = r.stdout + r.stderr
    m = re.search(r"'M3\.Regression\.result' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", out)
    return bool(m) and "sorryAx" not in m.group(0), out


def result(head, prop, proof):
    return head + OPEN + CTX + f"theorem result : {prop} :=\n  {proof}\nend M3.Regression\n#print axioms M3.Regression.result\n"


def control(c):
    name, module, old, new, defect, guard, exploit = c
    with open(os.path.join(M3, module + ".lean"), encoding="utf8") as f:
        src = f.read()
    if src.count(old) != 1:
        return [f"{name}: the guarded definition is no longer found once in {module}.lean; review the control"]
    ctx = CTX if module != "RamifiedTypes" else ""
    head = src if module != "RamifiedTypes" else src + "\nabbrev M3.one (a : M3.RTy) (n : Nat) : M3.RTy := .pred (.cons a .nil) n\nabbrev M3.RCtx := Nat → Option M3.RTy\n"
    good, out = lean(result("import Research.M3.Audit\nimport Research.M3.ModelAudit\nimport Research.M3.Descriptions\nimport Research.M3.Classes\n", f"¬ ({defect})", guard))
    bad = [] if good else [f"{name}: the baseline no longer refutes the defect\n{out[:1500]}"]
    if lean(result(head, defect, exploit))[0]:
        bad.append(f"{name}: the defect is provable in the calculus as it stands")
    caught, out = lean(result(head.replace(old, new), defect, exploit))
    if not caught:
        bad.append(f"{name}: the mutant does not show the defect, so the control is idle\n{out[-1500:]}")
    return bad


def checkers():
    sys.path.insert(0, os.path.join(ROOT, "scripts"))
    import check_cc012, reducibility_dependencies as rd
    bad = []
    rec = {"M3.t": {"axioms": "propext"}}
    if check_cc012.compare(rec, {"M3.t": "propext"}):
        bad.append("axiom record: a correct record is rejected")
    for what, r, s in [("a different axiom list", rec, {"M3.t": "none"}), ("a missing theorem", rec, {}),
                       ("an unrecorded theorem", {}, {"M3.t": "none"}),
                       ("a new axiom", {"M3.t": {"axioms": "M3.bad"}}, {"M3.t": "M3.bad"}),
                       ("sorryAx", {"M3.t": {"axioms": "sorryAx"}}, {"M3.t": "sorryAx"})]:
        if not check_cc012.compare(r, s):
            bad.append(f"axiom record: {what} is not caught")
    found = rd.scan()
    rd.rows(found)
    for what, t, claim in [("a proof of a refuted claim in theory A", "star13_101", [("A", "+", "")]),
                           ("reducibility as a hypothesis", "star13_16", [("A", "+", "contains ∗12·1")]),
                           ("a countermodel theorem that is gone", "star13_101_needs_reducibility", []),
                           ("a claim in an unknown theory", "star13_15", [("other:M3.X", "+", "")])]:
        try:
            rd.rows({**found, t: claim})
            bad.append(f"reducibility register: {what} is not caught")
        except SystemExit:
            pass
    return bad


def main():
    with ThreadPoolExecutor(os.cpu_count() or 2) as pool:
        bad = [b for r in pool.map(control, CONTROLS) for b in r]
    bad += checkers()
    if bad:
        print("\n".join(bad))
        return 1
    print(f"{len(CONTROLS)} defects refuted in the calculus and exhibited by a mutant; 9 wrong records rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main())
