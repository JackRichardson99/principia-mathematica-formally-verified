/-
Fixed statements for the six metatheory declarations in Solution.lean (review item M3).

`verification/section-a-controls` (30d2209) made these comparator targets by copying
them into Challenge.lean. This file fixes the same statements without changing the
Challenge/Solution interface: `scripts/check_section_a_controls.sh` runs it against
Solution, prepending `import Lean` and `import Solution`, and compares each stored
type with the expected expression without unfolding (`Expr.eqv`).

Modern controls with no historical credit. AI-drafted, pending review.
-/
open Lean Elab Term Meta

def statementForm (decl : Name) (expected : Syntax) : TermElabM Unit := do
  let some info := (← getEnv).find? decl | throwError "form: missing {decl}"
  let e ← instantiateMVars (← elabTerm expected none)
  unless info.type.eqv e do
    throwError "form: statement of {decl} differs:{indentExpr info.type}\nexpected{indentExpr e}"

open Principia Principia.Formula

-- Substitution is admissible (p. 102).
run_elab statementForm ``Principia.instantiate (← `(∀ (σ : Nat → Formula) {a : Formula}, Derives a → Derives (substF σ a)))
-- ∗1·01 under the comparison interpretation.
run_elab statementForm ``Principia.bridge (← `(∀ (v : Nat → Prop) (p q : Formula), holds v (imp p q) ↔ (holds v p → holds v q)))
-- Soundness of the elementary fragment.
run_elab statementForm ``Principia.sound (← `(∀ (v : Nat → Prop) {a : Formula}, Derives a → holds v a))
-- ∗2·08 read through the interpretation.
run_elab statementForm ``Principia.identityInterpretation (← `(∀ (v : Nat → Prop) (p : Formula), holds v p → holds v p))
-- No formula is asserted together with its negation.
run_elab statementForm ``Principia.consistent (← `(∀ p : Formula, ¬(Derives p ∧ Derives (neg p))))
-- A bare elementary proposition is not asserted.
run_elab statementForm ``Principia.not_derives_var (← `(∀ i : Nat, ¬Derives (var i)))
