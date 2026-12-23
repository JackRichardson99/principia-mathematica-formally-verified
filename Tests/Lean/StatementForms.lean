/-
Unexpanded statement forms of ∗3·1 and ∗3·11 (Section A review, item H1).

∗3·1 and ∗3·11 (Vol. I, p. 116) state the two directions of ∗3·01 with the
abbreviation p.q on one side and its expansion ∼(∼p ∨ ∼q) on the other. Both are
proved by ∗2·08, so a statement that unfolds p.q on both sides is definitionally
equal and still type-checks. Unfolding would erase the editorial distinction.

`scripts/check_statement_forms.sh` runs this file against Challenge and Solution
separately, prepending `import Lean` and the module import. Each check compares
the stored type of the theorem with the expected expression without unfolding
(`Expr.eqv`), so `PM_3_01` must appear as a constant exactly where printed.

AI-drafted, pending review. This checks the Lean statements, not the printed page.
-/
open Lean Elab Term Meta

/-- The stored type of `decl` must equal the elaborated `expected` without unfolding. -/
def statementForm (decl : Name) (expected : Syntax) : TermElabM Unit := do
  let some info := (← getEnv).find? decl | throwError "form: missing {decl}"
  let e ← instantiateMVars (← elabTerm expected none)
  unless info.type.eqv e do
    throwError "form: statement of {decl} differs:{indentExpr info.type}\nexpected{indentExpr e}"

open Principia Principia.Formula

-- ∗3·1, p. 116. ⊢: p.q .⊃. ∼(∼p ∨ ∼q)
run_elab statementForm ``Principia.PM_3_1 (← `(∀ p q : Formula, Derives (imp (PM_3_01 p q) (neg (disj (neg p) (neg q))))))
-- ∗3·11, p. 116. ⊢: ∼(∼p ∨ ∼q) .⊃. p.q
run_elab statementForm ``Principia.PM_3_11 (← `(∀ p q : Formula, Derives (imp (neg (disj (neg p) (neg q))) (PM_3_01 p q))))
