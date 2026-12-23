import Research.M2.SectionB

/-
CL-140 · Where substitution for proposition and predicate names stops.
Experimental status: AI-drafted, pending review by Codex.

Level 1 (a name for a name of the same type) is `RenameGen.Trace.rename_any`.
The controls below locate the first obstacle at each higher level; none of
them is a positive substitution theorem, and none is claimed.

* `witness_obstruction` (levels 2 and 3, a term for a name): the rules `pm91`
  and `pm101` take a *name* as witness. After a compound term t is put for the
  witness name, the instance is not an instance of the rule at any name, so the
  rule cannot simply be reapplied. A substitution theorem needs either a
  derived term-witness rule or a record that the substituted names are never
  witnesses.
* `plain_obstruction` (levels 4 and 5, a formula for a name): the
  propositional rules take only quantifier-free (`Plain`) instances. A
  quantified formula put for a proposition name leaves the instance outside
  every propositional rule.
* No Lean control is given for the last point: there is no formula-level
  abstraction in this syntax, so a predicate name cannot be replaced by an
  arbitrary propositional function (a formula with an individual slot); a
  predicate is a term applied to a term.
-/
namespace M2.SectionB.SubstLevels
open T F Q

/-- The body f(slot) with the predicate name 5. -/
abbrev body5 : F := .atom (app (free 5) (bound 0))

/-- A compound individual term: g applied to x (names 6 and 7). -/
abbrev compound : T := app (free 6) (free 7)

theorem witness_obstruction : ∀ z, instantiateF (free z) body5 ≠ instantiateF compound body5 := by
  intro z h
  injection h with h1
  injection h1 with _ h2
  cases h2

/-- The ∗2·1-shaped instance at a quantified formula is not `Plain`, so `pm21`
    does not apply to it directly. -/
theorem plain_obstruction : ¬ Plain (disj (.neg (.bind univ .ind body5)) (.bind univ .ind body5)) :=
  fun h => h.2

end M2.SectionB.SubstLevels

#print axioms M2.SectionB.SubstLevels.witness_obstruction
#print axioms M2.SectionB.SubstLevels.plain_obstruction
