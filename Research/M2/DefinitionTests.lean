import Research.M2.ExistentialImport

/-
CL-033 · Regression controls for the eight quantified definitions d01–d08.

Each control takes a plausible wrong reading of one definition and checks that
`SectionB.Expands` rejects it, for the intended reason. Syntactic controls go
through `expansion_unique`, so the reason is always the same: the step has
exactly one expansion and the wrong reading differs from it. Semantic controls
evaluate the wrong reading and the correct one in the same model, so the
correct one holds there and the wrong one does not.

Readings covered: the wrong quantifier in ∗9·01/∗9·02, a lost negation, a
missing lift of the separate disjunct (capture of an outer index), d03 applied
to a quantified operand, the wrong side in d04 and d06, the wrong prefix order
in d07/d08, and a missing `insertOuter` (capture inside two binders).

The definitions stay definitions here: nothing below adds an Expands case or a
Trace rule. AI-drafted, pending review.
-/
namespace M2.DefinitionTests
open M2 M2.SectionB M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport T F Q

/-- A body that reads its own binder, and one that reads one binder further out. -/
abbrev b0 : F := .atom (bound 0)
abbrev b1 : F := .atom (bound 1)

/-! ### Syntactic controls -/

/-- ∗9·01 turns the universal into an existential. -/
theorem d01_wrong_quantifier (a : Ty) :
    ¬ Expands (.neg (.bind univ a q0)) (.bind univ a (.neg q0)) := fun h => by
  have e := expansion_unique (Expands.d01 (a := a) (p := q0)) h
  cases e

/-- ∗9·01 keeps the negation inside. -/
theorem d01_lost_negation (a : Ty) :
    ¬ Expands (.neg (.bind univ a q0)) (.bind exist a q0) := fun h => by
  have e := expansion_unique (Expands.d01 (a := a) (p := q0)) h
  cases e

/-- ∗9·02 turns the existential into a universal. -/
theorem d02_wrong_quantifier (a : Ty) :
    ¬ Expands (.neg (.bind exist a q0)) (.bind exist a (.neg q0)) := fun h => by
  have e := expansion_unique (Expands.d02 (a := a) (p := q0)) h
  cases e

/-- ∗9·03 lifts the separate disjunct. Without the lift its index is captured. -/
theorem d03_unlifted (a : Ty) :
    ¬ Expands (disj (.bind univ a q0) b0) (.bind univ a (disj q0 b0)) := fun h => by
  have e := expansion_unique (Expands.d03 (a := a) (p := q0) (r := b0) True.intro) h
  cases e

/-- d03 does not apply to a quantified separate operand. -/
theorem d03_not_quantified (a b : Ty) :
    ¬ Expands (disj (.bind univ a q0) (.bind univ b q0))
      (.bind univ a (disj q0 (shift (.bind univ b q0)))) := fun h => by
  cases h with
  | d03 hp => exact hp

/-- ∗9·04 keeps the separate disjunct on the left. -/
theorem d04_wrong_side (a : Ty) :
    ¬ Expands (disj q0 (.bind univ a b0)) (.bind univ a (disj b0 (shift q0))) := fun h => by
  have e := expansion_unique (Expands.d04 (a := a) (p := b0) (r := q0) True.intro) h
  cases e

/-- ∗9·05 lifts the separate disjunct. -/
theorem d05_unlifted (a : Ty) :
    ¬ Expands (disj (.bind exist a q0) b0) (.bind exist a (disj q0 b0)) := fun h => by
  have e := expansion_unique (Expands.d05 (a := a) (p := q0) (r := b0) True.intro) h
  cases e

/-- ∗9·06 keeps the separate disjunct on the left. -/
theorem d06_wrong_side (a : Ty) :
    ¬ Expands (disj q0 (.bind exist a b0)) (.bind exist a (disj b0 (shift q0))) := fun h => by
  have e := expansion_unique (Expands.d06 (a := a) (p := b0) (r := q0) True.intro) h
  cases e

/-- ∗9·07 prints the prefix (x):(∃y), universal outside. -/
theorem d07_wrong_order (a b : Ty) :
    ¬ Expands (disj (.bind univ a q0) (.bind exist b q0))
      (.bind exist b (.bind univ a (disj (insertOuter q0) (shift q0)))) := fun h => by
  have e := expansion_unique (Expands.d07 (a := a) (b := b) (p := q0) (r := q0)) h
  cases e

/-- ∗9·08 prints the same prefix (x):(∃y), though the existential is written first. -/
theorem d08_wrong_order (a b : Ty) :
    ¬ Expands (disj (.bind exist b q0) (.bind univ a q0))
      (.bind exist b (.bind univ a (disj (shift q0) (insertOuter q0)))) := fun h => by
  have e := expansion_unique (Expands.d08 (a := a) (b := b) (p := q0) (r := q0)) h
  cases e

/-- In d07 the existential body must skip the new universal binder. -/
theorem d07_capture (a b : Ty) :
    ¬ Expands (disj (.bind univ a q0) (.bind exist b b1))
      (.bind univ a (.bind exist b (disj (shift q0) b1))) := fun h => by
  have e := expansion_unique (Expands.d07 (a := a) (b := b) (p := q0) (r := b1)) h
  cases e

/-- The same in d08. -/
theorem d08_capture (a b : Ty) :
    ¬ Expands (disj (.bind exist b b1) (.bind univ a q0))
      (.bind univ a (.bind exist b (disj b1 (shift q0)))) := fun h => by
  have e := expansion_unique (Expands.d08 (a := a) (b := b) (p := q0) (r := b1)) h
  cases e

/-! ### Semantic controls

Each pair is read in one model. The correct expansion is an equivalence
there and the wrong reading is not. -/

def falseAt0 : Nat → Val Unit := fun _ => .truth False
def trueAt0 : Nat → Val Unit := fun _ => .truth True

/-- ∗9·01 with a universal: over the empty domain the correct reading holds,
    the wrong one fails. -/
theorem d01_semantic :
    (evalF yesE (.neg (.bind univ .ind q0)) yesE ↔ evalF yesE (.bind exist .ind (.neg q0)) yesE) ∧
      ¬ (evalF yesE (.neg (.bind univ .ind q0)) yesE ↔ evalF yesE (.bind univ .ind (.neg q0)) yesE) :=
  ⟨d01_iff yesE yesE .ind q0, fun e =>
    e.mpr (fun _ hv => by cases hv with | obj x => exact x.elim) (fun _ _ => True.intro)⟩

/-- d03 without the lift: the outer index is captured by the new binder. -/
theorem d03_semantic :
    (evalF falseAt0 (disj (.bind univ .prop q0) b0) trueAt0 ↔
        evalF falseAt0 (.bind univ .prop (disj q0 (shift b0))) trueAt0) ∧
      ¬ (evalF falseAt0 (disj (.bind univ .prop q0) b0) trueAt0 ↔
        evalF falseAt0 (.bind univ .prop (disj q0 b0)) trueAt0) :=
  ⟨d03_iff falseAt0 trueAt0 .prop q0 b0 True.intro, fun e =>
    match e.mp (.inr True.intro) (.truth False) (.truth False) with
    | .inl f => f
    | .inr f => f⟩

/-- d07 without `insertOuter`: the existential body reads the universal's value. -/
theorem d07_semantic :
    ¬ (evalF falseAt0 (disj (.bind univ .prop q0) (.bind exist .prop b1)) trueAt0 ↔
        evalF falseAt0 (.bind univ .prop (.bind exist .prop (disj (shift q0) b1))) trueAt0) := fun e =>
  match e.mp (.inr ⟨_, .truth True, True.intro⟩) (.truth False) (.truth False) with
  | ⟨_, _, .inl f⟩ => f
  | ⟨_, _, .inr f⟩ => f

end M2.DefinitionTests

#print axioms M2.DefinitionTests.d01_wrong_quantifier
#print axioms M2.DefinitionTests.d01_lost_negation
#print axioms M2.DefinitionTests.d02_wrong_quantifier
#print axioms M2.DefinitionTests.d03_unlifted
#print axioms M2.DefinitionTests.d03_not_quantified
#print axioms M2.DefinitionTests.d04_wrong_side
#print axioms M2.DefinitionTests.d05_unlifted
#print axioms M2.DefinitionTests.d06_wrong_side
#print axioms M2.DefinitionTests.d07_wrong_order
#print axioms M2.DefinitionTests.d08_wrong_order
#print axioms M2.DefinitionTests.d07_capture
#print axioms M2.DefinitionTests.d08_capture
#print axioms M2.DefinitionTests.d01_semantic
#print axioms M2.DefinitionTests.d03_semantic
#print axioms M2.DefinitionTests.d07_semantic
