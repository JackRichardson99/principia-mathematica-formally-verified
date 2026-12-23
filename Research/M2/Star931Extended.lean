import Research.M2.TraceSoundness

/-
CL-052 · ∗9·31 relative to one extended definitional case (experimental).

∗9·31 (1910 p. 140) is traced in `SectionB.Scope931` up to line (3). The printed
step (3)→(4) cites (∗9·03·02): ∗9·03 applied with the separate operand (∃z).φz,
which is not elementary. The unchanged calculus restricts ∗9·03 (d03) to an
elementary operand, so `Scope931.finish_if_outer03` proves ∗9·31 only from that
one step as a premise. That conditional theorem is kept unchanged as the baseline.

This branch adds the narrowest case, `AtStep.univExist`: a universal on the left
and an existential on the right, the existential kept whole and lifted under the
universal's binder. It is the ∗9·03 shape with an existential p, and nothing
more general. Here:

* `pm931_extended`: ∗9·31 proved relative to the extended case. It is not
  derived in the unchanged calculus.
* `univExist_iff`: the new case is an equivalence at every environment over
  every domain, the empty one included, by classical reasoning. No witness is
  needed.
* `not_d07`, `d07_differs_empty`: the case is not ∗9·07 in disguise. Its target
  differs, and over the empty domain the new case still holds where d07's
  expansion fails.
* `unlifted_semantic`: dropping the lift lets the new binder capture an outer
  index. The wrong reading fails in a model where the case holds.
* `no_interchange`: the case licenses no swap of ∃ and ∀. Over `Bool`,
  ∀y∃z (y = z) holds and ∃z∀y (y = z) fails.

AI-drafted, pending review. Not for merge before Codex's audit.
-/
namespace M2.SectionB.Star931X
open M2 M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport M2.TraceSoundness T F Q
open Scope921 Scope93 Scope931

/-- The printed (3)→(4) as the new case, read backwards from `outer03`. -/
theorem fold03_extended : AtStep outer03 third := AtStep.univExist

/-- ∗9·31, proved relative to the extended scope case `AtStep.univExist`. -/
theorem pm931_extended (hp : G 1 = some (.arr .ind .prop)) (hx : G 0 = some .ind)
    (hy : G 2 = some .ind) : Trace G .original goal931 :=
  finish_if_outer03 hp hx hy (fun t => Trace.context fold03_extended t)

variable {α : Type}

/-- The new case is an equivalence everywhere, with no witness. -/
theorem univExist_iff (σ ρ : Nat → Val α) (a b : Ty) (u w : F) :
    evalF σ (disj (.bind univ a u) (.bind exist b w)) ρ ↔
      evalF σ (.bind univ a (disj u (shift (.bind exist b w)))) ρ := by
  show (∀ v, Realizes a v → evalF σ u (consV v ρ)) ∨ evalF σ (.bind exist b w) ρ ↔
    ∀ v, Realizes a v → (evalF σ u (consV v ρ) ∨ evalF σ (shift (.bind exist b w)) (consV v ρ))
  constructor
  · intro x v hv
    exact x.elim (fun l => .inl (l v hv)) (fun r => .inr ((shift_iff σ ρ v _).mpr r))
  · intro x
    by_cases r : evalF σ (.bind exist b w) ρ
    · exact .inr r
    · exact .inl fun v hv => (x v hv).resolve_right fun s => r ((shift_iff σ ρ v _).mp s)

/-- The new case and ∗9·07 give different targets for the same source. -/
theorem not_d07 (a b : Ty) :
    (.bind univ a (disj q0 (shift (.bind exist b q0))) : F) ≠
      .bind univ a (.bind exist b (disj (shift q0) (insertOuter q0))) := by
  intro h
  cases h

/-- Over the empty domain the new case holds where ∗9·07's expansion fails. -/
theorem d07_differs_empty :
    (evalF yesE (disj (.bind univ .prop q0) (.bind exist .ind q0)) yesE ↔
        evalF yesE (.bind univ .prop (disj q0 (shift (.bind exist .ind q0)))) yesE) ∧
      ¬ (evalF yesE (disj (.bind univ .prop q0) (.bind exist .ind q0)) yesE ↔
        evalF yesE (.bind univ .prop (.bind exist .ind (disj (shift q0) (insertOuter q0)))) yesE) :=
  ⟨univExist_iff yesE yesE .prop .ind q0 q0, d07_empty⟩

def falseAt0 : Nat → Val Unit := fun _ => .truth False
def trueAt0 : Nat → Val Unit := fun _ => .truth True

/-- Without the lift, the outer index 1 of the existential body would be read
    as the universal's own value. The correct case holds and the wrong one fails. -/
theorem unlifted_semantic :
    (evalF falseAt0 (disj (.bind univ .prop q0) (.bind exist .prop (.atom (bound 1)))) trueAt0 ↔
        evalF falseAt0 (.bind univ .prop (disj q0 (shift (.bind exist .prop (.atom (bound 1)))))) trueAt0) ∧
      ¬ (evalF falseAt0 (disj (.bind univ .prop q0) (.bind exist .prop (.atom (bound 1)))) trueAt0 ↔
        evalF falseAt0 (.bind univ .prop (disj q0 (.bind exist .prop (.atom (bound 1))))) trueAt0) :=
  ⟨univExist_iff _ _ _ _ _ _, fun e =>
    match e.mp (.inr ⟨_, .truth True, True.intro⟩) (.truth False) (.truth False) with
    | .inl f => f
    | .inr ⟨_, _, f⟩ => f⟩

/-- No interchange of ∃ and ∀ is licensed: the dependent case separates them. -/
theorem no_interchange :
    (∀ y : Bool, ∃ z : Bool, y = z) ∧ ¬ (∃ z : Bool, ∀ y : Bool, y = z) :=
  dependent_control

end M2.SectionB.Star931X

#print axioms M2.SectionB.Star931X.fold03_extended
#print axioms M2.SectionB.Star931X.pm931_extended
#print axioms M2.SectionB.Star931X.univExist_iff
#print axioms M2.SectionB.Star931X.not_d07
#print axioms M2.SectionB.Star931X.d07_differs_empty
#print axioms M2.SectionB.Star931X.unlifted_semantic
#print axioms M2.SectionB.Star931X.no_interchange
