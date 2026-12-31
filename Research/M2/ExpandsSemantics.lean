import Research.M2.Soundness
/-
CL-016/017 · Truth of the `SectionB.Expands` steps d01–d08 (which SectionB.lean reads as
the definitions ∗9·01–∗9·08) under
`Soundness.evalF`.

`expands_iff` shows each expansion step relates two formulas with the same truth
value, provided every existential standing directly as a disjunct of the source
has a realized type (`LeftEx`, `RightEx`). ∗9·05 to ∗9·08 use this; ∗9·01 to ∗9·04
need no witness.
`empty_breaks_d05` shows the condition is needed: with no individuals, a ∗9·05
step joins a true formula to a false one.

The proofs use classical reasoning (`Classical.byCases`, `Classical.byContradiction`),
so `expands_iff` depends on `propext`, `Classical.choice` and `Quot.sound`, the three
axioms the comparator permits. The other four declarations are axiom-free. This is modern
semantics, not a reading of PM. AI-drafted, pending review.
-/
namespace M2.ExpandsSemantics
open M2 M2.SectionB M2.TwoBinder M2.Soundness T F Q
variable {α : Type}

/-- Shifting reads one index further out. -/
theorem weak_reproduces (σ ρ : Nat → Val α) (v : Val α) :
    Reproduces weak σ (consV v ρ) σ ρ where
  names _ := .same _
  indices _ := .same _

theorem shift_iff (σ ρ : Nat → Val α) (v : Val α) (u : F) :
    evalF σ (shift u) (consV v ρ) ↔ evalF σ u ρ :=
  applyF_iff u (weak_reproduces σ ρ v)

theorem insert_iff (σ ρ : Nat → Val α) (v w : Val α) (u : F) :
    evalF σ (insertOuter u) (consV w (consV v ρ)) ↔ evalF σ u (consV w ρ) :=
  applyF_iff u ((weak_reproduces σ ρ v).under (fun _ => rfl) (fun _ => rfl) (.same _))

/-- A value realizing the type exists. -/
def Witnessed (k : Ty) : Prop := ∃ v : Val α, Realizes k v

/-- The witnesses an expansion step can need, read off its source: a value of
    an existential's type standing directly as a disjunct. ∗9·05 and ∗9·08 use
    the left one, ∗9·06 and ∗9·07 the right one. -/
def LeftEx : F → Prop
  | .disj (.bind .exist a _) _ => Witnessed (α := α) a
  | _ => True

def RightEx : F → Prop
  | .disj _ (.bind .exist a _) => Witnessed (α := α) a
  | _ => True

theorem expands_iff (σ : Nat → Val α) {p r : F} (e : Expands p r) (w : LeftEx (α := α) p ∧ RightEx (α := α) p) :
    ∀ ρ, evalF σ p ρ ↔ evalF σ r ρ := by
  intro ρ
  cases e with
  | d01 =>
    show ¬ (∀ v, Realizes _ v → evalF σ _ (consV v ρ)) ↔ ∃ v, Realizes _ v ∧ ¬ evalF σ _ (consV v ρ)
    refine ⟨fun h => Classical.byContradiction fun n => h fun v hv =>
      Classical.byContradiction fun m => n ⟨v, hv, m⟩, fun ⟨v, hv, m⟩ h => m (h v hv)⟩
  | d02 =>
    show ¬ (∃ v, Realizes _ v ∧ evalF σ _ (consV v ρ)) ↔ ∀ v, Realizes _ v → ¬ evalF σ _ (consV v ρ)
    exact ⟨fun h v hv m => h ⟨v, hv, m⟩, fun h ⟨v, hv, m⟩ => h v hv m⟩
  | d03 _ =>
    show (∀ v, Realizes _ v → evalF σ _ (consV v ρ)) ∨ evalF σ _ ρ ↔
      ∀ v, Realizes _ v → evalF σ _ (consV v ρ) ∨ evalF σ (shift _) (consV v ρ)
    refine ⟨fun h v hv => ?_, fun h => ?_⟩
    · cases h with
      | inl a => exact .inl (a v hv)
      | inr b => exact .inr ((shift_iff σ ρ v _).mpr b)
    · exact Classical.byCases (fun b => .inr b) fun nb => .inl fun v hv =>
        (h v hv).elim id fun s => absurd ((shift_iff σ ρ v _).mp s) nb
  | d04 _ =>
    show evalF σ _ ρ ∨ (∀ v, Realizes _ v → evalF σ _ (consV v ρ)) ↔
      ∀ v, Realizes _ v → evalF σ (shift _) (consV v ρ) ∨ evalF σ _ (consV v ρ)
    refine ⟨fun h v hv => ?_, fun h => ?_⟩
    · cases h with
      | inl b => exact .inl ((shift_iff σ ρ v _).mpr b)
      | inr a => exact .inr (a v hv)
    · exact Classical.byCases (fun b => .inl b) fun nb => .inr fun v hv =>
        (h v hv).elim (fun s => absurd ((shift_iff σ ρ v _).mp s) nb) id
  | d05 _ =>
    obtain ⟨v0, h0⟩ := w.1
    show (∃ v, Realizes _ v ∧ evalF σ _ (consV v ρ)) ∨ evalF σ _ ρ ↔
      ∃ v, Realizes _ v ∧ (evalF σ _ (consV v ρ) ∨ evalF σ (shift _) (consV v ρ))
    refine ⟨fun h => ?_, fun ⟨v, hv, m⟩ => ?_⟩
    · cases h with
      | inl a => obtain ⟨v, hv, m⟩ := a; exact ⟨v, hv, .inl m⟩
      | inr b => exact ⟨v0, h0, .inr ((shift_iff σ ρ v0 _).mpr b)⟩
    · cases m with
      | inl a => exact .inl ⟨v, hv, a⟩
      | inr s => exact .inr ((shift_iff σ ρ v _).mp s)
  | d06 _ =>
    obtain ⟨v0, h0⟩ := w.2
    show evalF σ _ ρ ∨ (∃ v, Realizes _ v ∧ evalF σ _ (consV v ρ)) ↔
      ∃ v, Realizes _ v ∧ (evalF σ (shift _) (consV v ρ) ∨ evalF σ _ (consV v ρ))
    refine ⟨fun h => ?_, fun ⟨v, hv, m⟩ => ?_⟩
    · cases h with
      | inl b => exact ⟨v0, h0, .inl ((shift_iff σ ρ v0 _).mpr b)⟩
      | inr a => obtain ⟨v, hv, m⟩ := a; exact ⟨v, hv, .inr m⟩
    · cases m with
      | inl s => exact .inl ((shift_iff σ ρ v _).mp s)
      | inr a => exact .inr ⟨v, hv, a⟩
  | d07 =>
    obtain ⟨w0, h0⟩ := w.2
    show (∀ v, Realizes _ v → evalF σ _ (consV v ρ)) ∨ (∃ u, Realizes _ u ∧ evalF σ _ (consV u ρ)) ↔
      ∀ v, Realizes _ v → ∃ u, Realizes _ u ∧
        (evalF σ (shift _) (consV u (consV v ρ)) ∨ evalF σ (insertOuter _) (consV u (consV v ρ)))
    refine ⟨fun h v hv => ?_, fun h => ?_⟩
    · cases h with
      | inl a => exact ⟨w0, h0, .inl ((shift_iff σ _ w0 _).mpr (a v hv))⟩
      | inr b =>
        obtain ⟨u, hu, m⟩ := b
        exact ⟨u, hu, .inr ((insert_iff σ ρ v u _).mpr m)⟩
    · exact Classical.byCases (fun b => .inr b) fun nb => .inl fun v hv => by
        obtain ⟨u, hu, m⟩ := h v hv
        cases m with
        | inl s => exact (shift_iff σ _ u _).mp s
        | inr t => exact absurd ⟨u, hu, (insert_iff σ ρ v u _).mp t⟩ nb
  | d08 =>
    obtain ⟨w0, h0⟩ := w.1
    show (∃ u, Realizes _ u ∧ evalF σ _ (consV u ρ)) ∨ (∀ v, Realizes _ v → evalF σ _ (consV v ρ)) ↔
      ∀ v, Realizes _ v → ∃ u, Realizes _ u ∧
        (evalF σ (insertOuter _) (consV u (consV v ρ)) ∨ evalF σ (shift _) (consV u (consV v ρ)))
    refine ⟨fun h v hv => ?_, fun h => ?_⟩
    · cases h with
      | inl b =>
        obtain ⟨u, hu, m⟩ := b
        exact ⟨u, hu, .inl ((insert_iff σ ρ v u _).mpr m)⟩
      | inr a => exact ⟨w0, h0, .inr ((shift_iff σ _ w0 _).mpr (a v hv))⟩
    · exact Classical.byCases (fun b => .inl b) fun nb => .inr fun v hv => by
        obtain ⟨u, hu, m⟩ := h v hv
        cases m with
        | inl t => exact absurd ⟨u, hu, (insert_iff σ ρ v u _).mp t⟩ nb
        | inr s => exact (shift_iff σ _ u _).mp s

/-- Control: with no individuals, ∗9·05 joins a true formula to a false one. -/
theorem empty_breaks_d05 :
    ∃ (σ ρ : Nat → Val Empty) (p r : F) (_ : Expands p r),
      evalF σ p ρ ∧ ¬ evalF σ r ρ := by
  refine ⟨fun _ => .truth True, fun _ => .invalid, _, _,
    Expands.d05 (a := .ind) (p := .atom (bound 0)) (r := .atom (free 0)) True.intro,
    .inr True.intro, ?_⟩
  intro ⟨v, hv, _⟩
  cases hv with
  | obj x => exact x.elim

end M2.ExpandsSemantics

#print axioms M2.ExpandsSemantics.weak_reproduces
#print axioms M2.ExpandsSemantics.shift_iff
#print axioms M2.ExpandsSemantics.insert_iff
#print axioms M2.ExpandsSemantics.expands_iff
#print axioms M2.ExpandsSemantics.empty_breaks_d05
