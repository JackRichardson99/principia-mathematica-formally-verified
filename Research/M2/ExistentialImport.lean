import Research.M2.ExpandsSemantics
/-
CL-025 · Existential import of the M2 definitional expansions.

Modern semantics of `SectionB.Expands` (d01–d08) under `Soundness.evalF`, where
a binder of type `a` ranges over the values that realize `a` and that range may
be empty. Results:

* `definiens_implies`: for every step, the definiens implies the definiendum
  with no witness at all.
* `d01_iff` to `d04_iff`: these four steps are equivalences over every
  domain, empty ones included.
* `d05_exact` to `d08_exact`: the exact condition, at one environment, under
  which each remaining step is an equivalence. For d05 and d06 it is "the
  existential's type is realized, or the separate disjunct is false". For d07
  and d08 it is "the existential's type is realized, or the universal's type
  is not, or the universal disjunct is false". These are the weakest
  conditions; #122's hypotheses (realized type) are sufficient but not
  necessary (`hypothesis_not_necessary`).
* Counterexamples: d05 and d06 with no individuals, d07 and d08 with no
  individuals under an inhabited universal, and d05 at a type that no value
  realizes, even when individuals exist.
* `witnessed_iff`: exactly which types are realized; only `ind` depends on
  the domain. `witnessed_of_models`: a model of a context that declares a
  name of type `a` already supplies the witness.

This says nothing about Whitehead and Russell's own assumptions. AI-drafted,
pending review.
-/
namespace M2.ExistentialImport
open M2 M2.SectionB M2.TwoBinder M2.Soundness M2.ExpandsSemantics T F Q
variable {α : Type}

/-! ### Which types have a value -/

theorem witnessed_iff (k : Ty) :
    Witnessed (α := α) k ↔ (k = .ind ∧ Nonempty α) ∨ k = .prop ∨ k = .arr .ind .prop ∨
      k = .arr .ind (.arr .ind .prop) ∨ k = .arr .prop (.arr .prop .prop) ∨ k = .arr .prop .prop := by
  constructor
  · intro ⟨v, hv⟩
    cases hv with
    | obj x => exact .inl ⟨rfl, ⟨x⟩⟩
    | truth => exact .inr (.inl rfl)
    | pred => exact .inr (.inr (.inl rfl))
    | rel => exact .inr (.inr (.inr (.inl rfl)))
    | arrow => exact .inr (.inr (.inr (.inr (.inl rfl))))
    | premise => exact .inr (.inr (.inr (.inr (.inr rfl))))
  · intro h
    rcases h with ⟨e, ⟨x⟩⟩ | e | e | e | e | e <;> subst e
    · exact ⟨_, .obj x⟩
    · exact ⟨_, .truth True⟩
    · exact ⟨_, .pred fun _ => True⟩
    · exact ⟨_, .rel fun _ _ => True⟩
    · exact ⟨_, .arrow⟩
    · exact ⟨_, .premise True⟩

/-- A model of a context that declares a name of type `a` supplies a witness. -/
theorem witnessed_of_models {G : Ctx} {σ : Nat → Val α} {y : Nat} {a : Ty}
    (m : Models G σ) (hy : G y = some a) : Witnessed (α := α) a :=
  ⟨σ y, m y a hy⟩

/-! ### One direction needs nothing -/

theorem definiens_implies (σ : Nat → Val α) {p r : F} (e : Expands p r) :
    ∀ ρ, evalF σ r ρ → evalF σ p ρ := by
  intro ρ
  cases e with
  | d01 =>
    show (∃ v, Realizes _ v ∧ ¬ evalF σ _ (consV v ρ)) → ¬ (∀ v, Realizes _ v → evalF σ _ (consV v ρ))
    exact fun ⟨v, hv, m⟩ h => m (h v hv)
  | d02 =>
    show (∀ v, Realizes _ v → ¬ evalF σ _ (consV v ρ)) → ¬ (∃ v, Realizes _ v ∧ evalF σ _ (consV v ρ))
    exact fun h ⟨v, hv, m⟩ => h v hv m
  | d03 _ =>
    show (∀ v, Realizes _ v → evalF σ _ (consV v ρ) ∨ evalF σ (shift _) (consV v ρ)) →
      (∀ v, Realizes _ v → evalF σ _ (consV v ρ)) ∨ evalF σ _ ρ
    exact fun h => Classical.byCases (fun b => .inr b) fun nb => .inl fun v hv =>
      (h v hv).elim id fun s => absurd ((shift_iff σ ρ v _).mp s) nb
  | d04 _ =>
    show (∀ v, Realizes _ v → evalF σ (shift _) (consV v ρ) ∨ evalF σ _ (consV v ρ)) →
      evalF σ _ ρ ∨ (∀ v, Realizes _ v → evalF σ _ (consV v ρ))
    exact fun h => Classical.byCases (fun b => .inl b) fun nb => .inr fun v hv =>
      (h v hv).elim (fun s => absurd ((shift_iff σ ρ v _).mp s) nb) id
  | d05 _ =>
    show (∃ v, Realizes _ v ∧ (evalF σ _ (consV v ρ) ∨ evalF σ (shift _) (consV v ρ))) →
      (∃ v, Realizes _ v ∧ evalF σ _ (consV v ρ)) ∨ evalF σ _ ρ
    exact fun ⟨v, hv, m⟩ => m.elim (fun a => .inl ⟨v, hv, a⟩) fun s => .inr ((shift_iff σ ρ v _).mp s)
  | d06 _ =>
    show (∃ v, Realizes _ v ∧ (evalF σ (shift _) (consV v ρ) ∨ evalF σ _ (consV v ρ))) →
      evalF σ _ ρ ∨ (∃ v, Realizes _ v ∧ evalF σ _ (consV v ρ))
    exact fun ⟨v, hv, m⟩ => m.elim (fun s => .inl ((shift_iff σ ρ v _).mp s)) fun a => .inr ⟨v, hv, a⟩
  | d07 =>
    show (∀ v, Realizes _ v → ∃ u, Realizes _ u ∧
        (evalF σ (shift _) (consV u (consV v ρ)) ∨ evalF σ (insertOuter _) (consV u (consV v ρ)))) →
      (∀ v, Realizes _ v → evalF σ _ (consV v ρ)) ∨ (∃ u, Realizes _ u ∧ evalF σ _ (consV u ρ))
    exact fun h => Classical.byCases (fun b => .inr b) fun nb => .inl fun v hv => by
      obtain ⟨u, hu, m⟩ := h v hv
      cases m with
      | inl s => exact (shift_iff σ _ u _).mp s
      | inr t => exact absurd ⟨u, hu, (insert_iff σ ρ v u _).mp t⟩ nb
  | d08 =>
    show (∀ v, Realizes _ v → ∃ u, Realizes _ u ∧
        (evalF σ (insertOuter _) (consV u (consV v ρ)) ∨ evalF σ (shift _) (consV u (consV v ρ)))) →
      (∃ u, Realizes _ u ∧ evalF σ _ (consV u ρ)) ∨ (∀ v, Realizes _ v → evalF σ _ (consV v ρ))
    exact fun h => Classical.byCases (fun b => .inl b) fun nb => .inr fun v hv => by
      obtain ⟨u, hu, m⟩ := h v hv
      cases m with
      | inl t => exact absurd ⟨u, hu, (insert_iff σ ρ v u _).mp t⟩ nb
      | inr s => exact (shift_iff σ _ u _).mp s

/-! ### d01–d04 hold over every domain -/

theorem d01_iff (σ ρ : Nat → Val α) (a : Ty) (p : F) :
    evalF σ (.neg (.bind univ a p)) ρ ↔ evalF σ (.bind exist a (.neg p)) ρ :=
  ⟨fun h => Classical.byContradiction fun n => h fun v hv =>
      Classical.byContradiction fun m => n ⟨v, hv, m⟩,
    definiens_implies σ .d01 ρ⟩

theorem d02_iff (σ ρ : Nat → Val α) (a : Ty) (p : F) :
    evalF σ (.neg (.bind exist a p)) ρ ↔ evalF σ (.bind univ a (.neg p)) ρ :=
  ⟨fun h v hv m => h ⟨v, hv, m⟩, fun h ⟨v, hv, m⟩ => h v hv m⟩

theorem d03_iff (σ ρ : Nat → Val α) (a : Ty) (p r : F) (h : Plain r) :
    evalF σ (disj (.bind univ a p) r) ρ ↔ evalF σ (.bind univ a (disj p (shift r))) ρ :=
  ⟨fun e v hv => e.elim (fun x => .inl (x v hv)) fun b => .inr ((shift_iff σ ρ v r).mpr b),
    definiens_implies σ (.d03 h) ρ⟩

theorem d04_iff (σ ρ : Nat → Val α) (a : Ty) (p r : F) (h : Plain r) :
    evalF σ (disj r (.bind univ a p)) ρ ↔ evalF σ (.bind univ a (disj (shift r) p)) ρ :=
  ⟨fun e v hv => e.elim (fun b => .inl ((shift_iff σ ρ v r).mpr b)) fun x => .inr (x v hv),
    definiens_implies σ (.d04 h) ρ⟩

/-! ### Exact conditions for d05–d08 -/

theorem d05_exact (σ ρ : Nat → Val α) (a : Ty) (p r : F) (h : Plain r) :
    (evalF σ (disj (.bind exist a p) r) ρ ↔ evalF σ (.bind exist a (disj p (shift r))) ρ) ↔
      (Witnessed (α := α) a ∨ ¬ evalF σ r ρ) := by
  refine ⟨fun e => ?_, fun c => ⟨fun l => ?_, definiens_implies σ (.d05 h) ρ⟩⟩
  · exact Classical.byCases (fun w => .inl w) fun nw => .inr fun hr =>
      nw (match e.mp (.inr hr) with | ⟨v, hv, _⟩ => ⟨v, hv⟩)
  · cases l with
    | inl x => obtain ⟨v, hv, m⟩ := x; exact ⟨v, hv, .inl m⟩
    | inr b =>
      cases c with
      | inl w => obtain ⟨v, hv⟩ := w; exact ⟨v, hv, .inr ((shift_iff σ ρ v r).mpr b)⟩
      | inr nb => exact absurd b nb

theorem d06_exact (σ ρ : Nat → Val α) (a : Ty) (p r : F) (h : Plain r) :
    (evalF σ (disj r (.bind exist a p)) ρ ↔ evalF σ (.bind exist a (disj (shift r) p)) ρ) ↔
      (Witnessed (α := α) a ∨ ¬ evalF σ r ρ) := by
  refine ⟨fun e => ?_, fun c => ⟨fun l => ?_, definiens_implies σ (.d06 h) ρ⟩⟩
  · exact Classical.byCases (fun w => .inl w) fun nw => .inr fun hr =>
      nw (match e.mp (.inl hr) with | ⟨v, hv, _⟩ => ⟨v, hv⟩)
  · cases l with
    | inr x => obtain ⟨v, hv, m⟩ := x; exact ⟨v, hv, .inr m⟩
    | inl b =>
      cases c with
      | inl w => obtain ⟨v, hv⟩ := w; exact ⟨v, hv, .inl ((shift_iff σ ρ v r).mpr b)⟩
      | inr nb => exact absurd b nb

theorem d07_exact (σ ρ : Nat → Val α) (a b : Ty) (p r : F) :
    (evalF σ (disj (.bind univ a p) (.bind exist b r)) ρ ↔
      evalF σ (.bind univ a (.bind exist b (disj (shift p) (insertOuter r)))) ρ) ↔
      (Witnessed (α := α) b ∨ ¬ Witnessed (α := α) a ∨
        ¬ ∀ v, Realizes a v → evalF σ p (consV v ρ)) := by
  refine ⟨fun e => ?_, fun c => ⟨fun l => ?_, definiens_implies σ .d07 ρ⟩⟩
  · refine Classical.byCases (fun wb => .inl wb) fun nwb =>
      Classical.byCases (fun wa => .inr (.inr fun hall => ?_)) fun nwa => .inr (.inl nwa)
    obtain ⟨v0, h0⟩ := wa
    obtain ⟨u, hu, _⟩ := e.mp (.inl hall) v0 h0
    exact nwb ⟨u, hu⟩
  · intro v hv
    cases l with
    | inr x =>
      obtain ⟨u, hu, m⟩ := x
      exact ⟨u, hu, .inr ((insert_iff σ ρ v u r).mpr m)⟩
    | inl hall =>
      rcases c with ⟨w0, h0⟩ | nwa | nall
      · exact ⟨w0, h0, .inl ((shift_iff σ _ w0 p).mpr (hall v hv))⟩
      · exact absurd ⟨v, hv⟩ nwa
      · exact absurd hall nall

theorem d08_exact (σ ρ : Nat → Val α) (a b : Ty) (p r : F) :
    (evalF σ (disj (.bind exist b r) (.bind univ a p)) ρ ↔
      evalF σ (.bind univ a (.bind exist b (disj (insertOuter r) (shift p)))) ρ) ↔
      (Witnessed (α := α) b ∨ ¬ Witnessed (α := α) a ∨
        ¬ ∀ v, Realizes a v → evalF σ p (consV v ρ)) := by
  refine ⟨fun e => ?_, fun c => ⟨fun l => ?_, definiens_implies σ .d08 ρ⟩⟩
  · refine Classical.byCases (fun wb => .inl wb) fun nwb =>
      Classical.byCases (fun wa => .inr (.inr fun hall => ?_)) fun nwa => .inr (.inl nwa)
    obtain ⟨v0, h0⟩ := wa
    obtain ⟨u, hu, _⟩ := e.mp (.inr hall) v0 h0
    exact nwb ⟨u, hu⟩
  · intro v hv
    cases l with
    | inl x =>
      obtain ⟨u, hu, m⟩ := x
      exact ⟨u, hu, .inl ((insert_iff σ ρ v u r).mpr m)⟩
    | inr hall =>
      rcases c with ⟨w0, h0⟩ | nwa | nall
      · exact ⟨w0, h0, .inr ((shift_iff σ _ w0 p).mpr (hall v hv))⟩
      · exact absurd ⟨v, hv⟩ nwa
      · exact absurd hall nall

/-! ### Counterexamples -/

/-- With no individuals, nothing realizes `ind`. -/
theorem no_individual : ¬ Witnessed (α := Empty) .ind := fun ⟨_, hv⟩ => by
  cases hv with
  | obj x => exact x.elim

/-- No value realizes a function from individuals to individuals. -/
theorem no_function (α : Type) : ¬ Witnessed (α := α) (.arr .ind .ind) := fun ⟨_, hv⟩ => by
  cases hv

def yesE : Nat → Val Empty := fun _ => .truth True
def yesN : Nat → Val Nat := fun _ => .truth True
def noE : Nat → Val Empty := fun _ => .truth False

/-- A proposition name, the only declaration the controls use. -/
abbrev q0 : F := .atom (free 0)
def G0 : Ctx
  | 0 => some .prop
  | _ => none

theorem q0_ready (B : Ctx) (n : Nat) : Typed G0 B q0 ∧ Scope n q0 := ⟨Has.var rfl, True.intro⟩

/-- Every control formula below is well typed and closed in `G0`. -/
theorem controls_ready (a b : Ty) :
    Ready G0 (disj (.bind exist a q0) q0) ∧ Ready G0 (.bind exist a (disj q0 (shift q0))) ∧
    Ready G0 (disj q0 (.bind exist a q0)) ∧ Ready G0 (.bind exist a (disj (shift q0) q0)) ∧
    Ready G0 (disj (.bind univ a q0) (.bind exist b q0)) ∧
    Ready G0 (.bind univ a (.bind exist b (disj (shift q0) (insertOuter q0)))) ∧
    Ready G0 (disj (.bind exist b q0) (.bind univ a q0)) ∧
    Ready G0 (.bind univ a (.bind exist b (disj (insertOuter q0) (shift q0)))) := by
  exact ⟨⟨⟨Has.var rfl, Has.var rfl⟩, True.intro, True.intro⟩, ⟨⟨Has.var rfl, Has.var rfl⟩, True.intro, True.intro⟩,
    ⟨⟨Has.var rfl, Has.var rfl⟩, True.intro, True.intro⟩, ⟨⟨Has.var rfl, Has.var rfl⟩, True.intro, True.intro⟩,
    ⟨⟨Has.var rfl, Has.var rfl⟩, True.intro, True.intro⟩, ⟨⟨Has.var rfl, Has.var rfl⟩, True.intro, True.intro⟩,
    ⟨⟨Has.var rfl, Has.var rfl⟩, True.intro, True.intro⟩, ⟨⟨Has.var rfl, Has.var rfl⟩, True.intro, True.intro⟩⟩

theorem d05_empty :
    ¬ (evalF yesE (disj (.bind exist .ind q0) q0) yesE ↔
      evalF yesE (.bind exist .ind (disj q0 (shift q0))) yesE) :=
  fun e => no_individual (Or.resolve_right ((d05_exact yesE yesE .ind q0 q0 True.intro).mp e)
    (fun n => n True.intro))

theorem d06_empty :
    ¬ (evalF yesE (disj q0 (.bind exist .ind q0)) yesE ↔
      evalF yesE (.bind exist .ind (disj (shift q0) q0)) yesE) :=
  fun e => no_individual (Or.resolve_right ((d06_exact yesE yesE .ind q0 q0 True.intro).mp e)
    (fun n => n True.intro))

/-- d05 fails at a binder type that no value realizes, even with individuals. -/
theorem d05_unrealized_type :
    ¬ (evalF yesN (disj (.bind exist (.arr .ind .ind) q0) q0) yesN ↔
      evalF yesN (.bind exist (.arr .ind .ind) (disj q0 (shift q0))) yesN) :=
  fun e => no_function Nat (Or.resolve_right ((d05_exact yesN yesN _ q0 q0 True.intro).mp e)
    (fun n => n True.intro))

/-- d07 fails with no individuals although the universal ranges over `prop`. -/
theorem d07_empty :
    ¬ (evalF yesE (disj (.bind univ .prop q0) (.bind exist .ind q0)) yesE ↔
      evalF yesE (.bind univ .prop (.bind exist .ind (disj (shift q0) (insertOuter q0)))) yesE) := by
  intro e
  rcases (d07_exact yesE yesE .prop .ind q0 q0).mp e with w | nwa | nall
  · exact no_individual w
  · exact nwa ⟨_, .truth True⟩
  · exact nall fun _ _ => True.intro

theorem d08_empty :
    ¬ (evalF yesE (disj (.bind exist .ind q0) (.bind univ .prop q0)) yesE ↔
      evalF yesE (.bind univ .prop (.bind exist .ind (disj (insertOuter q0) (shift q0)))) yesE) := by
  intro e
  rcases (d08_exact yesE yesE .prop .ind q0 q0).mp e with w | nwa | nall
  · exact no_individual w
  · exact nwa ⟨_, .truth True⟩
  · exact nall fun _ _ => True.intro

/-- #122's witness hypothesis is not necessary: with no individuals and a
    false separate disjunct, the d05 step is still an equivalence. -/
theorem hypothesis_not_necessary :
    ¬ Witnessed (α := Empty) .ind ∧
      (evalF noE (disj (.bind exist .ind q0) q0) yesE ↔
        evalF noE (.bind exist .ind (disj q0 (shift q0))) yesE) :=
  ⟨no_individual, (d05_exact noE yesE .ind q0 q0 True.intro).mpr (.inr fun f => f)⟩

end M2.ExistentialImport

#print axioms M2.ExistentialImport.witnessed_iff
#print axioms M2.ExistentialImport.witnessed_of_models
#print axioms M2.ExistentialImport.definiens_implies
#print axioms M2.ExistentialImport.d01_iff
#print axioms M2.ExistentialImport.d02_iff
#print axioms M2.ExistentialImport.d03_iff
#print axioms M2.ExistentialImport.d04_iff
#print axioms M2.ExistentialImport.d05_exact
#print axioms M2.ExistentialImport.d06_exact
#print axioms M2.ExistentialImport.d07_exact
#print axioms M2.ExistentialImport.d08_exact
#print axioms M2.ExistentialImport.no_individual
#print axioms M2.ExistentialImport.no_function
#print axioms M2.ExistentialImport.q0_ready
#print axioms M2.ExistentialImport.controls_ready
#print axioms M2.ExistentialImport.d05_empty
#print axioms M2.ExistentialImport.d06_empty
#print axioms M2.ExistentialImport.d05_unrealized_type
#print axioms M2.ExistentialImport.d07_empty
#print axioms M2.ExistentialImport.d08_empty
#print axioms M2.ExistentialImport.hypothesis_not_necessary
