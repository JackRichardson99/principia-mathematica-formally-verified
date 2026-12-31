import Research.M2.ExistentialImport

/-
CORRECTED 30 December 2026. `sound_given_steps` below is VACUOUS. Its provision `StepsHold G α`
holds exactly when `G` has no model over `α` (`QDefect.stepsHold_iff`), so it says
nothing about any model. This header used to say that the provision "is not vacuous".
The local results (`atstep_iff` and what it uses) stand. Sound calculi: `TraceS`
(`SupS.soundS`, for one individual) and, in the typed interpretation, `Trace` itself
(`Typed.tsound`).

CL-040 · Soundness of the ∗9 proof trace `SectionB.Trace` under `Soundness.evalF`.

Supported fragment: every `Trace` rule (both methods), every `Expands` step, and
`AtStep` contexts. Semantics: `evalF` over a domain `α`, with a model `σ` of the
context `G` (`Models G σ`: each declared name realizes its type).

* `instantiate_iff`: opening a binder at a free name reads that name's value.
* `sound_given_steps` (vacuous, see above): every `Trace` conclusion holds in every model of `G`,
  provided the `AtStep` steps the derivation uses are equivalences in those
  models. ∗9·1, ∗9·11, ∗9·12 (detach), ∗9·13 (generalize), the elementary ∗1·2–∗1·6,
  ∗2·1, `fold` and `foldLeft` need no such provision. `fold` uses #124's
  `definiens_implies`, which holds with no witness.
* `steps_can_fail`: one case in which the provision fails. It fails in every
  context that has a model. Over the empty domain a root
  ∗9·05 step is not an equivalence in a model of `G0` (#124's `d05_empty`).

* `atstep_iff`: every `AtStep` (all eight definitions, `bothUniv`, `bothExist`,
  and the negation, disjunction and binder contexts) is an equivalence at every
  environment when the existential binders of its source range over realized
  types (`ExW`). Over a nonempty domain this covers every step of the ∗9 traces,
  whose binders all range over individuals.

What is not proved: a single theorem that tracks `ExW` through a whole
derivation. Lean cannot define a derivation-indexed predicate on `Trace` by
recursion, because `Trace` is a `Prop`. `atstep_iff` treats single steps only. It
cannot discharge the provision of `sound_given_steps`, which speaks of all steps. AI-drafted, pending review.
-/
namespace M2.TraceSoundness
open M2 M2.SectionB M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport T F Q

variable {α : Type}

theorem open_reproduces (σ ρ : Nat → Val α) (y : Nat) :
    Reproduces (openA (free y)) σ ρ σ (consV (σ y) ρ) where
  names _ := .same _
  indices
    | 0 => .same _
    | _+1 => .same _

/-- Opening a binder at a free name reads that name's value. -/
theorem instantiate_iff (σ ρ : Nat → Val α) (y : Nat) (u : F) :
    evalF σ (instantiateF (free y) u) ρ ↔ evalF σ u (consV (σ y) ρ) :=
  applyF_iff u (open_reproduces σ ρ y)

theorem update_models {G : Ctx} {σ : Nat → Val α} {y : Nat} {k : Ty} {v : Val α}
    (m : Models G σ) (hy : G y = some k) (hv : Realizes k v) : Models G (update σ y v) := by
  intro i a e
  by_cases hi : i = y
  · subst hi
    rw [hy] at e
    cases e
    show Realizes _ (if i = i then v else σ i)
    rw [ite_eq_left rfl]
    exact hv
  · show Realizes a (if i = y then v else σ i)
    rw [ite_eq_right hi]
    exact m i a e

/-- The provision: in every model of `G`, each `AtStep` is an equivalence. It holds exactly
    when `G` has no model over `α` (`QDefect.stepsHold_iff`). -/
def StepsHold (G : Ctx) (α : Type) : Prop :=
  ∀ {u w : F}, AtStep u w → ∀ σ : Nat → Val α, Models G σ → ∀ ρ, (evalF σ u ρ ↔ evalF σ w ρ)

/-- **Vacuous.** `StepsHold G α` holds exactly when `G` has no model over `α` (`QDefect.stepsHold_iff`,
    `StepsHoldDefect.lean`). Use `SupS.soundS` or `Typed.tsound`. -/
theorem sound_given_steps {G : Ctx} {m : Method} {u : F} (d : Trace G m u) (hs : StepsHold G α) :
    ∀ σ : Nat → Val α, Models G σ → ∀ ρ, evalF σ u ρ := by
  induction d with
  | @pm911 i j k b l r fit =>
    intro σ m ρ
    by_cases h : evalF σ (disj l r) ρ
    · refine .inr ?_
      rcases h with hl | hr
      · rw [fit.leftEq] at hl
        exact ⟨σ _, m _ _ fit.leftTy, (instantiate_iff σ ρ _ _).mp hl⟩
      · rw [fit.rightEq] at hr
        exact ⟨σ _, m _ _ fit.rightTy, (instantiate_iff σ ρ _ _).mp hr⟩
    · exact .inl h
  | @pm16 a b c =>
    intro σ _ ρ
    show ¬ (¬ evalF σ b ρ ∨ evalF σ c ρ) ∨ (¬ (evalF σ a ρ ∨ evalF σ b ρ) ∨ (evalF σ a ρ ∨ evalF σ c ρ))
    by_cases x : evalF σ a ρ <;> by_cases y : evalF σ b ρ <;> by_cases z : evalF σ c ρ <;> simp [x, y, z]
  | @pm15 a b c =>
    intro σ _ ρ
    show ¬ (evalF σ a ρ ∨ (evalF σ b ρ ∨ evalF σ c ρ)) ∨ (evalF σ b ρ ∨ (evalF σ a ρ ∨ evalF σ c ρ))
    by_cases x : evalF σ a ρ <;> by_cases y : evalF σ b ρ <;> by_cases z : evalF σ c ρ <;> simp [x, y, z]
  | @pm14 a b =>
    intro σ _ ρ
    show ¬ (evalF σ a ρ ∨ evalF σ b ρ) ∨ (evalF σ b ρ ∨ evalF σ a ρ)
    by_cases x : evalF σ a ρ <;> by_cases y : evalF σ b ρ <;> simp [x, y]
  | @pm13 a b =>
    intro σ _ ρ
    show ¬ evalF σ b ρ ∨ (evalF σ a ρ ∨ evalF σ b ρ)
    by_cases x : evalF σ a ρ <;> by_cases y : evalF σ b ρ <;> simp [x, y]
  | @pm12 a =>
    intro σ _ ρ
    show ¬ (evalF σ a ρ ∨ evalF σ a ρ) ∨ evalF σ a ρ
    by_cases x : evalF σ a ρ <;> simp [x]
  | @pm21 a =>
    intro σ _ ρ
    show ¬ evalF σ a ρ ∨ evalF σ a ρ
    exact Classical.em _ |>.symm.imp_left id
  | @pm91 b y k hy _ =>
    intro σ m ρ
    by_cases h : evalF σ (instantiateF (free y) b) ρ
    · exact .inr ⟨σ _, m _ _ hy, (instantiate_iff σ ρ _ _).mp h⟩
    · exact .inl h
  | detach _ _ ih jh => exact fun σ m ρ => (jh σ m ρ).resolve_left (fun n => n (ih σ m ρ))
  | fold e _ ih => exact fun σ m ρ => definiens_implies σ e ρ (ih σ m ρ)
  | foldLeft e _ ih => exact fun σ m ρ => (ih σ m ρ).imp_left (definiens_implies σ e ρ)
  | context e _ ih => exact fun σ m ρ => (hs e σ m ρ).mpr (ih σ m ρ)
  | unfoldDef e _ _ ih => exact fun σ m ρ => (hs e σ m ρ).mp (ih σ m ρ)
  | generalize hy _ _ ih =>
    exact fun σ m ρ => (generalize_iff σ ρ _ _ _).mpr fun v hv => ih _ (update_models m hy hv) ρ
  | @pm101 b y k hy _ =>
    intro σ m ρ
    by_cases h : evalF σ (.bind univ k b) ρ
    · exact .inr ((instantiate_iff σ ρ _ _).mpr (h _ (m _ _ hy)))
    · exact .inl h

theorem g0_models : Models G0 (yesE) := by
  intro i a e
  cases i with
  | zero => cases e; exact .truth True
  | succ _ => cases e

/-- The provision can fail: over the empty domain the ∗9·05 step is not an
    equivalence in a model of the context. -/
theorem steps_can_fail : ¬ StepsHold G0 Empty := fun hs =>
  d05_empty (hs (AtStep.root (Expands.d05 (a := .ind) (p := q0) (r := q0) True.intro)) yesE g0_models yesE)

/-! ### Discharging the provision where existential types are realized -/

/-- Every existential binder of the formula ranges over a realized type. -/
def ExW : F → Prop
  | .atom _ => True
  | .neg p => ExW p
  | .disj p r => ExW p ∧ ExW r
  | .bind .univ _ p => ExW p
  | .bind .exist a p => Witnessed (α := α) a ∧ ExW p

/-- Each `AtStep` is an equivalence at every environment when the existential
    binders of its source range over realized types. -/
theorem atstep_iff {u w : F} (e : AtStep u w) (h : ExW (α := α) u) :
    ∀ (σ ρ : Nat → Val α), evalF σ u ρ ↔ evalF σ w ρ := by
  induction e with
  | root d =>
    intro σ ρ
    cases d with
    | d01 => exact d01_iff σ ρ _ _
    | d02 => exact d02_iff σ ρ _ _
    | d03 hr => exact d03_iff σ ρ _ _ _ hr
    | d04 hr => exact d04_iff σ ρ _ _ _ hr
    | d05 hr => exact (d05_exact σ ρ _ _ _ hr).mpr (.inl h.1.1)
    | d06 hr => exact (d06_exact σ ρ _ _ _ hr).mpr (.inl h.2.1)
    | d07 => exact (d07_exact σ ρ _ _ _ _).mpr (.inl h.2.1)
    | d08 => exact (d08_exact σ ρ _ _ _ _).mpr (.inl h.1.1)
  | @bothUniv a b u w =>
    intro σ ρ
    show (∀ v, Realizes a v → evalF σ u (consV v ρ)) ∨ evalF σ (.bind univ b w) ρ ↔
      ∀ v, Realizes a v → (evalF σ u (consV v ρ) ∨ evalF σ (shift (.bind univ b w)) (consV v ρ))
    constructor
    · intro x v hv
      exact x.elim (fun l => .inl (l v hv)) (fun r => .inr ((shift_iff σ ρ v _).mpr r))
    · intro x
      by_cases r : evalF σ (.bind univ b w) ρ
      · exact .inr r
      · exact .inl fun v hv => (x v hv).resolve_right fun s => r ((shift_iff σ ρ v _).mp s)
  | @bothExist a b u w =>
    intro σ ρ
    show (∃ v, Realizes a v ∧ evalF σ u (consV v ρ)) ∨ evalF σ (.bind exist b w) ρ ↔
      ∃ v, Realizes a v ∧ (evalF σ u (consV v ρ) ∨ evalF σ (shift (.bind exist b w)) (consV v ρ))
    obtain ⟨v0, h0⟩ := h.1.1
    constructor
    · intro x
      rcases x with ⟨v, hv, l⟩ | r
      · exact ⟨v, hv, .inl l⟩
      · exact ⟨v0, h0, .inr ((shift_iff σ ρ v0 _).mpr r)⟩
    · intro ⟨v, hv, y⟩
      exact y.elim (fun l => .inl ⟨v, hv, l⟩) (fun r => .inr ((shift_iff σ ρ v _).mp r))
  | negative _ ih => exact fun σ ρ => not_congr (ih h σ ρ)
  | left _ ih => exact fun σ ρ => or_congr (ih h.1 σ ρ) .rfl
  | right _ ih => exact fun σ ρ => or_congr .rfl (ih h.2 σ ρ)
  | @binder u w q k _ ih =>
    intro σ ρ
    cases q with
    | univ => exact forall_congr' fun v => imp_congr_right fun _ => ih h σ _
    | exist => exact exists_congr fun v => and_congr_right fun _ => ih h.2 σ _

end M2.TraceSoundness

#print axioms M2.TraceSoundness.open_reproduces
#print axioms M2.TraceSoundness.instantiate_iff
#print axioms M2.TraceSoundness.update_models
#print axioms M2.TraceSoundness.sound_given_steps
#print axioms M2.TraceSoundness.g0_models
#print axioms M2.TraceSoundness.steps_can_fail
#print axioms M2.TraceSoundness.atstep_iff
