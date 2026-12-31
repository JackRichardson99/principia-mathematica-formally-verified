import Research.M2.Obstruction921

/-
Note of 30 December 2026. `xsound` below is VACUOUS: `XStepsHold G α` holds exactly when `G`
has no model over `α` (`Defect.xstepsHold_iff`). The calculus, its derivations and the
equivalences of single steps (`ext03_iff` to `ext06_iff`, `xatstep_iff`) stand. Sound: `XTraceS`
(`SupS.xsoundS`, for one individual) and, in the typed interpretation, `XTrace` itself
(`Typed.txsound`).
-/

namespace M2.SectionB.XScope
open T F Q Scope921 M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport M2.TraceSoundness

/-- Experimental: `AtStep` together with ∗9·03–∗9·06 for any operand. The
original calculus is untouched; these cases live only in this relation. -/
inductive XAtStep : F → F → Prop where
  | base {u w : F} : AtStep u w → XAtStep u w
  | ext03 {a : Ty} {p r : F} : XAtStep (disj (.bind univ a p) r) (.bind univ a (disj p (shift r)))
  | ext04 {a : Ty} {p r : F} : XAtStep (disj r (.bind univ a p)) (.bind univ a (disj (shift r) p))
  | ext05 {a : Ty} {p r : F} : XAtStep (disj (.bind exist a p) r) (.bind exist a (disj p (shift r)))
  | ext06 {a : Ty} {p r : F} : XAtStep (disj r (.bind exist a p)) (.bind exist a (disj (shift r) p))
  | negative {u w : F} : XAtStep u w → XAtStep (.neg u) (.neg w)
  | left {u w z : F} : XAtStep u w → XAtStep (disj u z) (disj w z)
  | right {u w z : F} : XAtStep u w → XAtStep (disj z u) (disj z w)
  | binder {u w : F} {q : Q} {k : Ty} : XAtStep u w → XAtStep (.bind q k u) (.bind q k w)

/-- Experimental: the original `Trace`, closed under the extended steps. -/
inductive XTrace (G : Ctx) : F → Prop where
  | base {u : F} : Trace G .original u → XTrace G u
  | context {u w : F} : XAtStep u w → XTrace G w → XTrace G u
  | detach {u w : F} : XTrace G u → XTrace G (impliesF u w) → XTrace G w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → XTrace G u →
      XTrace G (generalizeF y k u)

/-- Every original derivation is an extended one. -/
theorem embed {G : Ctx} {u : F} (d : Trace G .original u) : XTrace G u := .base d

variable {α : Type}

def XStepsHold (G : Ctx) (α : Type) : Prop :=
  ∀ {u w : F}, XAtStep u w → ∀ σ : Nat → Val α, Models G σ → ∀ ρ, (evalF σ u ρ ↔ evalF σ w ρ)

/-- **Vacuous.** The extended derivations are sound whenever the extended steps are
    equivalences. They all are only where `G` has no model (`Defect.xstepsHold_iff`). -/
theorem xsound {G : Ctx} {u : F} (d : XTrace G u) (hs : XStepsHold G α) :
    ∀ σ : Nat → Val α, Models G σ → ∀ ρ, evalF σ u ρ := by
  induction d with
  | base d => exact sound_given_steps d (fun e => hs (.base e))
  | context e _ ih => exact fun σ m ρ => (hs e σ m ρ).mpr (ih σ m ρ)
  | detach _ _ ih jh => exact fun σ m ρ => (jh σ m ρ).resolve_left (fun n => n (ih σ m ρ))
  | generalize hy _ _ ih =>
    exact fun σ m ρ => (generalize_iff σ ρ _ _ _).mpr fun v hv => ih _ (update_models m hy hv) ρ

/-! Truth of the four new cases. ∗9·03 and ∗9·04 hold over every domain; ∗9·05 and
∗9·06 need a value of the bound type, exactly as d05 and d06 do (#124, #126). -/

theorem ext03_iff (σ ρ : Nat → Val α) (a : Ty) (p r : F) :
    evalF σ (disj (.bind univ a p) r) ρ ↔ evalF σ (.bind univ a (disj p (shift r))) ρ := by
  constructor
  · intro e v hv
    exact e.elim (fun x => .inl (x v hv)) fun b => .inr ((shift_iff σ ρ v r).mpr b)
  · intro e
    by_cases hr : evalF σ r ρ
    · exact .inr hr
    · exact .inl fun v hv => (e v hv).resolve_right fun k => hr ((shift_iff σ ρ v r).mp k)

theorem ext04_iff (σ ρ : Nat → Val α) (a : Ty) (p r : F) :
    evalF σ (disj r (.bind univ a p)) ρ ↔ evalF σ (.bind univ a (disj (shift r) p)) ρ := by
  constructor
  · intro e v hv
    exact e.elim (fun b => .inl ((shift_iff σ ρ v r).mpr b)) fun x => .inr (x v hv)
  · intro e
    by_cases hr : evalF σ r ρ
    · exact .inl hr
    · exact .inr fun v hv => (e v hv).resolve_left fun k => hr ((shift_iff σ ρ v r).mp k)

theorem ext05_iff (σ ρ : Nat → Val α) (a : Ty) (p r : F) (w : Witnessed (α := α) a) :
    evalF σ (disj (.bind exist a p) r) ρ ↔ evalF σ (.bind exist a (disj p (shift r))) ρ := by
  constructor
  · intro e
    rcases e with ⟨v, hv, x⟩ | b
    · exact ⟨v, hv, .inl x⟩
    · obtain ⟨v, hv⟩ := w
      exact ⟨v, hv, .inr ((shift_iff σ ρ v r).mpr b)⟩
  · rintro ⟨v, hv, x | b⟩
    · exact .inl ⟨v, hv, x⟩
    · exact .inr ((shift_iff σ ρ v r).mp b)

theorem ext06_iff (σ ρ : Nat → Val α) (a : Ty) (p r : F) (w : Witnessed (α := α) a) :
    evalF σ (disj r (.bind exist a p)) ρ ↔ evalF σ (.bind exist a (disj (shift r) p)) ρ := by
  constructor
  · intro e
    rcases e with b | ⟨v, hv, x⟩
    · obtain ⟨v, hv⟩ := w
      exact ⟨v, hv, .inl ((shift_iff σ ρ v r).mpr b)⟩
    · exact ⟨v, hv, .inr x⟩
  · rintro ⟨v, hv, b | x⟩
    · exact .inl ((shift_iff σ ρ v r).mp b)
    · exact .inr ⟨v, hv, x⟩

/-- Every extended step is an equivalence when the existential types of its
source are realized (the same provision as #131's `atstep_iff`). -/
theorem xatstep_iff {u w : F} (e : XAtStep u w) (h : ExW (α := α) u) :
    ∀ (σ ρ : Nat → Val α), evalF σ u ρ ↔ evalF σ w ρ := by
  induction e with
  | base e => exact atstep_iff e h
  | ext03 => exact fun σ ρ => ext03_iff σ ρ _ _ _
  | ext04 => exact fun σ ρ => ext04_iff σ ρ _ _ _
  | ext05 => exact fun σ ρ => ext05_iff σ ρ _ _ _ h.1.1
  | ext06 => exact fun σ ρ => ext06_iff σ ρ _ _ _ h.2.1
  | negative _ ih => exact fun σ ρ => not_congr (ih h σ ρ)
  | left _ ih => exact fun σ ρ => or_congr (ih h.1 σ ρ) Iff.rfl
  | right _ ih => exact fun σ ρ => or_congr Iff.rfl (ih h.2 σ ρ)
  | @binder u w q k _ ih =>
    cases q with
    | univ => exact fun σ ρ => forall_congr' fun v => imp_congr_right fun _ => ih h _ _
    | exist => exact fun σ ρ => exists_congr fun v => and_congr_right fun _ => ih h.2 _ _

/-! Controls. -/

/-- No extended step swaps nested quantifiers: a quantified formula keeps its
outer quantifier, and steps act only on its body. -/
theorem xhead_kept {q : Q} {a : Ty} {p w : F} (h : XAtStep (.bind q a p) w) :
    ∃ p', XAtStep p p' ∧ w = .bind q a p' := by
  cases h with
  | base e => obtain ⟨p', e', rfl⟩ := Obs.head_kept e; exact ⟨p', .base e', rfl⟩
  | binder e => exact ⟨_, e, rfl⟩

/-- The extended steps still cannot turn ∀∃ into ∃∀ in one step. -/
theorem no_swap {X Y : F} : ¬ XAtStep (every (ex X)) (ex Y) := fun h => by
  obtain ⟨_, _, e⟩ := xhead_kept h
  cases e

/-- Over an empty domain the extended ∗9·05 fails, as d05 does. -/
theorem ext05_empty (σ : Nat → Val Empty) (hσ : σ 0 = .truth True) (p : F) :
    evalF σ (disj (.bind exist .ind p) (.atom (free 0))) (fun _ => .invalid) ∧
    ¬ evalF σ (.bind exist .ind (disj p (shift (.atom (free 0))))) (fun _ => .invalid) := by
  refine ⟨.inr ?_, ?_⟩
  · show accepts (σ 0); rw [hσ]; exact True.intro
  · rintro ⟨v, hv, _⟩
    cases hv with
    | obj x => exact x.elim

/-- Without the lift, the extended ∗9·03 would be false. -/
theorem unlifted03_wrong (σ : Nat → Val α) :
    ¬ (evalF σ (disj (.bind univ .prop (.atom (bound 0))) (.atom (bound 0))) (fun _ => .truth True) ↔
      evalF σ (.bind univ .prop (disj (.atom (bound 0)) (.atom (bound 0)))) (fun _ => .truth True)) := by
  intro h
  have l : evalF σ (disj (.bind univ .prop (.atom (bound 0))) (.atom (bound 0))) (fun _ => .truth True) :=
    .inr True.intro
  have r := h.mp l (.truth False) (.truth False)
  rcases r with r | r <;> exact r

end M2.SectionB.XScope

#print axioms M2.SectionB.XScope.embed
#print axioms M2.SectionB.XScope.xsound
#print axioms M2.SectionB.XScope.ext03_iff
#print axioms M2.SectionB.XScope.ext05_iff
#print axioms M2.SectionB.XScope.xatstep_iff
#print axioms M2.SectionB.XScope.xhead_kept
#print axioms M2.SectionB.XScope.no_swap
#print axioms M2.SectionB.XScope.ext05_empty
#print axioms M2.SectionB.XScope.unlifted03_wrong
