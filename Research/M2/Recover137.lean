import Research.M2.Restricted921

/-
CL-085 · Recovery of #137's two conditional non-derivability results, which
assumed the refutable `StepsHold ctxO Nat` (see #143). The supported
sub-calculus `TraceS` and its soundness theorem are repeated here verbatim
from #144 (`SupportedSoundness.lean`), because this branch is stacked on #137,
not on #144. Experimental, AI-drafted, pending review.
-/
namespace M2.SectionB.Recover137
open T F Q Scope921 Obs Restricted
open M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport M2.TraceSoundness

theorem bool_and_true {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x <;> cases y <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

def isIndT : Ty → Bool
  | .ind => true
  | .prop => false
  | .arr _ _ => false

def isPropT : Ty → Bool
  | .ind => false
  | .prop => true
  | .arr _ _ => false

/-- `b` is `prop`, or `c → prop` with `c` satisfying `p`. -/
def propOr (p : Ty → Bool) : Ty → Bool
  | .ind => false
  | .prop => true
  | .arr c d => p c && isPropT d

/-- The types that `Realizes` gives values to: ind, prop, ind → prop,
    ind → ind → prop, prop → prop, prop → prop → prop. -/
def supTy : Ty → Bool
  | .ind => true
  | .prop => true
  | .arr a b => (isIndT a && propOr isIndT b) || (isPropT a && propOr isPropT b)

/-- Every existential binder is at a supported type. -/
def exS : F → Bool
  | .atom _ => true
  | .neg p => exS p
  | .disj p r => exS p && exS r
  | .bind univ _ p => exS p
  | .bind exist a p => supTy a && exS p

theorem witnessed_sup {α : Type} (x : α) {a : Ty} (h : supTy a = true) : Witnessed (α := α) a := by
  cases a with
  | ind => exact ⟨.obj x, .obj x⟩
  | prop => exact ⟨.truth True, .truth True⟩
  | arr a b =>
    cases a with
    | ind =>
      cases b with
      | ind => exact Bool.noConfusion h
      | prop => exact ⟨.pred (fun _ => True), .pred _⟩
      | arr c d =>
        cases c with
        | ind =>
          cases d with
          | prop => exact ⟨.rel (fun _ _ => True), .rel _⟩
          | ind => exact Bool.noConfusion h
          | arr _ _ => exact Bool.noConfusion h
        | prop => exact Bool.noConfusion h
        | arr _ _ => exact Bool.noConfusion h
    | prop =>
      cases b with
      | ind => exact Bool.noConfusion h
      | prop => exact ⟨.premise True, .premise True⟩
      | arr c d =>
        cases c with
        | prop =>
          cases d with
          | prop => exact ⟨.arrow, .arrow⟩
          | ind => exact Bool.noConfusion h
          | arr _ _ => exact Bool.noConfusion h
        | ind => exact Bool.noConfusion h
        | arr _ _ => exact Bool.noConfusion h
    | arr _ _ => exact Bool.noConfusion h

theorem exw_of_exS {α : Type} (x : α) {u : F} (h : exS u = true) : ExW (α := α) u := by
  induction u with
  | atom => exact True.intro
  | neg _ ih => exact ih h
  | disj _ _ ih jh =>
    have h' := bool_and_true h
    exact ⟨ih h'.1, jh h'.2⟩
  | bind q a _ ih =>
    cases q with
    | univ => exact ih h
    | exist =>
      have h' := bool_and_true h
      exact ⟨witnessed_sup x h'.1, ih h'.2⟩

/-- The supported sub-calculus. -/
inductive TraceS (G : Ctx) : Method → F → Prop where
  | pm911 {i j : Nat} {k : Ty} {u l r : F} : Fits911 G i j k u l r →
      TraceS G .original (impliesF (disj l r) (.bind exist k u))
  | pm16 {u v w : F} : Plain u → Plain v → Plain w → Ready G u → Ready G v → Ready G w →
      TraceS G .original (impliesF (impliesF v w) (impliesF (disj u v) (disj u w)))
  | pm15 {u v w : F} : Plain u → Plain v → Plain w → Ready G u → Ready G v → Ready G w →
      TraceS G .original (impliesF (disj u (disj v w)) (disj v (disj u w)))
  | pm14 {u v : F} : Plain u → Plain v → Ready G u → Ready G v →
      TraceS G .original (impliesF (disj u v) (disj v u))
  | pm13 {u v : F} : Plain u → Plain v → Ready G u → Ready G v →
      TraceS G .original (impliesF v (disj u v))
  | pm12 {u : F} : Plain u → Ready G u → TraceS G .original (impliesF (disj u u) u)
  | pm21 {u : F} : Plain u → Ready G u → TraceS G .original (disj (.neg u) u)
  | pm91 {u : F} {y : Nat} {k : Ty} : G y = some k → BodyAt G k u →
      TraceS G .original (impliesF (instantiateF (free y) u) (.bind exist k u))
  | detach {u w : F} : TraceS G .original u → TraceS G .original (impliesF u w) →
      TraceS G .original w
  | fold {u w : F} : Expands u w → TraceS G .original w → TraceS G .original u
  | foldLeft {u w z : F} : Expands u w → TraceS G .original (disj w z) →
      TraceS G .original (disj u z)
  | context {u w : F} : AtStep u w → exS u = true → TraceS G .original w → TraceS G .original u
  | unfoldDef {u w : F} : AtStep u w → exS u = true → Ready G u → TraceS G .original u →
      TraceS G .original w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u →
      TraceS G .original u → TraceS G .original (generalizeF y k u)
  | pm101 {u : F} {y : Nat} {k : Ty} : G y = some k → BodyAt G k u →
      TraceS G .alternative (impliesF (.bind univ k u) (instantiateF (free y) u))

theorem TraceS.toTrace {G : Ctx} {m : Method} {u : F} (d : TraceS G m u) : Trace G m u := by
  induction d with
  | pm911 f => exact .pm911 f
  | pm16 a b c d e f => exact .pm16 a b c d e f
  | pm15 a b c d e f => exact .pm15 a b c d e f
  | pm14 a b c d => exact .pm14 a b c d
  | pm13 a b c d => exact .pm13 a b c d
  | pm12 a b => exact .pm12 a b
  | pm21 a b => exact .pm21 a b
  | pm91 a b => exact .pm91 a b
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold e ih
  | foldLeft e _ ih => exact .foldLeft e ih
  | context e _ _ ih => exact .context e ih
  | unfoldDef e _ r _ ih => exact .unfoldDef e r ih
  | generalize a b _ ih => exact .generalize a b ih
  | pm101 a b => exact .pm101 a b

/-- **Soundness of the supported sub-calculus**, over any domain with an
    individual. Its only hypothesis is that inhabitant. -/
theorem soundS {G : Ctx} {m : Method} {u : F} {α : Type} (x : α) (d : TraceS G m u) :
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
  | context e hs _ ih => exact fun σ m ρ => (atstep_iff e (exw_of_exS x hs) σ ρ).mpr (ih σ m ρ)
  | unfoldDef e hs _ _ ih => exact fun σ m ρ => (atstep_iff e (exw_of_exS x hs) σ ρ).mp (ih σ m ρ)
  | generalize hy _ _ ih =>
    exact fun σ m ρ => (generalize_iff σ ρ _ _ _).mpr fun v hv => ih _ (update_models m hy hv) ρ
  | @pm101 b y k hy _ =>
    intro σ m ρ
    by_cases h : evalF σ (.bind univ k b) ρ
    · exact .inr ((instantiate_iff σ ρ _ _).mpr (h _ (m _ _ hy)))
    · exact .inl h

/-- #137's (∀,∀) matrix instances: not derivable in the supported sub-calculus. -/
theorem uu_instance_not_derivableS {s₁ s₂ s₃ s₄ : Nat} {m : Method}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 12) :
    ¬ TraceS ctxO m (MUI s₁ s₂ s₃ s₄) := fun d =>
  uu_instance_invalid h₁ h₂ h₃ h₄ hy (soundS (0 : Nat) d _ (σO_models _ _) _)

/-- #137's (∃,∀) matrix instances: not derivable in the supported sub-calculus. -/
theorem eu_instance_not_derivableS {s₁ s₂ s₃ s₄ : Nat} {m : Method}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 11) :
    ¬ TraceS ctxO m (MEI s₁ s₂ s₃ s₄) := fun d =>
  eu_instance_invalid h₁ h₂ h₄ hy (soundS (0 : Nat) d _ (σO_models _ _) _)

end M2.SectionB.Recover137

#print axioms M2.SectionB.Recover137.witnessed_sup
#print axioms M2.SectionB.Recover137.exw_of_exS
#print axioms M2.SectionB.Recover137.TraceS.toTrace
#print axioms M2.SectionB.Recover137.soundS
#print axioms M2.SectionB.Recover137.uu_instance_not_derivableS
#print axioms M2.SectionB.Recover137.eu_instance_not_derivableS
