import Research.M2.Recover137
import Research.M2.SupportedSoundness

/-
CL-113 · #145 ported onto #144's supported calculus. Experimental,
AI-drafted, pending review by Codex.

#145 repeated #144's `TraceS` and `soundS` verbatim, because its branch was not
stacked on #144. This module shows the two calculi are the same: each
derivation in one is a derivation in the other (`toS`, `ofS`). It then proves
#145's two recovered non-derivability results from #144's `SupS.soundS`
alone. The original module `Recover137.lean` is kept unchanged for
comparison, as decided on 23 Dec. In the proposed integrated implementation
its duplicate `TraceS`/`soundS` would be retired in favour of `SupS`.
-/
namespace M2.SectionB.Recover137U
open T F Q Scope921 Obs Restricted
open M2.TwoBinder

theorem isIndT_eq (a : Ty) : Recover137.isIndT a = SupS.isIndT a := by cases a <;> rfl
theorem isPropT_eq (a : Ty) : Recover137.isPropT a = SupS.isPropT a := by cases a <;> rfl

theorem propOr_eq {p q : Ty → Bool} (h : ∀ a, p a = q a) (a : Ty) :
    Recover137.propOr p a = SupS.propOr q a := by
  cases a with
  | ind => rfl
  | prop => rfl
  | arr c d => simp only [Recover137.propOr, SupS.propOr, h, isPropT_eq]

theorem supTy_eq (a : Ty) : Recover137.supTy a = SupS.supTy a := by
  cases a with
  | ind => rfl
  | prop => rfl
  | arr c d =>
    simp only [Recover137.supTy, SupS.supTy, isIndT_eq, isPropT_eq,
      propOr_eq isIndT_eq, propOr_eq isPropT_eq]

theorem exS_eq (u : F) : Recover137.exS u = SupS.exS u := by
  induction u with
  | atom => rfl
  | neg p ih => exact ih
  | disj p r ih jh => simp only [Recover137.exS, SupS.exS, ih, jh]
  | bind q a p ih =>
    cases q with
    | univ => exact ih
    | exist => simp only [Recover137.exS, SupS.exS, ih, supTy_eq]

/-- Every derivation of #145's copy is a derivation of #144's calculus. -/
theorem toS {G : Ctx} {m : Method} {u : F} (d : Recover137.TraceS G m u) : SupS.TraceS G m u := by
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
  | context e hs _ ih => exact .context e (by rw [← exS_eq]; exact hs) ih
  | unfoldDef e hs r _ ih => exact .unfoldDef e (by rw [← exS_eq]; exact hs) r ih
  | generalize a b _ ih => exact .generalize a b ih
  | pm101 a b => exact .pm101 a b

/-- And conversely. -/
theorem ofS {G : Ctx} {m : Method} {u : F} (d : SupS.TraceS G m u) : Recover137.TraceS G m u := by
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
  | context e hs _ ih => exact .context e (by rw [exS_eq]; exact hs) ih
  | unfoldDef e hs r _ ih => exact .unfoldDef e (by rw [exS_eq]; exact hs) r ih
  | generalize a b _ ih => exact .generalize a b ih
  | pm101 a b => exact .pm101 a b

theorem same_calculus {G : Ctx} {m : Method} {u : F} :
    Recover137.TraceS G m u ↔ SupS.TraceS G m u := ⟨toS, ofS⟩

/-- #137's (∀,∀) instances are not derivable in #144's supported calculus,
    by #144's soundness theorem alone. -/
theorem uu_instance_not_derivable {s₁ s₂ s₃ s₄ : Nat} {m : Method}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 12) :
    ¬ SupS.TraceS ctxO m (MUI s₁ s₂ s₃ s₄) := fun d =>
  uu_instance_invalid h₁ h₂ h₃ h₄ hy (SupS.soundS (0 : Nat) d _ (σO_models _ _) _)

/-- #137's (∃,∀) instances likewise. -/
theorem eu_instance_not_derivable {s₁ s₂ s₃ s₄ : Nat} {m : Method}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 11) :
    ¬ SupS.TraceS ctxO m (MEI s₁ s₂ s₃ s₄) := fun d =>
  eu_instance_invalid h₁ h₂ h₄ hy (SupS.soundS (0 : Nat) d _ (σO_models _ _) _)

/-- **Preservation.** #145's original statements follow from the ported ones. -/
theorem preserved_uu {s₁ s₂ s₃ s₄ : Nat} {m : Method}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 12) :
    ¬ Recover137.TraceS ctxO m (MUI s₁ s₂ s₃ s₄) := fun d =>
  uu_instance_not_derivable h₁ h₂ h₃ h₄ hy (toS d)

theorem preserved_eu {s₁ s₂ s₃ s₄ : Nat} {m : Method}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 11) :
    ¬ Recover137.TraceS ctxO m (MEI s₁ s₂ s₃ s₄) := fun d =>
  eu_instance_not_derivable h₁ h₂ h₄ hy (toS d)

end M2.SectionB.Recover137U

#print axioms M2.SectionB.Recover137U.supTy_eq
#print axioms M2.SectionB.Recover137U.exS_eq
#print axioms M2.SectionB.Recover137U.toS
#print axioms M2.SectionB.Recover137U.ofS
#print axioms M2.SectionB.Recover137U.same_calculus
#print axioms M2.SectionB.Recover137U.uu_instance_not_derivable
#print axioms M2.SectionB.Recover137U.eu_instance_not_derivable
#print axioms M2.SectionB.Recover137U.preserved_uu
#print axioms M2.SectionB.Recover137U.preserved_eu
