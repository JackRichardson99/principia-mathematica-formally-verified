import Research.M2.IntegratedSoundness
import Research.M2.SoundnessDefect

/-
CL-083 route C, CL-084, CL-085 · Soundness for derivations whose definitional
steps carry a witnessed-type condition. Experimental, AI-drafted, pending review.

The original `Trace` is not changed. `TraceS` is a separate sub-calculus: the
same rules, except that `context` and `unfoldDef` require the source of their
step to have its existential binders at supported types. Every `TraceS`
derivation is a `Trace` derivation (`TraceS.toTrace`).
-/
namespace M2.SectionB.SupS
open T F Q Scope921 XScope Obs
open M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport M2.TraceSoundness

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
    have h' := GenP.bool_and_true h
    exact ⟨ih h'.1, jh h'.2⟩
  | bind q a _ ih =>
    cases q with
    | univ => exact ih h
    | exist =>
      have h' := GenP.bool_and_true h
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

/-! ## CL-085 · The #135 results, recovered inside the supported sub-calculus

Each is non-derivability in `TraceS`, the sub-calculus with an applicable
soundness theorem. Non-derivability in the full `Trace` is not recovered: the
full calculus is not sound under this interpretation (`trace_unsound` below). -/

/-- #135's matrix instances: not derivable in the supported sub-calculus. -/
theorem instance_not_derivableS {s₁ s₂ s₃ s₄ : Nat} {m : Method}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 12) :
    ¬ TraceS ctxO m (MI s₁ s₂ s₃ s₄) := fun d =>
  instance_invalid h₁ h₂ h₃ h₄ hy (soundS (0 : Nat) d _ (σO_models _ _) _)

/-- #135's contraction instances: not derivable in the supported sub-calculus. -/
theorem contraction_instance_not_derivableS {s₁ s₂ s₃ : Nat} {m : Method}
    (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (hw : s₃ ≠ 12) : ¬ TraceS ctxO m (MCI s₁ s₂ s₃) := fun d =>
  contraction_instance_invalid h₂ h₃ hw (soundS (0 : Nat) d _ (σO_models _ _) _)

/-! ## The full calculus is not sound under this interpretation -/

abbrev R34 : F := disj (.neg (Af 3 4)) (Af 3 4)
abbrev bU : F := disj (.bind exist (.arr .ind .ind) (Af 3 4)) R34
abbrev badF : F := impliesF (instantiateF (free 3) bU)
  (ex (.bind exist (.arr .ind .ind) (disj (Af 3 4) (shift R34))))

theorem bU_body : BodyAt ctxO .ind bU := by unfold BodyAt; rd

/-- One ∗9·1 instance and one unfolding of ∗9·05 at the type `ind → ind`. Axiom-free. -/
theorem trace_derives_badF : Trace ctxO .original badF := by
  have ax := Trace.pm91 (G := ctxO) (y := 3) rfl bU_body
  have r0 : Ready ctxO (impliesF (instantiateF (free 3) bU) (ex bU)) := by unfold Ready; rd
  exact Trace.unfoldDef (.right (.binder (.root (.d05 (by pl))))) r0 ax

/-- `badF` is false in a model of `ctxO`. -/
theorem badF_false :
    ¬ evalF (σO (fun _ _ => True) (fun _ _ => True)) badF (fun _ => .obj 0) := by
  intro h
  rcases h with h | ⟨_, _, w, hw, _⟩
  · exact h (.inr (.inr ((evalA (by decide) (by decide) _).mpr True.intro)))
  · exact no_function Nat ⟨w, hw⟩

/-- **The original calculus is unsound under the existing interpretation.** -/
theorem trace_unsound : ∃ u, Trace ctxO .original u ∧
    ∃ σ : Nat → Val Nat, Models ctxO σ ∧ ∃ ρ, ¬ evalF σ u ρ :=
  ⟨badF, trace_derives_badF, _, σO_models _ _, _, badF_false⟩

/-! ## CL-084 · Negative controls: the defect is caught -/

/-- The offending unfolding is outside the supported sub-calculus: its source
    has an existential at `ind → ind`. -/
theorem bad_source_unsupported :
    exS (impliesF (instantiateF (free 3) bU) (ex bU)) = false := rfl

/-- And soundness rules `badF` out of the sub-calculus altogether. -/
theorem badF_not_supported : ¬ TraceS ctxO .original badF := fun d =>
  badF_false (soundS (0 : Nat) d _ (σO_models _ _) _)

/-! ## CL-084 · Non-vacuity certificates: models that soundness applies to -/

theorem ctxO_ind {i : Nat} {a : Ty} (h1 : i ≠ 1) (h2 : i ≠ 2) (e : ctxO i = some a) : a = .ind := by
  unfold ctxO at e
  repeat' split at e
  all_goals first | exact absurd ‹_› h1 | exact absurd ‹_› h2 | (cases e; rfl)

def σ1 : Nat → Val Unit := fun n => if n = 1 then .rel (fun _ _ => True)
  else if n = 2 then .rel (fun _ _ => False) else .obj ()

theorem σ1_models : Models ctxO σ1 := by
  intro i a e
  by_cases h1 : i = 1
  · subst h1; cases e; exact .rel _
  · by_cases h2 : i = 2
    · subst h2; cases e; exact .rel _
    · have ha := ctxO_ind h1 h2 e
      subst ha
      unfold σ1
      repeat' split
      all_goals first | exact absurd ‹_› h1 | exact absurd ‹_› h2 | exact .obj _

def σ2 : Nat → Val Bool := fun n => if n = 1 then .rel (fun a b => a = b)
  else if n = 2 then .rel (fun a b => a ≠ b) else .obj (n % 2 == 0)

theorem σ2_models : Models ctxO σ2 := by
  intro i a e
  by_cases h1 : i = 1
  · subst h1; cases e; exact .rel _
  · by_cases h2 : i = 2
    · subst h2; cases e; exact .rel _
    · have ha := ctxO_ind h1 h2 e
      subst ha
      unfold σ2
      repeat' split
      all_goals first | exact absurd ‹_› h1 | exact absurd ‹_› h2 | exact .obj _

/-- The context of #135, #137 and #138 has models over a singleton, over a
    two-element and over an infinite domain, so `soundS` is not vacuous there. -/
theorem ctxO_models : (∃ σ : Nat → Val Unit, Models ctxO σ) ∧ (∃ σ : Nat → Val Bool, Models ctxO σ) ∧
    (∃ σ : Nat → Val Nat, Models ctxO σ) :=
  ⟨⟨σ1, σ1_models⟩, ⟨σ2, σ2_models⟩, ⟨_, σO_models (fun _ _ => True) (fun _ _ => True)⟩⟩

/-- Supported types are witnessed over a singleton, predicates and relations included. -/
theorem singleton_witnesses : Witnessed (α := Unit) .ind ∧ Witnessed (α := Unit) (.arr .ind .prop) ∧
    Witnessed (α := Unit) rel2 ∧ Witnessed (α := Unit) .prop :=
  ⟨witnessed_sup () rfl, witnessed_sup () rfl, witnessed_sup () rfl, witnessed_sup () rfl⟩

/-- The #136 derivation of the #135 prenex form is inside the supported
    sub-calculus: it uses ∗2·1, ∗9·1, detachment and ∗9·13 only. -/
theorem PX_tracedS : TraceS ctxO .original PX := by
  have h10 : ctxO 10 = some .ind := rfl
  have h11 : ctxO 11 = some .ind := rfl
  have h12 : ctxO 12 = some .ind := rfl
  have bY2 : BodyAt ctxO .ind b0 := by unfold BodyAt; rd
  have bY : BodyAt ctxO .ind b1 := by unfold BodyAt; rd
  have bX : BodyAt ctxO .ind b2 := by unfold BodyAt; rd
  have bX1 : BodyAt ctxO .ind b3 := by unfold BodyAt; rd
  have rZ : Ready ctxO Z := by unfold Ready; rd
  have one : TraceS ctxO .original (disj (.neg Z) Z) := TraceS.pm21 (by pl) rZ
  have two : TraceS ctxO .original (ex b0) := TraceS.detach one (TraceS.pm91 h12 bY2)
  have three : TraceS ctxO .original (ex b1) := TraceS.detach two (TraceS.pm91 h11 bY)
  have four : TraceS ctxO .original (generalizeF 12 .ind (ex b1)) :=
    TraceS.generalize h12 (.inl (.inr (.inr rfl))) three
  have five : TraceS ctxO .original (ex b2) := TraceS.detach four (TraceS.pm91 h10 bX)
  have six : TraceS ctxO .original (generalizeF 11 .ind (ex b2)) :=
    TraceS.generalize h11 (.inr (.inl (.inr rfl))) five
  have seven : TraceS ctxO .original (ex b3) := TraceS.detach six (TraceS.pm91 h10 bX1)
  have occ : Occurs 10 (ex b3) := .inr (.inr (.inl (.inr rfl)))
  exact TraceS.generalize h10 occ seven

/-- So `PX` is true in every model of `ctxO` over every inhabited domain, by
    soundness of the sub-calculus, with no further hypothesis. -/
theorem PX_true {α : Type} (x : α) (σ : Nat → Val α) (m : Models ctxO σ) (ρ : Nat → Val α) :
    evalF σ PX ρ := soundS x PX_tracedS σ m ρ

/-! ## The extended calculus, supported -/

inductive XTraceS (G : Ctx) : F → Prop where
  | base {u : F} : TraceS G .original u → XTraceS G u
  | context {u w : F} : XAtStep u w → exS u = true → XTraceS G w → XTraceS G u
  | detach {u w : F} : XTraceS G u → XTraceS G (impliesF u w) → XTraceS G w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → XTraceS G u →
      XTraceS G (generalizeF y k u)

theorem XTraceS.toX {G : Ctx} {u : F} (d : XTraceS G u) : XTrace G u := by
  induction d with
  | base d => exact .base d.toTrace
  | context e _ _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy occ _ ih => exact .generalize hy occ ih

theorem xsoundS {G : Ctx} {u : F} {α : Type} (x : α) (d : XTraceS G u) :
    ∀ σ : Nat → Val α, Models G σ → ∀ ρ, evalF σ u ρ := by
  induction d with
  | base d => exact soundS x d
  | context e hs _ ih => exact fun σ m ρ => (xatstep_iff e (exw_of_exS x hs) σ ρ).mpr (ih σ m ρ)
  | detach _ _ ih jh => exact fun σ m ρ => (jh σ m ρ).resolve_left (fun n => n (ih σ m ρ))
  | generalize hy _ _ ih =>
    exact fun σ m ρ => (generalize_iff σ ρ _ _ _).mpr fun v hv => ih _ (update_models m hy hv) ρ

/-- Steps whose sources are supported. -/
inductive XStepsS : F → F → Prop
  | refl (u : F) : XStepsS u u
  | step {u w z : F} : XAtStep u w → exS u = true → XStepsS w z → XStepsS u z

theorem of_stepsS {G : Ctx} {u w : F} (s : XStepsS u w) (d : XTraceS G w) : XTraceS G u := by
  induction s with
  | refl => exact d
  | step e h _ ih => exact .context e h (ih d)

/-- The #136 chain for the #135 bodies, every source checked supported. -/
theorem chainXS : XStepsS Obs.mono PX :=
  (XStepsS.step (.left (.negative (.binder (.left (.base (.root .d02)))))) rfl
  (XStepsS.step (.left (.negative (.binder .ext06))) rfl
  (XStepsS.step (.left (.negative (.binder (.binder (.base (.root (.d03 (by pl)))))))) rfl
  (XStepsS.step (.left (.base (.root .d01))) rfl
  (XStepsS.step (.left (.binder (.base (.root .d02)))) rfl
  (XStepsS.step (.left (.binder (.binder (.base (.root .d01))))) rfl
  (XStepsS.step (.right (.left (.base (.root .d01)))) rfl
  (XStepsS.step (.right (.left (.binder (.base (.root .d02))))) rfl
  (XStepsS.step (.right (.base (.root .d08))) rfl
  (XStepsS.step (.right (.binder (.binder .ext03))) rfl
  (XStepsS.step .ext04 rfl
  (XStepsS.step (.binder .ext06) rfl
  (XStepsS.step (.binder (.binder .ext04)) rfl
  (XStepsS.step (.binder (.binder (.binder .ext05))) rfl
  (XStepsS.step (.binder (.binder (.binder (.binder .ext03)))) rfl
  (XStepsS.step (.binder (.binder (.binder (.binder (.binder .ext05))))) rfl
  (XStepsS.step (.binder (.binder (.binder (.binder (.binder (.binder (.right (.base (.root (.d06 (by pl))))))))))) rfl
  (XStepsS.step (.binder (.binder (.binder (.binder (.binder (.binder (.base (.root (.d06 (by pl)))))))))) rfl
  (XStepsS.refl _)))))))))))))))))))

/-- ∗9·21 at the #135 bodies, derived inside the supported extended calculus,
    hence true in every model of `ctxO` over every inhabited domain. -/
theorem pm921_exampleS : XTraceS ctxO Obs.mono := of_stepsS chainXS (.base PX_tracedS)

theorem pm921_example_true {α : Type} (x : α) (σ : Nat → Val α) (m : Models ctxO σ) (ρ : Nat → Val α) :
    evalF σ Obs.mono ρ := xsoundS x pm921_exampleS σ m ρ

end M2.SectionB.SupS
#print axioms M2.SectionB.SupS.witnessed_sup
#print axioms M2.SectionB.SupS.exw_of_exS
#print axioms M2.SectionB.SupS.TraceS.toTrace
#print axioms M2.SectionB.SupS.soundS
#print axioms M2.SectionB.SupS.instance_not_derivableS
#print axioms M2.SectionB.SupS.contraction_instance_not_derivableS
#print axioms M2.SectionB.SupS.trace_derives_badF
#print axioms M2.SectionB.SupS.badF_false
#print axioms M2.SectionB.SupS.trace_unsound
#print axioms M2.SectionB.SupS.bad_source_unsupported
#print axioms M2.SectionB.SupS.badF_not_supported
#print axioms M2.SectionB.SupS.σ1_models
#print axioms M2.SectionB.SupS.σ2_models
#print axioms M2.SectionB.SupS.ctxO_models
#print axioms M2.SectionB.SupS.singleton_witnesses
#print axioms M2.SectionB.SupS.PX_tracedS
#print axioms M2.SectionB.SupS.PX_true
#print axioms M2.SectionB.SupS.XTraceS.toX
#print axioms M2.SectionB.SupS.xsoundS
#print axioms M2.SectionB.SupS.of_stepsS
#print axioms M2.SectionB.SupS.chainXS
#print axioms M2.SectionB.SupS.pm921_exampleS
#print axioms M2.SectionB.SupS.pm921_example_true
