import Research.M2.TypedSemantics

/-
CL-102 · Models of the typed interpretation, and what its soundness gives.
Experimental, AI-drafted, pending review by Codex.
-/
namespace M2.SectionB.Typed
open T F Q Scope921 XScope GenX SupS G911X RouteA Obs
open M2.TwoBinder

variable {α : Type}

/-! ## Model witnesses -/

/-- A typed model of the shared context over any inhabited domain: the two
    relation names get genuine relations, every other name an individual. -/
def σA (x : α) (RA RB : α → α → Prop) : Nat → TV α := fun n =>
  if n = 1 then some ⟨rel2, (RA : Dom α rel2)⟩
  else if n = 2 then some ⟨rel2, (RB : Dom α rel2)⟩ else some ⟨.ind, (x : Dom α .ind)⟩

theorem σA_models (x : α) (RA RB : α → α → Prop) : TModels ctxO (σA x RA RB) := by
  intro i a e
  by_cases h1 : i = 1
  · subst h1; cases e; exact ⟨RA, rfl⟩
  · by_cases h2 : i = 2
    · subst h2; cases e; exact ⟨RB, rfl⟩
    · have : a = .ind := by simp [ctxO, h1, h2] at e; exact e.symm
      subst this; exact ⟨x, by simp [σA, h1, h2]⟩

theorem typed_models_exist (x : α) : ∃ σ : Nat → TV α, TModels ctxO σ :=
  ⟨σA x (fun _ _ => True) (fun _ _ => True), σA_models _ _ _⟩

/-- Every type has a value in every typed model, function types included. -/
theorem every_type_inhabited (x : α) (k : Ty) : Nonempty (Dom α k) := dom_nonempty x k

/-! ## The formula behind `trace_unsound` is valid in the typed interpretation -/

theorem badF_typed_valid (x : α) : ∀ σ : Nat → TV α, TModels ctxO σ → ∀ ρ, tF σ badF ρ :=
  tsound x trace_derives_badF

/-! ## Non-derivability in the unrestricted calculi (#135 instances) -/

def σN (RA RB : Nat → Nat → Prop) : Nat → TV Nat := fun n =>
  if n = 1 then some ⟨rel2, (RA : Dom Nat rel2)⟩
  else if n = 2 then some ⟨rel2, (RB : Dom Nat rel2)⟩ else some ⟨.ind, (n : Dom Nat .ind)⟩

theorem σN_models (RA RB : Nat → Nat → Prop) : TModels ctxO (σN RA RB) := by
  intro i a e
  by_cases h1 : i = 1
  · subst h1; cases e; exact ⟨RA, rfl⟩
  · by_cases h2 : i = 2
    · subst h2; cases e; exact ⟨RB, rfl⟩
    · have : a = .ind := by simp [ctxO, h1, h2] at e; exact e.symm
      subst this; exact ⟨i, by simp [σN, h1, h2]⟩

theorem σN_obj {RA RB : Nat → Nat → Prop} {n : Nat} (h : 3 ≤ n) : σN RA RB n = some ⟨.ind, (n : Dom Nat .ind)⟩ := by
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  simp [σN, h1, h2]

theorem tevalA {RA RB : Nat → Nat → Prop} {a b : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (ρ : Nat → TV Nat) :
    tF (σN RA RB) (Af a b) ρ ↔ RA a b := by
  show taccepts (tapp (tapp (σN RA RB 1) (σN RA RB a)) (σN RA RB b)) ↔ _
  have e : σN RA RB 1 = some ⟨rel2, (RA : Dom Nat rel2)⟩ := by simp [σN]
  rw [σN_obj ha, σN_obj hb, e]
  exact Iff.rfl

theorem tevalB {RA RB : Nat → Nat → Prop} {a b : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (ρ : Nat → TV Nat) :
    tF (σN RA RB) (Bf a b) ρ ↔ RB a b := by
  show taccepts (tapp (tapp (σN RA RB 2) (σN RA RB a)) (σN RA RB b)) ↔ _
  have e : σN RA RB 2 = some ⟨rel2, (RB : Dom Nat rel2)⟩ := by simp [σN]
  rw [σN_obj ha, σN_obj hb, e]
  exact Iff.rfl

theorem instance_invalidT {s₁ s₂ s₃ s₄ : Nat} (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (h₄ : 3 ≤ s₄)
    (hy : s₂ ≠ 12) :
    ¬ tF (σN (fun a b => ¬ (a = s₁ ∧ b = s₂)) (fun _ _ => False)) (MI s₁ s₂ s₃ s₄) (fun _ => none) := by
  intro h
  rcases h with h | h
  · apply h; exact .inl (fun k => ((tevalA h₁ h₂ _).mp k) ⟨rfl, rfl⟩)
  · rcases h with h | h
    · apply h; exact (tevalA h₃ (by omega) _).mpr (fun ⟨_, e⟩ => hy e.symm)
    · exact (tevalB (by omega) h₄ _).mp h

theorem contraction_instance_invalidT {s₁ s₂ s₃ : Nat} (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃)
    (hw : s₃ ≠ 12) :
    ¬ tF (σN (fun _ b => b = 12) (fun _ _ => False)) (MCI s₁ s₂ s₃) (fun _ => none) := by
  intro h
  rcases h with h | h
  · exact h (.inr ((tevalA h₂ (by omega) _).mpr rfl))
  · exact hw ((tevalA (by omega) h₃ _).mp h)

/-- **#135 recovered in the original calculus.** The instances that the #129
    route would need are not derivable in `Trace`, with no restriction and no
    hypothesis. -/
theorem instance_not_derivable_trace {s₁ s₂ s₃ s₄ : Nat} {m : Method}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 12) :
    ¬ Trace ctxO m (MI s₁ s₂ s₃ s₄) := fun d =>
  instance_invalidT h₁ h₂ h₃ h₄ hy (tsound (0 : Nat) d _ (σN_models _ _) _)

theorem contraction_instance_not_derivable_trace {s₁ s₂ s₃ : Nat} {m : Method}
    (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (hw : s₃ ≠ 12) : ¬ Trace ctxO m (MCI s₁ s₂ s₃) := fun d =>
  contraction_instance_invalidT h₂ h₃ hw (tsound (0 : Nat) d _ (σN_models _ _) _)

/-- The same instances are not derivable in the extended or the generalized
    calculus either. -/
theorem instance_not_derivable_G {s₁ s₂ s₃ s₄ : Nat}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 12) :
    ¬ GTrace ctxO (MI s₁ s₂ s₃ s₄) := fun d =>
  instance_invalidT h₁ h₂ h₃ h₄ hy (tgsound (0 : Nat) d _ (σN_models _ _) _)

theorem contraction_instance_not_derivable_G {s₁ s₂ s₃ : Nat}
    (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (hw : s₃ ≠ 12) : ¬ GTrace ctxO (MCI s₁ s₂ s₃) := fun d =>
  contraction_instance_invalidT h₂ h₃ hw (tgsound (0 : Nat) d _ (σN_models _ _) _)

theorem instance_not_derivable_X {s₁ s₂ s₃ s₄ : Nat}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 12) :
    ¬ XTrace ctxO (MI s₁ s₂ s₃ s₄) := fun d =>
  instance_invalidT h₁ h₂ h₃ h₄ hy (txsound (0 : Nat) d _ (σN_models _ _) _)

/-- Consistency: none of the three unrestricted calculi derives `A(3, 4) ∧ ¬A(3, 4)`
    style contradictions; concretely, none derives the negated tautology. -/
theorem consistent_G : ¬ GTrace ctxO (.neg (disj (.neg (Af 3 4)) (Af 3 4))) := fun d => by
  have := tgsound (0 : Nat) d _ (σN_models (fun _ _ => True) (fun _ _ => True)) (fun _ => none)
  exact this (Classical.em _).symm

/-! ## Preservation of typing, and its exact limit -/

/-- Every term-level quantifier is over individuals. -/
def IndQ : T → Prop
  | .free _ => True
  | .bound _ => True
  | .app f a => IndQ f ∧ IndQ a
  | .all a b => a = .ind ∧ IndQ b

def TEnv (B : Ctx) (ρ : Nat → TV α) : Prop :=
  ∀ i a, B i = some a → ∃ v : Dom α a, ρ i = some ⟨a, v⟩

/-- A well-typed term whose quantifiers range over individuals evaluates to a
    value of its own type. -/
theorem tev_typed {G B : Ctx} {t : T} {k : Ty} (h : Has G B t k) :
    IndQ t → ∀ {σ ρ : Nat → TV α}, TModels G σ → TEnv B ρ → ∃ v : Dom α k, tev σ t ρ = some ⟨k, v⟩ := by
  induction h with
  | var p => intro _ σ ρ m _; exact m _ _ p
  | idx p => intro _ σ ρ _ e; exact e _ _ p
  | @ap B f u a b _ _ ih jh =>
    intro hq σ ρ m e
    obtain ⟨fv, hf⟩ := ih hq.1 m e
    obtain ⟨uv, hu⟩ := jh hq.2 m e
    refine ⟨fv uv, ?_⟩
    show tapp (tev σ f ρ) (tev σ u ρ) = _
    rw [hf, hu]
    simp [tapp]
  | @quant B a t _ _ =>
    intro hq σ ρ _ _
    obtain ⟨ha, _⟩ := hq
    subst ha
    exact ⟨_, rfl⟩

/-- The limit, inherited unchanged from `evaluate`: a well-typed term that
    quantifies over propositions has no value. -/
theorem typed_term_uninterpreted :
    Has ctxO (fun _ => none) (.all .prop (.bound 0)) .prop ∧
      ∀ (σ ρ : Nat → TV α), tev σ (.all .prop (.bound 0)) ρ = none :=
  ⟨.quant (.idx rfl), fun _ _ => rfl⟩

end M2.SectionB.Typed

#print axioms M2.SectionB.Typed.σA_models
#print axioms M2.SectionB.Typed.typed_models_exist
#print axioms M2.SectionB.Typed.every_type_inhabited
#print axioms M2.SectionB.Typed.badF_typed_valid
#print axioms M2.SectionB.Typed.σN_models
#print axioms M2.SectionB.Typed.tevalA
#print axioms M2.SectionB.Typed.instance_invalidT
#print axioms M2.SectionB.Typed.contraction_instance_invalidT
#print axioms M2.SectionB.Typed.instance_not_derivable_trace
#print axioms M2.SectionB.Typed.contraction_instance_not_derivable_trace
#print axioms M2.SectionB.Typed.instance_not_derivable_G
#print axioms M2.SectionB.Typed.contraction_instance_not_derivable_G
#print axioms M2.SectionB.Typed.instance_not_derivable_X
#print axioms M2.SectionB.Typed.consistent_G
#print axioms M2.SectionB.Typed.tev_typed
#print axioms M2.SectionB.Typed.typed_term_uninterpreted
