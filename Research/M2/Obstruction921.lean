import Research.M2.TraceSoundness

/-
CL-053 · Where the ∗9·21 method of #129 breaks down.

CORRECTED 30 December 2026. Two things have changed since this was written.
* `instance_not_derivable` and `contraction_instance_not_derivable` are VACUOUS: they
  assume `StepsHold ctxO Nat`, which is false (`ISound.stepsHold_ctxO_false`). The
  countermodels stand. Non-derivability of the same instances is proved without that
  assumption in `TypedModels.lean` (`Typed.instance_not_derivable_trace`,
  `Typed.contraction_instance_not_derivable_trace`).
* Whether `mono` is derivable in `Trace` is no longer open. It is: `TRules.mono_traced`
  in `TraceQuantified.lean`, by a route that does not move the quantifiers of φ and ψ.
  Only the prenex method of #129 fails here.

Bodies: φx = (∃y).A(x,y), ψx = (∃y).B(x,y); target ∗9·21 (universal case),
`mono` = (x).φx ⊃ ψx .⊃: (x).φx .⊃. (x).ψx. A and B are the names 1 and 2.

Four claims, kept apart:

* Strategy: #129 prenexes with existing AtStep cases (`chain`, 14 steps, to `P`
  with prefix ∀x₂ ∃x ∃y ∀y′ ∃x₁ ∀y₁ ∃y₂), then instantiates every ∃ once and
  closes with ∗2·1, ∗9·1 and ∗9·13. At each combining step the outer quantifier
  is forced: `ex_univ`, `univ_ex`, `ex_ex`, `univ_univ`, and `head_kept` shows a
  step never changes a binder's quantifier. That `P` is the only prenex form
  reachable from `mono` is NOT proved here.
* Instantiation: y is existential and lies outside the universal y₁, so y cannot
  be instantiated by y₁ (∗9·13 would close that occurrence too). Every instance
  with s₂ ≠ y₁ has a countermodel (`instance_invalid`), so it is not derivable
  (`Typed.instance_not_derivable_trace`). With y := y₁ the
  instance is valid (`matched_instance_valid`).
* Definitional: `P` differs from the order that one instantiation needs
  (`prenex_differs`).
* Semantics: there is no semantic obstruction. `P` and `mono` are valid in every
  model (`prenex_valid`, `mono_valid`). `mono` is also derivable in
  `Trace` (`TRules.mono_traced`); nothing here says it is not.

AI-drafted, pending review.
-/namespace M2.SectionB.Obs
open T F Q Scope921

abbrev A (a b : T) : F := .atom (app (app (free 1) a) b)
abbrev B (a b : T) : F := .atom (app (app (free 2) a) b)
abbrev u : F := ex (A (bound 1) (bound 0))
abbrev v : F := ex (B (bound 1) (bound 0))
abbrev mono : F := impliesF (every (impliesF u v)) (impliesF (every u) (every v))

inductive Steps : F → F → Prop
  | refl (u : F) : Steps u u
  | step {u w z : F} : AtStep u w → Steps w z → Steps u z

theorem plA (i j : Nat) : Plain (A (bound i) (bound j)) := ⟨⟨True.intro,True.intro⟩,True.intro⟩
theorem plB (i j : Nat) : Plain (B (bound i) (bound j)) := ⟨⟨True.intro,True.intro⟩,True.intro⟩

macro "pl" : tactic => `(tactic| repeat (first | exact True.intro | constructor))
abbrev M : F := disj (.neg (disj (.neg (A (bound 5) (bound 4))) (B (bound 5) (bound 3))))
  (disj (.neg (A (bound 2) (bound 1))) (B (bound 6) (bound 0)))
abbrev P : F := every (ex (ex (every (ex (every (ex M))))))
theorem chain : Steps mono P :=
  (Steps.step (.left (.negative (.binder (.left (.root .d02)))))
  (Steps.step (.left (.negative (.binder (.root .d07))))
  (Steps.step (.left (.root .d01))
  (Steps.step (.left (.binder (.root .d01)))
  (Steps.step (.left (.binder (.binder (.root .d02))))
  (Steps.step (.right (.left (.root .d01)))
  (Steps.step (.right (.left (.binder (.root .d02))))
  (Steps.step (.right (.root .d08))
  (Steps.step (.right (.binder (.binder (.root .d07))))
  (Steps.step (.root .d08)
  (Steps.step (.binder (.binder .bothExist))
  (Steps.step (.binder (.binder (.binder (.root .d07))))
  (Steps.step (.binder (.binder (.binder (.binder (.binder (.root (.d04 (by pl))))))))
  (Steps.step (.binder (.binder (.binder (.binder (.binder (.binder (.root (.d06 (by pl)))))))))
  (Steps.refl _)))))))))))))))

/-! Forced order at each combining step. -/

theorem ex_univ {a b : Ty} {r p w : F} (h : AtStep (disj (.bind exist b r) (.bind univ a p)) w) :
    w = .bind univ a (.bind exist b (disj (insertOuter r) (shift p))) ∨
    (∃ r', AtStep (.bind exist b r) r' ∧ w = disj r' (.bind univ a p)) ∨
    (∃ p', AtStep (.bind univ a p) p' ∧ w = disj (.bind exist b r) p') := by
  cases h with
  | root d =>
    cases d with
    | d04 hp => exact hp.elim
    | d05 hp => exact hp.elim
    | d08 => exact .inl rfl
  | left e => exact .inr (.inl ⟨_, e, rfl⟩)
  | right e => exact .inr (.inr ⟨_, e, rfl⟩)

theorem univ_ex {a b : Ty} {p r w : F} (h : AtStep (disj (.bind univ a p) (.bind exist b r)) w) :
    w = .bind univ a (.bind exist b (disj (shift p) (insertOuter r))) ∨
    (∃ p', AtStep (.bind univ a p) p' ∧ w = disj p' (.bind exist b r)) ∨
    (∃ r', AtStep (.bind exist b r) r' ∧ w = disj (.bind univ a p) r') := by
  cases h with
  | root d =>
    cases d with
    | d03 hp => exact hp.elim
    | d06 hp => exact hp.elim
    | d07 => exact .inl rfl
  | left e => exact .inr (.inl ⟨_, e, rfl⟩)
  | right e => exact .inr (.inr ⟨_, e, rfl⟩)

theorem ex_ex {a b : Ty} {r p w : F} (h : AtStep (disj (.bind exist a r) (.bind exist b p)) w) :
    w = .bind exist a (disj r (shift (.bind exist b p))) ∨
    (∃ r', AtStep (.bind exist a r) r' ∧ w = disj r' (.bind exist b p)) ∨
    (∃ p', AtStep (.bind exist b p) p' ∧ w = disj (.bind exist a r) p') := by
  cases h with
  | root d =>
    cases d with
    | d05 hp => exact hp.elim
    | d06 hp => exact hp.elim
  | bothExist => exact .inl rfl
  | left e => exact .inr (.inl ⟨_, e, rfl⟩)
  | right e => exact .inr (.inr ⟨_, e, rfl⟩)

theorem univ_univ {a b : Ty} {p r w : F} (h : AtStep (disj (.bind univ a p) (.bind univ b r)) w) :
    w = .bind univ a (disj p (shift (.bind univ b r))) ∨
    (∃ p', AtStep (.bind univ a p) p' ∧ w = disj p' (.bind univ b r)) ∨
    (∃ r', AtStep (.bind univ b r) r' ∧ w = disj (.bind univ a p) r') := by
  cases h with
  | root d =>
    cases d with
    | d03 hp => exact hp.elim
    | d04 hp => exact hp.elim
  | bothUniv => exact .inl rfl
  | left e => exact .inr (.inl ⟨_, e, rfl⟩)
  | right e => exact .inr (.inr ⟨_, e, rfl⟩)

/-- A step never changes the outer quantifier of a quantified formula. -/
theorem head_kept {q : Q} {a : Ty} {p w : F} (h : AtStep (.bind q a p) w) :
    ∃ p', AtStep p p' ∧ w = .bind q a p' := by
  cases h with
  | root d => cases d
  | binder e => exact ⟨_, e, rfl⟩


/-! The single instantiation that #129's method needs. Universal names: x₂ = 10,
y′ = 11, y₁ = 12. The existentials x, y, x₁, y₂ get the names s₁ … s₄. -/

abbrev Af (a b : Nat) : F := A (free a) (free b)
abbrev Bf (a b : Nat) : F := B (free a) (free b)
abbrev MI (s₁ s₂ s₃ s₄ : Nat) : F :=
  disj (.neg (disj (.neg (Af s₁ s₂)) (Bf s₁ 11))) (disj (.neg (Af s₃ 12)) (Bf 10 s₄))

abbrev rel2 : Ty := .arr .ind (.arr .ind .prop)
def ctxO : Ctx := fun n => if n = 1 then some rel2 else if n = 2 then some rel2 else some .ind

/-- The body of a quantified formula. -/
def bodyOf : F → F
  | .bind _ _ p => p
  | f => f

/-- `MI` is exactly P's matrix opened at x₂ = 10, x = s₁, y = s₂, y′ = 11,
x₁ = s₃, y₁ = 12, y₂ = s₄, outermost first. -/
theorem MI_opens (s₁ s₂ s₃ s₄ : Nat) :
    instantiateF (free s₄) (bodyOf (instantiateF (free 12) (bodyOf (instantiateF (free s₃)
      (bodyOf (instantiateF (free 11) (bodyOf (instantiateF (free s₂) (bodyOf (instantiateF (free s₁)
        (bodyOf (instantiateF (free 10) (bodyOf P))))))))))))) = MI s₁ s₂ s₃ s₄ := rfl

section semantics
open M2.TwoBinder M2.Soundness M2.TraceSoundness

def σO (RA RB : Nat → Nat → Prop) : Nat → Val Nat :=
  fun n => if n = 1 then .rel RA else if n = 2 then .rel RB else .obj n

theorem σO_obj {RA RB : Nat → Nat → Prop} {n : Nat} (h : 3 ≤ n) : σO RA RB n = .obj n := by
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  simp [σO, h1, h2]

theorem σO_models (RA RB : Nat → Nat → Prop) : Models ctxO (σO RA RB) := by
  intro i a e
  by_cases h1 : i = 1
  · subst h1; cases e; exact .rel RA
  · by_cases h2 : i = 2
    · subst h2; cases e; exact .rel RB
    · have : a = .ind := by simp [ctxO, h1, h2] at e; exact e.symm
      subst this; simp [σO, h1, h2]; exact .obj i

theorem evalA {RA RB : Nat → Nat → Prop} {a b : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (ρ : Nat → Val Nat) :
    evalF (σO RA RB) (Af a b) ρ ↔ RA a b := by
  show accepts (applyVal (applyVal (σO RA RB 1) (σO RA RB a)) (σO RA RB b)) ↔ _
  rw [σO_obj ha, σO_obj hb]; exact Iff.rfl

theorem evalB {RA RB : Nat → Nat → Prop} {a b : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (ρ : Nat → Val Nat) :
    evalF (σO RA RB) (Bf a b) ρ ↔ RB a b := by
  show accepts (applyVal (applyVal (σO RA RB 2) (σO RA RB a)) (σO RA RB b)) ↔ _
  rw [σO_obj ha, σO_obj hb]; exact Iff.rfl

/-- Unless y is instantiated by y₁, the instance has a countermodel. -/
theorem instance_invalid {s₁ s₂ s₃ s₄ : Nat} (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (h₄ : 3 ≤ s₄)
    (hy : s₂ ≠ 12) :
    ¬ evalF (σO (fun a b => ¬ (a = s₁ ∧ b = s₂)) (fun _ _ => False)) (MI s₁ s₂ s₃ s₄) (fun _ => .invalid) := by
  intro h
  rcases h with h | h
  · apply h; exact .inl (fun k => ((evalA h₁ h₂ _).mp k) ⟨rfl, rfl⟩)
  · rcases h with h | h
    · apply h; exact (evalA h₃ (by omega) _).mpr (fun ⟨_, e⟩ => hy e.symm)
    · exact (evalB (by omega) h₄ _).mp h

/-- **Vacuous.** Relative to the step provision of #131, no such instance is derivable. The
    provision is false for `ctxO` (`ISound.stepsHold_ctxO_false`). The same conclusion without
    it: `Typed.instance_not_derivable_trace`. -/
theorem instance_not_derivable {s₁ s₂ s₃ s₄ : Nat} {m : Method}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 12)
    (hs : StepsHold ctxO Nat) : ¬ Trace ctxO m (MI s₁ s₂ s₃ s₄) := fun d =>
  instance_invalid h₁ h₂ h₃ h₄ hy (sound_given_steps d hs _ (σO_models _ _) _)

/-- Control: with y := y₁ (and x = x₁ = x₂, y₂ = y′) the instance is valid. -/
theorem matched_instance_valid (RA RB : Nat → Nat → Prop) (ρ : Nat → Val Nat) :
    evalF (σO RA RB) (MI 10 12 10 11) ρ := by
  rw [show evalF (σO RA RB) (MI 10 12 10 11) ρ ↔
      (¬ (¬ RA 10 12 ∨ RB 10 11) ∨ (¬ RA 10 12 ∨ RB 10 11)) from
    or_congr (not_congr (or_congr (not_congr (evalA (by omega) (by omega) _)) (evalB (by omega) (by omega) _)))
      (or_congr (not_congr (evalA (by omega) (by omega) _)) (evalB (by omega) (by omega) _))]
  exact (Classical.em _).symm



section valid
open M2.TwoBinder M2.Soundness
variable {α : Type}

/-- Truth of the two-place atom k(a, b) under σ. -/
abbrev ap (σ : Nat → Val α) (k : Nat) (a b : α) : Prop :=
  accepts (applyVal (applyVal (σ k) (.obj a)) (.obj b))

/-- The prenex form is valid in every model: the obstruction is not semantic. -/
theorem prenex_valid (σ : Nat → Val α) (ρ : Nat → Val α) : evalF σ P ρ := by
  intro v₂ hv₂
  cases hv₂ with
  | obj x₂ =>
  by_cases hc : ∃ y₀, ap σ 1 x₂ y₀ ∧ ∀ y', ¬ ap σ 2 x₂ y'
  · obtain ⟨y₀, ha, hb⟩ := hc
    refine ⟨.obj x₂, .obj x₂, .obj y₀, .obj y₀, ?_⟩
    intro w hw
    cases hw with
    | obj y' =>
    refine ⟨.obj x₂, .obj x₂, ?_⟩
    intro w₁ hw₁
    cases hw₁ with
    | obj y₁ =>
    refine ⟨.obj x₂, .obj x₂, .inl ?_⟩
    intro k
    rcases k with k | k
    · exact k ha
    · exact hb y' k
  · refine ⟨.obj x₂, .obj x₂, .obj x₂, .obj x₂, ?_⟩
    intro w hw
    cases hw with
    | obj y' =>
    refine ⟨.obj x₂, .obj x₂, ?_⟩
    intro w₁ hw₁
    cases hw₁ with
    | obj y₁ =>
    by_cases ha : ap σ 1 x₂ y₁
    · have : ∃ y'', ap σ 2 x₂ y'' :=
        Classical.byContradiction fun n => hc ⟨y₁, ha, fun y'' k => n ⟨y'', k⟩⟩
      obtain ⟨y'', hb⟩ := this
      exact ⟨.obj y'', .obj y'', .inr (.inr hb)⟩
    · exact ⟨.obj x₂, .obj x₂, .inr (.inl ha)⟩

/-- The ∗9·21 instance itself is valid as well. -/
theorem mono_valid (σ : Nat → Val α) (ρ : Nat → Val α) : evalF σ mono ρ := by
  by_cases h : evalF σ (every (impliesF u v)) ρ
  · refine .inr ?_
    by_cases k : evalF σ (every u) ρ
    · refine .inr ?_
      intro w hw
      exact ((h w hw).resolve_left (fun n => n (k w hw)))
    · exact .inl k
  · exact .inl h

end valid

/-- The order the single instantiation would need (y inside y₁) differs from P. -/
abbrev needed : F := every (ex (ex (every (every (ex (ex M))))))
theorem prenex_differs : P ≠ needed := fun h => by cases h

end semantics

/-! ## The same obstruction for ∗1·2 at p = (x):(∃y).φ(x,y) (CL-056 test case)

Contraction (p ∨ p) ⊃ p, with the predicate φ = A. The forced prenex form is
∀z ∃x ∃x′ ∀y ∃w ∀y′ (∼(φ(x,y) ∨ φ(x′,y′)) ∨ φ(z,w)). One instantiation
would need w to be both y and y′, and y′ lies inside w. -/

abbrev pC : F := every (ex (A (bound 1) (bound 0)))
abbrev taut : F := impliesF (disj pC pC) pC
abbrev MC : F := disj (.neg (disj (A (bound 4) (bound 2)) (A (bound 3) (bound 0)))) (A (bound 5) (bound 1))
abbrev PC : F := every (ex (ex (every (ex (every MC)))))

theorem chainC : Steps taut PC :=
  (Steps.step (.left (.negative .bothUniv))
  (Steps.step (.left (.negative (.binder (.root .d08))))
  (Steps.step (.left (.negative (.binder (.binder (.binder (.root (.d06 (by pl))))))))
  (Steps.step (.left (.root .d01))
  (Steps.step (.left (.binder (.root .d01)))
  (Steps.step (.left (.binder (.binder (.root .d02))))
  (Steps.step (.left (.binder (.binder (.binder (.root .d02)))))
  (Steps.step (.root .d08)
  (Steps.step (.binder (.binder .bothExist))
  (Steps.step (.binder (.binder (.binder (.root .d07))))
  (Steps.step (.binder (.binder (.binder (.binder (.binder (.root (.d03 (by pl))))))))
  (Steps.refl _))))))))))))

/-- Universal names z = 10, y = 11, y′ = 12; existentials x, x′, w get s₁, s₂, s₃. -/
abbrev MCI (s₁ s₂ s₃ : Nat) : F := disj (.neg (disj (Af s₁ 11) (Af s₂ 12))) (Af 10 s₃)

theorem MCI_opens (s₁ s₂ s₃ : Nat) :
    instantiateF (free 12) (bodyOf (instantiateF (free s₃) (bodyOf (instantiateF (free 11)
      (bodyOf (instantiateF (free s₂) (bodyOf (instantiateF (free s₁)
        (bodyOf (instantiateF (free 10) (bodyOf PC))))))))))) = MCI s₁ s₂ s₃ := rfl

section contraction
open M2.TwoBinder M2.Soundness M2.TraceSoundness

theorem contraction_instance_invalid {s₁ s₂ s₃ : Nat} (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃)
    (hw : s₃ ≠ 12) :
    ¬ evalF (σO (fun _ b => b = 12) (fun _ _ => False)) (MCI s₁ s₂ s₃) (fun _ => .invalid) := by
  intro h
  rcases h with h | h
  · exact h (.inr ((evalA h₂ (by omega) _).mpr rfl))
  · exact hw ((evalA (by omega) h₃ _).mp h)

/-- **Vacuous**, for the same reason. The same conclusion without the provision:
    `Typed.contraction_instance_not_derivable_trace`. -/
theorem contraction_instance_not_derivable {s₁ s₂ s₃ : Nat} {m : Method}
    (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (hw : s₃ ≠ 12)
    (hs : StepsHold ctxO Nat) : ¬ Trace ctxO m (MCI s₁ s₂ s₃) := fun d =>
  contraction_instance_invalid h₂ h₃ hw (sound_given_steps d hs _ (σO_models _ _) _)

end contraction

section contractionValid
open M2.TwoBinder M2.Soundness
variable {α : Type}

/-- The contraction instance is valid in every model. -/
theorem taut_valid (σ : Nat → Val α) (ρ : Nat → Val α) : evalF σ taut ρ := by
  by_cases h : evalF σ pC ρ
  · exact .inr h
  · exact .inl (fun k => k.elim h h)

end contractionValid

end M2.SectionB.Obs

#print axioms M2.SectionB.Obs.chain
#print axioms M2.SectionB.Obs.ex_univ
#print axioms M2.SectionB.Obs.univ_ex
#print axioms M2.SectionB.Obs.ex_ex
#print axioms M2.SectionB.Obs.univ_univ
#print axioms M2.SectionB.Obs.head_kept
#print axioms M2.SectionB.Obs.prenex_differs
#print axioms M2.SectionB.Obs.MI_opens
#print axioms M2.SectionB.Obs.instance_invalid
#print axioms M2.SectionB.Obs.instance_not_derivable
#print axioms M2.SectionB.Obs.matched_instance_valid
#print axioms M2.SectionB.Obs.prenex_valid
#print axioms M2.SectionB.Obs.mono_valid
#print axioms M2.SectionB.Obs.chainC
#print axioms M2.SectionB.Obs.MCI_opens
#print axioms M2.SectionB.Obs.contraction_instance_invalid
#print axioms M2.SectionB.Obs.contraction_instance_not_derivable
#print axioms M2.SectionB.Obs.taut_valid
