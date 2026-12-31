import Research.M2.Obstruction921

/-
CL-065 · ∗9·21 in the unchanged calculus for a universal antecedent body and
an existential consequent body: φx = (y).A(x,y), ψx = (∃y).B(x,y).

The forced prenex order (#135's lemmas) is ∀x₂ ∃x ∀y ∃x₁ ∀y′ ∃y₁ ∃y₂. Here each
existential lies inside the universal it is matched with, so #129's method
works. With φ and ψ both existential (#135), both universal, or φ existential
and ψ universal, the forced order puts one existential outside its partner
(pen and paper for the last two). No rule is added. AI-drafted, pending review.

CORRECTED 30 December 2026. `uu_instance_not_derivable` and `eu_instance_not_derivable`
are VACUOUS: they assume `StepsHold ctxO Nat`, which is false
(`ISound.stepsHold_ctxO_false`). The countermodels (`uu_instance_invalid`,
`eu_instance_invalid`) stand. `Recover137.lean` proves non-derivability in the supported
calculus `SupS.TraceS`, which is weaker than `Trace`. The failure of one prenex order
does not show that ∗9·21 is underivable at these bodies.
-/
namespace M2.SectionB.Restricted
open T F Q Scope921 Obs

abbrev u' : F := every (A (bound 1) (bound 0))
abbrev mono' : F := impliesF (every (impliesF u' v)) (impliesF (every u') (every v))

abbrev MR : F := disj (.neg (disj (.neg (A (bound 5) (bound 4))) (B (bound 5) (bound 2))))
  (disj (.neg (A (bound 3) (bound 1))) (B (bound 6) (bound 0)))
abbrev PR : F := every (ex (every (ex (every (ex (ex MR))))))

/-- Fifteen existing AtStep steps, all forced, reach `PR`. -/
theorem chainR : Steps mono' PR :=
  (Steps.step (.left (.negative (.binder (.left (.root .d01)))))
  (Steps.step (.left (.negative (.binder .bothExist)))
  (Steps.step (.left (.negative (.binder (.binder (.root (.d06 (by pl)))))))
  (Steps.step (.left (.root .d01))
  (Steps.step (.left (.binder (.root .d02)))
  (Steps.step (.left (.binder (.binder (.root .d02))))
  (Steps.step (.right (.left (.root .d01)))
  (Steps.step (.right (.left (.binder (.root .d01))))
  (Steps.step (.right (.root .d08))
  (Steps.step (.right (.binder (.binder .bothExist)))
  (Steps.step (.right (.binder (.binder (.binder (.root (.d06 (by pl)))))))
  (Steps.step (.root .d08)
  (Steps.step (.binder (.binder (.root .d07)))
  (Steps.step (.binder (.binder (.binder (.binder (.root .d07)))))
  (Steps.step (.binder (.binder (.binder (.binder (.binder (.binder (.root (.d06 (by pl)))))))))
  (Steps.refl _))))))))))))))))

theorem of_steps {G : Ctx} {u w : F} (s : Steps u w) (d : Trace G .original w) : Trace G .original u := by
  induction s with
  | refl => exact d
  | step e _ ih => exact .context e (ih d)

macro "rd" : tactic =>
  `(tactic| repeat (first
    | exact Has.ap (Has.ap (Has.var rfl) (Has.idx rfl)) (Has.idx rfl)
    | exact Has.ap (Has.ap (Has.var rfl) (Has.var rfl)) (Has.idx rfl)
    | exact Has.ap (Has.ap (Has.var rfl) (Has.idx rfl)) (Has.var rfl)
    | exact Has.ap (Has.ap (Has.var rfl) (Has.var rfl)) (Has.var rfl)
    | (show _ < _; decide) | exact True.intro | constructor))

/-- Names: x₂ = 10, y = 11, y′ = 12. -/
abbrev Z : F := disj (.neg (Af 10 11)) (Bf 10 12)
abbrev c0 : F := disj (.neg Z) (disj (.neg (Af 10 11)) (B (free 10) (bound 0)))
abbrev c1 : F := ex (disj (.neg (disj (.neg (Af 10 11)) (Bf 10 12)))
  (disj (.neg (A (free 10) (bound 1))) (B (free 10) (bound 0))))
abbrev c2 : F := every (ex (ex (disj (.neg (disj (.neg (Af 10 11)) (B (free 10) (bound 2))))
  (disj (.neg (A (bound 3) (bound 1))) (B (free 10) (bound 0))))))
abbrev c3 : F := every (ex (every (ex (ex (disj (.neg (disj (.neg (A (bound 5) (bound 4))) (B (bound 5) (bound 2))))
  (disj (.neg (A (bound 3) (bound 1))) (B (free 10) (bound 0))))))))

theorem PR_traced : Trace ctxO .original PR := by
  have h10 : ctxO 10 = some .ind := rfl
  have h11 : ctxO 11 = some .ind := rfl
  have h12 : ctxO 12 = some .ind := rfl
  have b0' : BodyAt ctxO .ind c0 := by unfold BodyAt; rd
  have b1' : BodyAt ctxO .ind c1 := by unfold BodyAt; rd
  have b2' : BodyAt ctxO .ind c2 := by unfold BodyAt; rd
  have b3' : BodyAt ctxO .ind c3 := by unfold BodyAt; rd
  have rZ : Ready ctxO Z := by unfold Ready; rd
  have one : Trace ctxO .original (disj (.neg Z) Z) := Trace.pm21 (by pl) rZ
  have two : Trace ctxO .original (ex c0) := Trace.detach one (Trace.pm91 h12 b0')
  have three : Trace ctxO .original (ex c1) := Trace.detach two (Trace.pm91 h11 b1')
  have four : Trace ctxO .original (generalizeF 12 .ind (ex c1)) :=
    Trace.generalize h12 (.inl (.inr (.inr rfl))) three
  have five : Trace ctxO .original (ex c2) := Trace.detach four (Trace.pm91 h10 b2')
  have occ11 : Occurs 11 (ex c2) := .inl (.inl (.inr rfl))
  have six : Trace ctxO .original (generalizeF 11 .ind (ex c2)) := Trace.generalize h11 occ11 five
  have seven : Trace ctxO .original (ex c3) := Trace.detach six (Trace.pm91 h10 b3')
  have occ10 : Occurs 10 (ex c3) := .inr (.inr (.inl (.inr rfl)))
  exact Trace.generalize h10 occ10 seven

/-- ∗9·21 at φx = (y).A(x,y), ψx = (∃y).B(x,y), in the unchanged calculus. -/
theorem pm921_univ_exist : Trace ctxO .original mono' := of_steps chainR PR_traced

/-! Both bodies universal: the forced order ∀x₂ ∃x ∃y′ ∀y ∃x₁ ∀y₂ ∃y₁ puts the
existential y′ outside the universal y₂ it would be matched with. -/

abbrev v' : F := every (B (bound 1) (bound 0))
abbrev monoUU : F := impliesF (every (impliesF u' v')) (impliesF (every u') (every v'))
abbrev MU : F := disj (.neg (disj (.neg (A (bound 5) (bound 3))) (B (bound 5) (bound 4))))
  (disj (.neg (A (bound 2) (bound 0))) (B (bound 6) (bound 1)))
abbrev PU : F := every (ex (ex (every (ex (every (ex MU))))))

theorem chainUU : Steps monoUU PU :=
  (Steps.step (.left (.negative (.binder (.left (.root .d01)))))
  (Steps.step (.left (.negative (.binder (.root .d08))))
  (Steps.step (.left (.root .d01))
  (Steps.step (.left (.binder (.root .d01)))
  (Steps.step (.left (.binder (.binder (.root .d02))))
  (Steps.step (.right (.left (.root .d01)))
  (Steps.step (.right (.left (.binder (.root .d01))))
  (Steps.step (.right (.root .d08))
  (Steps.step (.right (.binder (.binder (.root .d08))))
  (Steps.step (.root .d08)
  (Steps.step (.binder (.binder .bothExist))
  (Steps.step (.binder (.binder (.binder (.root .d07))))
  (Steps.step (.binder (.binder (.binder (.binder (.binder (.root (.d04 (by pl))))))))
  (Steps.step (.binder (.binder (.binder (.binder (.binder (.binder (.root (.d06 (by pl)))))))))
  (Steps.refl _)))))))))))))))

/-- Universals x₂ = 10, y = 11, y₂ = 12; existentials x, y′, x₁, y₁ get s₁ … s₄. -/
abbrev MUI (s₁ s₂ s₃ s₄ : Nat) : F :=
  disj (.neg (disj (.neg (Af s₁ 11)) (Bf s₁ s₂))) (disj (.neg (Af s₃ s₄)) (Bf 10 12))

theorem MUI_opens (s₁ s₂ s₃ s₄ : Nat) :
    instantiateF (free s₄) (bodyOf (instantiateF (free 12) (bodyOf (instantiateF (free s₃)
      (bodyOf (instantiateF (free 11) (bodyOf (instantiateF (free s₂) (bodyOf (instantiateF (free s₁)
        (bodyOf (instantiateF (free 10) (bodyOf PU))))))))))))) = MUI s₁ s₂ s₃ s₄ := rfl

section uu
open M2.TwoBinder M2.Soundness M2.TraceSoundness

theorem uu_instance_invalid {s₁ s₂ s₃ s₄ : Nat} (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (h₄ : 3 ≤ s₄)
    (hy : s₂ ≠ 12) :
    ¬ evalF (σO (fun a b => a = s₃ ∧ b = s₄) (fun a b => a = s₁ ∧ b = s₂)) (MUI s₁ s₂ s₃ s₄)
      (fun _ => .invalid) := by
  intro h
  rcases h with h | h
  · exact h (.inr ((evalB h₁ h₂ _).mpr ⟨rfl, rfl⟩))
  · rcases h with h | h
    · exact h ((evalA h₃ h₄ _).mpr ⟨rfl, rfl⟩)
    · exact hy ((evalB (by omega) (by omega) _).mp h).2.symm

/-- **Vacuous**: the provision `StepsHold ctxO Nat` is false. For the supported calculus see
    `Recover137.uu_instance_not_derivableS`. -/
theorem uu_instance_not_derivable {s₁ s₂ s₃ s₄ : Nat} {m : Method}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 12)
    (hs : StepsHold ctxO Nat) : ¬ Trace ctxO m (MUI s₁ s₂ s₃ s₄) := fun d =>
  uu_instance_invalid h₁ h₂ h₃ h₄ hy (sound_given_steps d hs _ (σO_models _ _) _)

end uu

/-! Existential antecedent body, universal consequent body: the forced order
∀x₂ ∃x ∃y ∃y′ ∃x₁ ∀y₁ ∀y₂ puts the existential y outside the universal y₁. -/

abbrev monoEU : F := impliesF (every (impliesF u v')) (impliesF (every u) (every v'))
abbrev ME : F := disj (.neg (disj (.neg (A (bound 5) (bound 4))) (B (bound 5) (bound 3))))
  (disj (.neg (A (bound 2) (bound 1))) (B (bound 6) (bound 0)))
abbrev PE : F := every (ex (ex (ex (ex (every (every ME))))))

theorem chainEU : Steps monoEU PE :=
  (Steps.step (.left (.negative (.binder (.left (.root .d02)))))
  (Steps.step (.left (.negative (.binder .bothUniv)))
  (Steps.step (.left (.negative (.binder (.binder (.root (.d04 (by pl)))))))
  (Steps.step (.left (.root .d01))
  (Steps.step (.left (.binder (.root .d01)))
  (Steps.step (.left (.binder (.binder (.root .d01))))
  (Steps.step (.right (.left (.root .d01)))
  (Steps.step (.right (.left (.binder (.root .d02))))
  (Steps.step (.right (.root .d08))
  (Steps.step (.right (.binder (.binder .bothUniv)))
  (Steps.step (.right (.binder (.binder (.binder (.root (.d04 (by pl)))))))
  (Steps.step (.root .d08)
  (Steps.step (.binder (.binder .bothExist))
  (Steps.step (.binder (.binder (.binder .bothExist)))
  (Steps.step (.binder (.binder (.binder (.binder (.root (.d06 (by pl)))))))
  (Steps.step (.binder (.binder (.binder (.binder (.binder (.root (.d04 (by pl))))))))
  (Steps.step (.binder (.binder (.binder (.binder (.binder (.binder (.root (.d04 (by pl)))))))))
  (Steps.refl _))))))))))))))))))

/-- Universals x₂ = 10, y₁ = 11, y₂ = 12; existentials x, y, y′, x₁ get s₁ … s₄. -/
abbrev MEI (s₁ s₂ s₃ s₄ : Nat) : F :=
  disj (.neg (disj (.neg (Af s₁ s₂)) (Bf s₁ s₃))) (disj (.neg (Af s₄ 11)) (Bf 10 12))

theorem MEI_opens (s₁ s₂ s₃ s₄ : Nat) :
    instantiateF (free 12) (bodyOf (instantiateF (free 11) (bodyOf (instantiateF (free s₄)
      (bodyOf (instantiateF (free s₃) (bodyOf (instantiateF (free s₂) (bodyOf (instantiateF (free s₁)
        (bodyOf (instantiateF (free 10) (bodyOf PE))))))))))))) = MEI s₁ s₂ s₃ s₄ := rfl

section eu
open M2.TwoBinder M2.Soundness M2.TraceSoundness

theorem eu_instance_invalid {s₁ s₂ s₃ s₄ : Nat} (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₄ : 3 ≤ s₄)
    (hy : s₂ ≠ 11) :
    ¬ evalF (σO (fun _ b => b = 11) (fun _ _ => False)) (MEI s₁ s₂ s₃ s₄) (fun _ => .invalid) := by
  intro h
  rcases h with h | h
  · exact h (.inl fun k => hy ((evalA h₁ h₂ _).mp k))
  · rcases h with h | h
    · exact h ((evalA h₄ (by omega) _).mpr rfl)
    · exact (evalB (by omega) (by omega) _).mp h

/-- **Vacuous**: the provision `StepsHold ctxO Nat` is false. For the supported calculus see
    `Recover137.eu_instance_not_derivableS`. -/
theorem eu_instance_not_derivable {s₁ s₂ s₃ s₄ : Nat} {m : Method}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 11)
    (hs : StepsHold ctxO Nat) : ¬ Trace ctxO m (MEI s₁ s₂ s₃ s₄) := fun d =>
  eu_instance_invalid h₁ h₂ h₄ hy (sound_given_steps d hs _ (σO_models _ _) _)

end eu

end M2.SectionB.Restricted

#print axioms M2.SectionB.Restricted.chainR
#print axioms M2.SectionB.Restricted.PR_traced
#print axioms M2.SectionB.Restricted.pm921_univ_exist
#print axioms M2.SectionB.Restricted.chainUU
#print axioms M2.SectionB.Restricted.MUI_opens
#print axioms M2.SectionB.Restricted.uu_instance_invalid
#print axioms M2.SectionB.Restricted.uu_instance_not_derivable
#print axioms M2.SectionB.Restricted.chainEU
#print axioms M2.SectionB.Restricted.MEI_opens
#print axioms M2.SectionB.Restricted.eu_instance_invalid
#print axioms M2.SectionB.Restricted.eu_instance_not_derivable
