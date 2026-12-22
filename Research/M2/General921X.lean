import Research.M2.ExtendedScope

/-
CL-064 · ∗9·21 at the #135 bodies, on the extended branch.

Bodies φx = (∃y).A(x,y), ψx = (∃y).B(x,y), the pair that defeats #129's method
in the unchanged calculus (#135). With the experimental cases of
`ExtendedScope.lean`, the quantifiers can be extracted in the order
∀x₂ ∃x₁ ∀y₁ ∃x ∀y′ ∃y ∃y₂, so each existential lies inside the universal it
is matched with. One instantiation (x₁ = x = x₂, y = y₁, y₂ = y′) turns the
matrix into ∼Z ∨ Z, and the printed ∗9·21 pattern (∗2·1, ∗9·1, ∗9·13) finishes.

Uses the experimental `XAtStep.ext03`–`ext06`: this is NOT a derivation in the
unchanged calculus. AI-drafted, pending review.
-/
namespace M2.SectionB.XScope
open T F Q Scope921 Obs

inductive XSteps : F → F → Prop
  | refl (u : F) : XSteps u u
  | step {u w z : F} : XAtStep u w → XSteps w z → XSteps u z

theorem of_steps {G : Ctx} {u w : F} (s : XSteps u w) (d : XTrace G w) : XTrace G u := by
  induction s with
  | refl => exact d
  | step e _ ih => exact .context e (ih d)

/-- The matrix and the extracted form. Indices: y₂ 0, y 1, y′ 2, x 3, y₁ 4, x₁ 5, x₂ 6. -/
abbrev MX : F := disj (.neg (disj (.neg (A (bound 3) (bound 1))) (B (bound 3) (bound 2))))
  (disj (.neg (A (bound 5) (bound 4))) (B (bound 6) (bound 0)))
abbrev PX : F := every (ex (every (ex (every (ex (ex MX))))))

/-- 18 steps from the ∗9·21 instance to `PX`; 7 of them use the extended cases. -/
theorem chainX : XSteps mono PX :=
  (XSteps.step (.left (.negative (.binder (.left (.base (.root .d02))))))
  (XSteps.step (.left (.negative (.binder .ext06)))
  (XSteps.step (.left (.negative (.binder (.binder (.base (.root (.d03 (by pl))))))))
  (XSteps.step (.left (.base (.root .d01)))
  (XSteps.step (.left (.binder (.base (.root .d02))))
  (XSteps.step (.left (.binder (.binder (.base (.root .d01)))))
  (XSteps.step (.right (.left (.base (.root .d01))))
  (XSteps.step (.right (.left (.binder (.base (.root .d02)))))
  (XSteps.step (.right (.base (.root .d08)))
  (XSteps.step (.right (.binder (.binder .ext03)))
  (XSteps.step .ext04
  (XSteps.step (.binder .ext06)
  (XSteps.step (.binder (.binder .ext04))
  (XSteps.step (.binder (.binder (.binder .ext05)))
  (XSteps.step (.binder (.binder (.binder (.binder .ext03))))
  (XSteps.step (.binder (.binder (.binder (.binder (.binder .ext05)))))
  (XSteps.step (.binder (.binder (.binder (.binder (.binder (.binder (.right (.base (.root (.d06 (by pl)))))))))))
  (XSteps.step (.binder (.binder (.binder (.binder (.binder (.binder (.base (.root (.d06 (by pl))))))))))
  (XSteps.refl _)))))))))))))))))))

macro "rd" : tactic =>
  `(tactic| repeat (first
    | exact Has.ap (Has.ap (Has.var rfl) (Has.idx rfl)) (Has.idx rfl)
    | exact Has.ap (Has.ap (Has.var rfl) (Has.var rfl)) (Has.idx rfl)
    | exact Has.ap (Has.ap (Has.var rfl) (Has.idx rfl)) (Has.var rfl)
    | exact Has.ap (Has.ap (Has.var rfl) (Has.var rfl)) (Has.var rfl)
    | (show _ < _; decide) | exact True.intro | constructor))

/-- Names: x₂ = 10, y₁ = 11, y′ = 12. Z is the instance of the antecedent body. -/
abbrev Z : F := disj (.neg (Af 10 11)) (Bf 10 12)
abbrev b0 : F := disj (.neg Z) (disj (.neg (Af 10 11)) (B (free 10) (bound 0)))
abbrev b1 : F := ex (disj (.neg (disj (.neg (A (free 10) (bound 1))) (Bf 10 12)))
  (disj (.neg (Af 10 11)) (B (free 10) (bound 0))))
abbrev b2 : F := every (ex (ex (disj (.neg (disj (.neg (A (bound 3) (bound 1))) (B (bound 3) (bound 2))))
  (disj (.neg (Af 10 11)) (B (free 10) (bound 0))))))
abbrev b3 : F := every (ex (every (ex (ex (disj (.neg (disj (.neg (A (bound 3) (bound 1))) (B (bound 3) (bound 2))))
  (disj (.neg (A (bound 5) (bound 4))) (B (free 10) (bound 0))))))))

/-- The extracted form, derived in the original `Trace` by the ∗9·21 pattern. -/
theorem PX_traced : Trace ctxO .original PX := by
  have h10 : ctxO 10 = some .ind := rfl
  have h11 : ctxO 11 = some .ind := rfl
  have h12 : ctxO 12 = some .ind := rfl
  have bY2 : BodyAt ctxO .ind b0 := by unfold BodyAt; rd
  have bY : BodyAt ctxO .ind b1 := by unfold BodyAt; rd
  have bX : BodyAt ctxO .ind b2 := by unfold BodyAt; rd
  have bX1 : BodyAt ctxO .ind b3 := by unfold BodyAt; rd
  have rZ : Ready ctxO Z := by unfold Ready; rd
  have one : Trace ctxO .original (disj (.neg Z) Z) := Trace.pm21 (by pl) rZ
  have two : Trace ctxO .original (ex b0) := Trace.detach one (Trace.pm91 h12 bY2)
  have three : Trace ctxO .original (ex b1) := Trace.detach two (Trace.pm91 h11 bY)
  have four : Trace ctxO .original (generalizeF 12 .ind (ex b1)) :=
    Trace.generalize h12 (.inl (.inr (.inr rfl))) three
  have five : Trace ctxO .original (ex b2) := Trace.detach four (Trace.pm91 h10 bX)
  have six : Trace ctxO .original (generalizeF 11 .ind (ex b2)) :=
    Trace.generalize h11 (.inr (.inl (.inr rfl))) five
  have seven : Trace ctxO .original (ex b3) := Trace.detach six (Trace.pm91 h10 bX1)
  have occ : Occurs 10 (ex b3) := .inr (.inr (.inl (.inr rfl)))
  exact Trace.generalize h10 occ seven

/-- ∗9·21 at the #135 bodies, relative to the experimental extended cases. -/
theorem pm921_example : XTrace ctxO mono := of_steps chainX (.base PX_traced)

/-- ∗9·07 is two extended steps, for any operands. -/
theorem d07_via {a b : Ty} {p r : F} :
    XSteps (disj (.bind univ a p) (.bind exist b r)) (.bind univ a (.bind exist b (disj (shift p) (insertOuter r)))) :=
  .step .ext03 (.step (.binder .ext06) (.refl _))

/-- ∗9·08 likewise. -/
theorem d08_via {a b : Ty} {p r : F} :
    XSteps (disj (.bind exist b r) (.bind univ a p)) (.bind univ a (.bind exist b (disj (insertOuter r) (shift p)))) :=
  .step .ext04 (.step (.binder .ext05) (.refl _))

end M2.SectionB.XScope

#print axioms M2.SectionB.XScope.chainX
#print axioms M2.SectionB.XScope.PX_traced
#print axioms M2.SectionB.XScope.pm921_example
#print axioms M2.SectionB.XScope.d07_via
#print axioms M2.SectionB.XScope.d08_via
