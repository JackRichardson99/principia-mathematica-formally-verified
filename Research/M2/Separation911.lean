import Research.M2.TypedModels

/-
CL-103 · Is `GTrace` strictly stronger than `XTrace`? A candidate proposition.
Experimental, AI-drafted, pending review by Codex.

The candidate is the "drinker" proposition (∃x)(y).∼φx ∨ φy, with
φx = A(x,x). It needs contraction at an existential whose body is not
elementary. Proved here:
* the doubled form (∃x)(y)(…) ∨ (∃x)(y)(…) is derivable in `XTrace`
  (its prenex form is derivable in the original `Trace`);
* the candidate itself is derivable in `GTrace`;
* the typed interpretation cannot separate the two calculi, because the
  candidate holds in every typed model.

CORRECTED 30 December 2026. This header used to call it open whether `XTrace` derives the
candidate. It does: `DR_extended`, further down in this file. So the drinker proposition
does not separate the calculi. Whether another proposition does is open.
-/
namespace M2.SectionB.Sep
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs
open M2.TwoBinder

/-- φx ⊃ (y).φy with φx = A(x,x); the body of the candidate's existential. -/
abbrev Mx : F := disj (.neg (A (bound 1) (bound 1))) (A (bound 0) (bound 0))
abbrev Wd : F := every Mx
/-- The candidate: (∃x)(y).∼A(x,x) ∨ A(y,y). -/
abbrev DR : F := ex Wd
/-- Its doubled form. -/
abbrev DD : F := disj DR DR

/-- Prenex form of `DD`: ∃x ∀y ∃x′ ∀y′. -/
abbrev MD : F := disj (disj (.neg (A (bound 3) (bound 3))) (A (bound 2) (bound 2)))
  (disj (.neg (A (bound 1) (bound 1))) (A (bound 0) (bound 0)))
abbrev PD : F := ex (every (ex (every MD)))

theorem chainD : XSteps DD PD :=
  (XSteps.step (.base .bothExist)
  (XSteps.step (.binder .ext03)
  (XSteps.step (.binder (.binder .ext06))
  (XSteps.step (.binder (.binder (.binder .ext04)))
  (XSteps.refl _)))))

/-! ## The prenex form in the original calculus -/

abbrev P (n : Nat) : F := Af n n
abbrev X0 : F := disj (.neg (P 10)) (P 11)
abbrev Y0 : F := disj (.neg (P 11)) (P 12)
/-- The Herbrand disjunction: two instances, the second witness being the
    first one's counterexample. -/
abbrev T0 : F := disj X0 Y0

theorem T0_traced : Trace ctxO .original T0 := by
  have r10 : Ready ctxO (P 10) := by unfold Ready; rd
  have r11 : Ready ctxO (P 11) := by unfold Ready; rd
  have r12 : Ready ctxO (P 12) := by unfold Ready; rd
  have n10 : Ready ctxO (.neg (P 10)) := r10
  have n11 : Ready ctxO (.neg (P 11)) := r11
  have rX : Ready ctxO X0 := by unfold Ready; rd
  have rA : Ready ctxO (disj (P 12) (.neg (P 11))) := by unfold Ready; rd
  have rY : Ready ctxO Y0 := by unfold Ready; rd
  have s1 : Trace ctxO .original (disj (.neg (P 11)) (P 11)) := .pm21 (by pl) r11
  have s2 := Trace.pm13 (G := ctxO) (u := .neg (P 10)) (v := P 11) (by pl) (by pl) n10 r11
  have s3 := Trace.pm16 (G := ctxO) (u := .neg (P 11)) (v := P 11) (w := X0)
    (by pl) (by pl) (by pl) n11 r11 rX
  have s5 := Trace.detach s1 (Trace.detach s2 s3)
  have s6 := Trace.pm14 (G := ctxO) (u := .neg (P 11)) (v := X0) (by pl) (by pl) n11 rX
  have s7 := Trace.detach s5 s6
  have s8 := Trace.pm13 (G := ctxO) (u := P 12) (v := .neg (P 11)) (by pl) (by pl) r12 n11
  have s9 := Trace.pm16 (G := ctxO) (u := X0) (v := .neg (P 11)) (w := disj (P 12) (.neg (P 11)))
    (by pl) (by pl) (by pl) rX n11 rA
  have s10 := Trace.detach s7 (Trace.detach s8 s9)
  have s11 := Trace.pm14 (G := ctxO) (u := P 12) (v := .neg (P 11)) (by pl) (by pl) r12 n11
  have s12 := Trace.pm16 (G := ctxO) (u := X0) (v := disj (P 12) (.neg (P 11))) (w := Y0)
    (by pl) (by pl) (by pl) rX rA rY
  exact Trace.detach s10 (Trace.detach s11 s12)

abbrev c1 : F := every (disj X0 (disj (.neg (A (bound 1) (bound 1))) (A (bound 0) (bound 0))))
abbrev c2 : F := every (ex (every MD))

theorem PD_traced : Trace ctxO .original PD := by
  have h10 : ctxO 10 = some .ind := rfl
  have h11 : ctxO 11 = some .ind := rfl
  have h12 : ctxO 12 = some .ind := rfl
  have b1 : BodyAt ctxO .ind c1 := by unfold BodyAt; rd
  have b2 : BodyAt ctxO .ind c2 := by unfold BodyAt; rd
  have g1 : Trace ctxO .original (generalizeF 12 .ind T0) :=
    Trace.generalize h12 (.inr (.inr (.inr rfl))) T0_traced
  have g3 : Trace ctxO .original (ex c1) := Trace.detach g1 (Trace.pm91 h11 b1)
  have g4 : Trace ctxO .original (generalizeF 11 .ind (ex c1)) :=
    Trace.generalize h11 (.inl (.inr (.inr rfl))) g3
  exact Trace.detach g4 (Trace.pm91 h10 b2)

/-! ## The two calculi on the candidate -/

/-- The doubled form is derivable in `XTrace`. -/
theorem DD_extended : XTrace ctxO DD := of_steps chainD (.base PD_traced)

/-- The candidate is derivable in `GTrace`, by contraction at its existential. -/
theorem DR_generalized : GTrace ctxO DR := by
  have hW : BodyAt ctxO .ind Wd := by unfold BodyAt; rd
  have con : ConG ctxO DR :=
    con_existG hW (goodB_ok rfl) (rfl : ctxO 20 = some .ind) (rfl : ctxO 21 = some .ind)
      (by decide) (fresh_of_bnd (by decide)) (fresh_of_bnd (by decide))
  exact .detach (.ofX DD_extended) con

/-- The candidate's existential body is not elementary, so neither the
    printed ∗9·11 nor `plain_conservative` applies to it. -/
theorem Wd_not_plain : ¬ Plain Wd := fun h => h

/-- The typed interpretation does not separate the calculi on the candidate:
    it holds in every typed model, as `tgsound` requires. -/
theorem DR_typed_valid {α : Type} (x : α) :
    ∀ σ : Nat → Typed.TV α, Typed.TModels ctxO σ → ∀ ρ, Typed.tF σ DR ρ :=
  Typed.tgsound x DR_generalized

/-! ## The candidate is already derivable in `XTrace`, by a cut

Read as a Herbrand disjunction, `DR` needs two instances of its existential.
`XTrace` derives it anyway: excluded middle for (y).φy has a one-instance
prenex form (∀ before ∃), the identity for `DR` has one too, and `DR` is
the other prenex form of that excluded middle. Detachment does the rest.
So counting Herbrand instances is not an invariant of `XTrace`, and the
drinker proposition does not separate the calculi. -/

abbrev Py : F := A (bound 0) (bound 0)
/-- Excluded middle for (y).φy. -/
abbrev EM : F := disj (.neg (every Py)) (every Py)
abbrev PEM : F := every (ex (disj (.neg (A (bound 0) (bound 0))) (A (bound 1) (bound 1))))

theorem chainEM : XSteps EM PEM :=
  (XSteps.step .ext04
  (XSteps.step (.binder (.left (.base (.root .d01))))
  (XSteps.step (.binder (.base (.root (.d05 (by pl)))))
  (XSteps.refl _))))

theorem PEM_traced : Trace ctxO .original PEM := by
  have h10 : ctxO 10 = some .ind := rfl
  have r : Ready ctxO (P 10) := by unfold Ready; rd
  have b : BodyAt ctxO .ind (disj (.neg (A (bound 0) (bound 0))) (P 10)) := by unfold BodyAt; rd
  have one : Trace ctxO .original (disj (.neg (P 10)) (P 10)) := .pm21 (by pl) r
  have two := Trace.detach one (Trace.pm91 h10 b)
  exact Trace.generalize h10 (by simp [Occurs, FV]) two

theorem EM_extended : XTrace ctxO EM := of_steps chainEM (.base PEM_traced)

/-- `EM` unfolds to `DR`. -/
theorem EM_to_DR : XSteps EM DR :=
  (XSteps.step (.left (.base (.root .d01)))
  (XSteps.step .ext05
  (XSteps.step (.binder (.base (.root (.d04 (by pl)))))
  (XSteps.refl _))))

abbrev Mf (a b : Nat) : F := disj (.neg (P a)) (P b)
abbrev idDR : F := disj (.neg DR) DR
abbrev PI : F := every (ex (every (ex (disj (.neg (disj (.neg (A (bound 3) (bound 3))) (A (bound 0) (bound 0))))
  (disj (.neg (A (bound 2) (bound 2))) (A (bound 1) (bound 1)))))))

theorem chainI : XSteps idDR PI :=
  (XSteps.step (.left (.base (.root .d02)))
  (XSteps.step .ext03
  (XSteps.step (.binder .ext06)
  (XSteps.step (.binder (.binder .ext04))
  (XSteps.step (.binder (.binder (.binder (.left (.base (.root .d01))))))
  (XSteps.step (.binder (.binder (.binder (.base (.root (.d05 (by pl)))))))
  (XSteps.refl _)))))))

abbrev e1 : F := disj (.neg (disj (.neg (P 10)) (A (bound 0) (bound 0)))) (Mf 10 11)
abbrev e2 : F := every (ex (disj (.neg (disj (.neg (P 10)) (A (bound 0) (bound 0))))
  (disj (.neg (A (bound 2) (bound 2))) (A (bound 1) (bound 1)))))

theorem PI_traced : Trace ctxO .original PI := by
  have h10 : ctxO 10 = some .ind := rfl
  have h11 : ctxO 11 = some .ind := rfl
  have r : Ready ctxO (Mf 10 11) := by unfold Ready; rd
  have b1 : BodyAt ctxO .ind e1 := by unfold BodyAt; rd
  have b2 : BodyAt ctxO .ind e2 := by unfold BodyAt; rd
  have one : Trace ctxO .original (disj (.neg (Mf 10 11)) (Mf 10 11)) := .pm21 (by pl) r
  have two := Trace.detach one (Trace.pm91 h11 b1)
  have three : Trace ctxO .original (generalizeF 11 .ind (ex e1)) :=
    Trace.generalize h11 (.inr (.inr (.inr rfl))) two
  have four := Trace.detach three (Trace.pm91 h10 b2)
  exact Trace.generalize h10 (by simp [Occurs, FV]) four

theorem idDR_extended : XTrace ctxO idDR := of_steps chainI (.base PI_traced)

/-- The implication from excluded middle to the candidate: unfold `EM`
    inside the negation, which turns it into the identity for `DR`. -/
theorem lift_neg {u w z : F} (s : XSteps u w) : XSteps (disj (.neg u) z) (disj (.neg w) z) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (.left (.negative e)) ih

theorem EM_implies_DR : XTrace ctxO (impliesF EM DR) := of_steps (lift_neg EM_to_DR) idDR_extended

/-- **The drinker proposition is derivable in `XTrace`.** It is not a
    separating candidate. -/
theorem DR_extended : XTrace ctxO DR := .detach EM_extended EM_implies_DR

/-! ## The next candidate: contraction at a two-quantifier existential -/

abbrev Wr : F := every (A (bound 1) (bound 0))
/-- (∃x)(y).A(x,y). Not a theorem of either calculus. -/
abbrev ER : F := ex Wr
/-- (∃x)(y)A(x,y) ∨ (∃x)(y)A(x,y) . ⊃ . (∃x)(y)A(x,y). -/
abbrev CR : F := impliesF (disj ER ER) ER

theorem CR_generalized : GTrace ctxO CR := by
  have hW : BodyAt ctxO .ind Wr := by unfold BodyAt; rd
  exact con_existG hW (goodB_ok rfl) (rfl : ctxO 20 = some .ind) (rfl : ctxO 21 = some .ind)
    (by decide) (fresh_of_bnd (by decide)) (fresh_of_bnd (by decide))

theorem Wr_not_plain : ¬ Plain Wr := fun h => h

/-- `ER` itself is not derivable in `GTrace`: so `CR` cannot be had by
    deriving its consequent and weakening. -/
theorem ER_not_generalized : ¬ GTrace ctxO ER := fun d => by
  have h := Typed.tgsound (0 : Nat) d _ (Typed.σN_models (fun _ _ => False) (fun _ _ => False)) (fun _ => none)
  obtain ⟨v, w⟩ := h
  exact (w (0 : Nat) : False)

end M2.SectionB.Sep

#print axioms M2.SectionB.Sep.chainD
#print axioms M2.SectionB.Sep.T0_traced
#print axioms M2.SectionB.Sep.PD_traced
#print axioms M2.SectionB.Sep.DD_extended
#print axioms M2.SectionB.Sep.DR_generalized
#print axioms M2.SectionB.Sep.Wd_not_plain
#print axioms M2.SectionB.Sep.DR_typed_valid
#print axioms M2.SectionB.Sep.chainEM
#print axioms M2.SectionB.Sep.PEM_traced
#print axioms M2.SectionB.Sep.EM_extended
#print axioms M2.SectionB.Sep.EM_to_DR
#print axioms M2.SectionB.Sep.chainI
#print axioms M2.SectionB.Sep.PI_traced
#print axioms M2.SectionB.Sep.idDR_extended
#print axioms M2.SectionB.Sep.EM_implies_DR
#print axioms M2.SectionB.Sep.DR_extended
#print axioms M2.SectionB.Sep.CR_generalized
#print axioms M2.SectionB.Sep.Wr_not_plain
#print axioms M2.SectionB.Sep.ER_not_generalized
