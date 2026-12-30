import Research.M3.Star36
import Research.M3.Star35Premisses
/-
What ∗36 rests on. Experimental, AI-drafted, provisional, not independently verified. Codex's review: `handover/star36/ROUTES.md` §9. No earlier Lean file was changed for it.

  §1  the propositions with the premisses put in: all 23 from ∗12·1 and ∗12·11 (`RB`); and from comprehension by order without them (`OB`), on no condition on orders, since all terms are of one type
  §2  what cannot be spared: ∗12·11 at P for ·25, ·28 and ·33
  §3  the citations of ∗36 that are discharged by definition

Whether strict comprehension gives any of ∗36 is not settled.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a : RTy}
local notation "Pr" => QTrace Predicative

/-! ## 1. With the premisses put in -/

section In
variable [Prd a] {m : CompMode} {r : RedMode} {ks : List Nat}
/-- **From ∗12·1 and ∗12·11**, whatever the comprehension and the order: all 23. -/
theorem star36_red [RB G ks] (α β : Kls G (A1 a)) (P Q : Rl G a a) :
    type_of% (p36_11 (Ax := Hist G m .expressions ks) α P) ∧ (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p36_13 (Ax := Hist G m .expressions ks) α P hx hy)) ∧ type_of% (p36_2 (Ax := Hist G m .expressions ks) α β P Q) ∧ type_of% (p36_201 (Ax := Hist G m .expressions ks) α β P) ∧
    type_of% (p36_202 (Ax := Hist G m .expressions ks) α P Q) ∧ type_of% (p36_203 (Ax := Hist G m .expressions ks) α P Q) ∧ type_of% (p36_21 (Ax := Hist G m .expressions ks) α β P) ∧ type_of% (p36_22 (Ax := Hist G m .expressions ks) α P Q) ∧
    type_of% (p36_23 (Ax := Hist G m .expressions ks) α P Q) ∧ type_of% (p36_24 (Ax := Hist G m .expressions ks) α β P) ∧ type_of% (p36_241 (Ax := Hist G m .expressions ks) α P Q) ∧ type_of% (p36_25 (Ax := Hist G m .expressions ks) α P) ∧
    type_of% (p36_26 (Ax := Hist G m .expressions ks) α P Q) ∧ type_of% (p36_27 (Ax := Hist G m .expressions ks) P) ∧ type_of% (p36_28 (Ax := Hist G m .expressions ks) P) ∧ type_of% (p36_29 (Ax := Hist G m .expressions ks) α P) ∧
    type_of% (p36_3 (Ax := Hist G m .expressions ks) α P) ∧ type_of% (p36_31 (Ax := Hist G m .expressions ks) α P) ∧ type_of% (p36_32 (Ax := Hist G m .expressions ks) α β P) ∧ type_of% (p36_33 (Ax := Hist G m .expressions ks) P) ∧
    type_of% (p36_34 (Ax := Hist G m .expressions ks) α P) ∧ type_of% (p36_35 (Ax := Hist G m .expressions ks) α P) ∧ type_of% (p36_4 (Ax := Hist G m .expressions ks) α P Q) :=
  ⟨p36_11 (Ax := Hist G m .expressions ks) α P, fun _ _ hx hy => p36_13 (Ax := Hist G m .expressions ks) α P hx hy, p36_2 (Ax := Hist G m .expressions ks) α β P Q, p36_201 (Ax := Hist G m .expressions ks) α β P, p36_202 (Ax := Hist G m .expressions ks) α P Q, p36_203 (Ax := Hist G m .expressions ks) α P Q, p36_21 (Ax := Hist G m .expressions ks) α β P, p36_22 (Ax := Hist G m .expressions ks) α P Q, p36_23 (Ax := Hist G m .expressions ks) α P Q, p36_24 (Ax := Hist G m .expressions ks) α β P, p36_241 (Ax := Hist G m .expressions ks) α P Q, p36_25 (Ax := Hist G m .expressions ks) α P, p36_26 (Ax := Hist G m .expressions ks) α P Q, p36_27 (Ax := Hist G m .expressions ks) P, p36_28 (Ax := Hist G m .expressions ks) P, p36_29 (Ax := Hist G m .expressions ks) α P, p36_3 (Ax := Hist G m .expressions ks) α P, p36_31 (Ax := Hist G m .expressions ks) α P, p36_32 (Ax := Hist G m .expressions ks) α β P, p36_33 (Ax := Hist G m .expressions ks) P, p36_34 (Ax := Hist G m .expressions ks) α P, p36_35 (Ax := Hist G m .expressions ks) α P, p36_4 (Ax := Hist G m .expressions ks) α P Q⟩
/-- **From comprehension by order, with no reducibility and no condition on orders**: all 23. P and Q need have predicative functions where `DERIVABILITY.csv` says so, and α only at ·202. -/
theorem star36_order [OB G] (α β : Kls G (A1 a)) (P Q : Rl G a a) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q] [RdC (Hist G .order r ks) α] :
    type_of% (p36_11 (Ax := Hist G .order r ks) α P) ∧ (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p36_13 (Ax := Hist G .order r ks) α P hx hy)) ∧ type_of% (p36_2 (Ax := Hist G .order r ks) α β P Q) ∧ type_of% (p36_201 (Ax := Hist G .order r ks) α β P) ∧
    type_of% (p36_202 (Ax := Hist G .order r ks) α P Q) ∧ type_of% (p36_203 (Ax := Hist G .order r ks) α P Q) ∧ type_of% (p36_21 (Ax := Hist G .order r ks) α β P) ∧ type_of% (p36_22 (Ax := Hist G .order r ks) α P Q) ∧
    type_of% (p36_23 (Ax := Hist G .order r ks) α P Q) ∧ type_of% (p36_24 (Ax := Hist G .order r ks) α β P) ∧ type_of% (p36_241 (Ax := Hist G .order r ks) α P Q) ∧ type_of% (p36_25 (Ax := Hist G .order r ks) α P) ∧
    type_of% (p36_26 (Ax := Hist G .order r ks) α P Q) ∧ type_of% (p36_27 (Ax := Hist G .order r ks) P) ∧ type_of% (p36_28 (Ax := Hist G .order r ks) P) ∧ type_of% (p36_29 (Ax := Hist G .order r ks) α P) ∧
    type_of% (p36_3 (Ax := Hist G .order r ks) α P) ∧ type_of% (p36_31 (Ax := Hist G .order r ks) α P) ∧ type_of% (p36_32 (Ax := Hist G .order r ks) α β P) ∧ type_of% (p36_33 (Ax := Hist G .order r ks) P) ∧
    type_of% (p36_34 (Ax := Hist G .order r ks) α P) ∧ type_of% (p36_35 (Ax := Hist G .order r ks) α P) ∧ type_of% (p36_4 (Ax := Hist G .order r ks) α P Q) :=
  ⟨p36_11 (Ax := Hist G .order r ks) α P, fun _ _ hx hy => p36_13 (Ax := Hist G .order r ks) α P hx hy, p36_2 (Ax := Hist G .order r ks) α β P Q, p36_201 (Ax := Hist G .order r ks) α β P, p36_202 (Ax := Hist G .order r ks) α P Q, p36_203 (Ax := Hist G .order r ks) α P Q, p36_21 (Ax := Hist G .order r ks) α β P, p36_22 (Ax := Hist G .order r ks) α P Q, p36_23 (Ax := Hist G .order r ks) α P Q, p36_24 (Ax := Hist G .order r ks) α β P, p36_241 (Ax := Hist G .order r ks) α P Q, p36_25 (Ax := Hist G .order r ks) α P, p36_26 (Ax := Hist G .order r ks) α P Q, p36_27 (Ax := Hist G .order r ks) P, p36_28 (Ax := Hist G .order r ks) P, p36_29 (Ax := Hist G .order r ks) α P, p36_3 (Ax := Hist G .order r ks) α P, p36_31 (Ax := Hist G .order r ks) α P, p36_32 (Ax := Hist G .order r ks) α β P, p36_33 (Ax := Hist G .order r ks) P, p36_34 (Ax := Hist G .order r ks) α P, p36_35 (Ax := Hist G .order r ks) α P, p36_4 (Ax := Hist G .order r ks) α P Q⟩
end In

/-! ## 2. Where ∗12·11 cannot be spared -/

/-- **∗36·28 has instances that need ∗12·11**: it is the last equation of ∗35·76, and the instance is that of `star35_not_free`. -/
theorem star36_28_not_free (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} (l : ∀ i ∈ ks, i ≤ 1) {y n : Nat} (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) :
    let w : Rl G .ind .ind := rlAt G hy
    ¬ HTrace G (Hist G c r ks) (w ⪽ 𝐕 ≐ w) := star35_not_free hG rich l hy hn

/-- **And so have ∗36·25, at α = V, and ∗36·33**, in comprehension by order, with ∗12·1 if it is wanted: C‘w ⊂ V is derivable, and P⥏V = w and P⥏C‘w = w each say that w has a predicative function. -/
theorem star36_not_free (hG : WFC G) (rich : Rich G) {r : RedMode} {ks : List Nat} (l : ∀ i ∈ ks, i ≤ 1) {y n : Nat} (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) :
    haveI : OB G := ⟨hG, rich⟩
    let w : Rl G .ind .ind := rlAt G hy
    ¬ HTrace G (Hist G .order r ks) (allN (A1 .ind) (xIn .ind (uC (Hist G .order r ks) w) ⊃ᶠ ∊(𝐕 : Kls G (A1 .ind))) ≡ᶠ w ⪽ 𝐕 ≐ w) ∧ ¬ HTrace G (Hist G .order r ks) (fldC (Hist G .order r ks) w ≐ w) := by
  haveI : OB G := ⟨hG, rich⟩
  intro w
  let H := Hist G .order r ks
  have cc := hist_closed (G := G) hG .order r ks
  have no : ¬ RedAt G H (A2 .ind .ind) w.f := fun d => arity_survives (k := 1) hG rich l hy hn ((red_lett (A2 .ind .ind) y).mp d)
  have key : ∀ V : Rl G .ind .ind, Pr G H (V ≐ w) → False := fun V d => no (red_of_phi w (.mp d (phi_right rich cc (pa2 (a := .ind) (b := .ind) trivial trivial) V w)))
  have s : Pr G H (allN (A1 .ind) (xIn .ind (uC H w) ⊃ᶠ ∊(𝐕 : Kls G (A1 .ind)))) :=
    (mkF (G := G) (Ax := H) (as := A1 .ind) (ps := [∊(𝐕 : Kls G (A1 .ind))]) (q := xIn .ind (uC H w) ⊃ᶠ ∊(𝐕 : Kls G (A1 .ind))) (fc ⟨tyM _, p24_104⟩ f0) ⟨ty_xIn (ty_dV (mC (Ax := H)) w), tyM _⟩ (by tauto5)).2
  exact ⟨fun d => key (w ⪽ 𝐕) (by5 cc [qtrace_predicative.mpr d, s]), fun d => key _ (qtrace_predicative.mpr d)⟩

/-! ## 3. Discharged by definition -/

section Discharged
variable [PrA (A2 a a)] [PrA (A1 a)] (α : Kls G (A1 a)) (P : Rl G a a)
/-- ∗36·01 with ∗35·03: "x(P⥏α)y" is x[x̂ŷ(x ∈ α . xPy . y ∈ α)]y. So ∗36·11 at ·13, and wherever p. 291 leaves it out, is about one formula; -/
theorem dis36_01 : (P ⪽ α).f = (bim α P α).f ∧ (P ⪽ α).f = ((rshift ∊α ⋏ ∊P) ⋏ ∊α) := ⟨rfl, rfl⟩
/-- ∗34·02 at ·35: (P⥏α)² is (P⥏α) | (P⥏α), and P² is P | P. -/
theorem dis36_sq : (P ⪽ α).sq = (P ⪽ α).prod (P ⪽ α) ∧ P.sq = P.prod P := ⟨rfl, rfl⟩
end Discharged
end M3

#print axioms M3.star36_red
#print axioms M3.star36_order
#print axioms M3.star36_28_not_free
#print axioms M3.star36_not_free
#print axioms M3.dis36_01
#print axioms M3.dis36_sq
