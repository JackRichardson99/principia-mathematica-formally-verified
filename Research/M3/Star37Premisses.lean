import Research.M3.Star37K
import Research.M3.Star36Premisses
/-
What ∗37 rests on. Experimental, AI-drafted, provisional, not independently verified. What Codex reviewed, and what it did not: `handover/star37/ROUTES.md` §9. No existing file is changed.

  §1  ∗12·1 at "(∃y) . y ∈ β . xRy": given by ∗12·1, and by comprehension by order if y is of no higher order than x and R has a predicative function
  §2  `RB`, that is ∗12·1 and ∗12·11 for expressions, gives all that the part about classes asks (`Red12`)
  §3  the 132 propositions with the premisses put in: all of them from ∗12·1 and ∗12·11; and 66 of them, those of `star37_order1` to `star37_order4` and `star37_order106`, from comprehension by order without them, the terms being of one type and the letters named there having predicative functions
  §4  the citations of ∗37 that are discharged by definition

Not examined: whether comprehension by order gives any of the other 66, those of `star37_redK1` to `star37_redK4`, many of which hold of terms as well as of classes and were proved for both at once; what ∗37 needs where the types are of different orders; where ∗12·11 cannot be spared.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. ∗12·1 at the class R‘‘β -/

theorem img11_red (pa : Predicative a) {m : CompMode} {ks : List Nat} (k1 : 1 ∈ ks) [PrA (A2 a b)] [PrA (A1 b)] : Img11 G (Hist G m .expressions ks) a b := ⟨fun R β _ => red_expressions (as := A1 a) (pa1 pa) (R “ β).ty k1⟩
section Carry
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)]
omit Pa in
omit Pb Ea Eb in
/-- R‘‘β for a function g!(x̂,ŷ) that is R, -/
theorem img_carryR {g : Nat} (hg : G g = some (cl (A2 a b))) (R : Rl G a b) [RdC Ax R] {q : RF} (hq : TY G (rpush b rnil) q) :
    Pr G Ax (Coex (A2 a b) (lett (A2 a b) g) R.f ⊃ᶠ allN (A1 a) (.ex b (q ⋏ lett (A2 a b) g) ≡ᶠ .ex b (q ⋏ ∊R))) := by
  have tl := q_lett (G := G) (as := A2 a b) hg
  have t := tyI (as := A2 a b) tl (tyM R)
  have oC : OK G (allN (A2 a b) (lett (A2 a b) g ≡ᶠ ∊R)) := allN_q P0.pa t
  have t1 : TY G (rpush a rnil) (.ex b (q ⋏ lett (A2 a b) g)) := ⟨P0.pa.2.1, q_more hq _, tl⟩
  have t2 : TY G (rpush a rnil) (.ex b (q ⋏ ∊R)) := ⟨P0.pa.2.1, q_more hq _, tyM R⟩
  refine s_impT E0.cc (lett_carry hg R) (genC E0.rich P0.pa.1 oC (u := .ex b (q ⋏ lett (A2 a b) g) ≡ᶠ .ex b (q ⋏ ∊R)) ⟨⟨t1, t2⟩, t2, t1⟩ fun x hx => ?_)
  show Pr G Ax (_ ⊃ᶠ (rat x (im b q _) ≡ᶠ rat x (im b q _)))
  rw [at_im hq, at_im hq]
  refine Im_iffC hx hq tl E0.rich E0.cc hq (tyM R) oC fun y hy => ?_
  have o := qrat_ok hy hq
  have i : Pr G Ax (_ ⊃ᶠ (rat2 x y (lett (A2 a b) g) ≡ᶠ rat2 x y ∊R)) := at_two (Ax := Ax) (a := a) (b := b) E0.cc P0.pa.1 P0.pa.2.1 (u := lett (A2 a b) g ≡ᶠ ∊R) t hx hy
  exact s_facR E0.cc o i
omit P0 E0 Pa Ea in
/-- and for one that is β. -/
theorem img_carryB [P0 : PrA (A2 a b)] {h : Nat} (hh : G h = some (cl (A1 b))) (β : Kls G (A1 b)) {r : RF} (hr : TY G (pushN (A2 a b) rnil) r) :
    Pr G Ax (Coex (A1 b) (lett (A1 b) h) ∊β ⊃ᶠ allN (A1 a) (.ex b (lett (A1 b) h ⋏ r) ≡ᶠ .ex b (∊β ⋏ r))) := by
  have tl := q_lett (G := G) (as := A1 b) hh; have tb := tyM β
  have t := tyI (as := A1 b) tl tb
  have oC : OK G (Coex (A1 b) (lett (A1 b) h) ∊β) := ok_same Pb.pa tl tb
  have t1 : TY G (rpush a rnil) (.ex b (lett (A1 b) h ⋏ r)) := ⟨P0.pa.2.1, q_more tl _, hr⟩
  have t2 : TY G (rpush a rnil) (.ex b (∊β ⋏ r)) := ⟨P0.pa.2.1, q_more tb _, hr⟩
  refine genC Eb.rich P0.pa.1 oC (u := .ex b (lett (A1 b) h ⋏ r) ≡ᶠ .ex b (∊β ⋏ r)) ⟨⟨t1, t2⟩, t2, t1⟩ fun x hx => ?_
  show Pr G Ax (_ ⊃ᶠ (rat x (im b _ r) ≡ᶠ rat x (im b _ r)))
  rw [at_im tl, at_im tb]
  refine Im_iffC hx tl hr Eb.rich Eb.cc tb hr oC fun y hy => ?_
  have i : Pr G Ax (_ ⊃ᶠ (rat y (lett (A1 b) h) ≡ᶠ rat y ∊β)) := QTrace.inst (Ax := Ax) hy (u := lett (A1 b) h ≡ᶠ ∊β) t P0.pa.2.1
  exact s_facL Eb.cc (ok2 hr hx hy) i
end Carry
/-- **∗37·01**: comprehension by order gives x̂{(∃y) . y ∈ β . xRy}, if y is of no higher order than x and R has a predicative function; β has one by ∗20 (`Cal.hat`). -/
theorem img11_order (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) (e : order b ≤ order a) {r : RedMode} {ks : List Nat} :
    letI := prA2 pa pb; letI := prA1 pb; Img11 G (Hist G .order r ks) a b := by
  letI P0 := prA2 pa pb; letI Pa := prA1 pa; letI Pb := prA1 pb
  haveI := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI := cal_1_order hG rich pa (r := r) (ks := ks); haveI Eb := cal_1_order hG rich pb (r := r) (ks := ks)
  refine ⟨fun R β i => red_from (as := A2 a b) (bs := A1 a) (fun g => .ex b (∊β ⋏ lett (A2 a b) g)) R.ty (R “ β).ty (fun g hg => ⟨pb, q_more (tyM β) _, q_lett hg⟩) i.red (fun g hg => ?_) fun g hg => img_carryR hg R (tyM β)⟩
  refine red_from (as := A1 b) (bs := A1 a) (fun h => .ex b (lett (A1 b) h ⋏ lett (A2 a b) g)) (tyM β) ⟨pb, q_more (tyM β) _, q_lett hg⟩ (fun h hh => ⟨pb, q_more (q_lett hh) _, q_lett hg⟩) (Eb.hat β) (fun h hh => ?_) fun h hh => img_carryB hh β (q_lett hg)
  have hh' : look G h = max (order b) 0 + 1 := by simp only [look, hh]; rfl
  exact red_exL (p := lett (A1 b) h ⋏ lett (A2 a b) g) ⟨q_more (q_lett (as := A1 b) hh) _, q_lett hg⟩ e
    (Nat.max_le.mpr ⟨by show max (look G h) (order b) ≤ _; omega, ord_lett2 hg (by omega) (by omega)⟩)

/-! ## 2. The premisses gathered -/

section Inst
variable {m : CompMode} {r : RedMode} {ks : List Nat}
/-- **∗12·1 and ∗12·11** give all that the part about classes asks: every function has a predicative one (`red`), and with it ∗20, ∗21 (`cal1`, `cal2`), ∗13·16 (`symm`) and ∗13·101 (`subs`). -/
instance red12 [B : RB G ks] : Red12 G (Hist G m .expressions ks) where
  rich := B.rich
  cc := hist_closed B.wf _ _ _
  red pa h k := red_expressions pa h (k.elim (fun e => e ▸ B.k1) fun e => e ▸ B.k2)
  cal1 p := cal_1 B.wf B.rich p B.k1
  cal2 p q := cal_2 B.wf B.rich p q B.k1 B.k2
  symm p := expressions_symm (c := m) B.wf B.rich p B.k1
  subs {a p} pa hp := fun hx hy => by
    have t := qtyped_predicative.mp hp
    exact subs_of_comp (Ax := Hist G m .expressions ks) B.wf B.rich pa (hist_closed B.wf _ _ _) t.1 t.2 (by rw [comp_one]; exact .ax (.inr ⟨1, B.k1, .mk (as := .cons a .nil) rfl (pa_one pa) t.1 t.2⟩)) hx hy
instance [B : OB G] [p : Prd a] [q : Prd b] [e : Low a b] : Img11 G (Hist G .order r ks) a b := img11_order B.wf B.rich p.pr q.pr e.le
instance [B : OB G] [p : Prd a] : Sg11 (wR (G := G) (Ax := Hist G .order r ks) (a := a) (b := a)) := (sg11_order B.wf B.rich p.pr p.pr).1
instance [B : OB G] [p : Prd a] : Sg11 (wL (G := G) (Ax := Hist G .order r ks) (a := a) (b := a)) := (sg11_order B.wf B.rich p.pr p.pr).2
end Inst

/-! ## 3. With these premisses put in -/

section In
variable {m : CompMode} {r : RedMode} {ks : List Nat}
/-- **From ∗12·1 and ∗12·11**: ·1 ·13 ·2 ·201 ·202 ·21 ·15 ·211 ·212 ·22 ·221 ·222 ·17 ·18 ·105 ·171 ·16 ·181 ·25 ·26, for terms of any types. -/
theorem star37_red1 {a b : RTy} [Prd a] [Prd b] [RB G ks] :
    (∀ (R : Rl G a b) (β : Kls G (A1 b)) (x : Nat) (hx : G x = some a), type_of% (p37_1 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β (x := x) hx)) ∧
    (∀ (P : Rl G a b) (Q : Rl G a b) (β : Kls G (A1 b)), type_of% (p37_13 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q β)) ∧
    (∀ (P : Rl G a b) (α : Kls G (A1 b)) (β : Kls G (A1 b)), type_of% (p37_2 (Ax := Hist G m .expressions ks) (a := a) (b := b) P α β)) ∧
    (∀ (P : Rl G a b) (Q : Rl G a b) (α : Kls G (A1 b)), type_of% (p37_201 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q α)) ∧
    (∀ (P : Rl G a b) (Q : Rl G a b) (α : Kls G (A1 b)) (β : Kls G (A1 b)), type_of% (p37_202 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q α β)) ∧
    (∀ (P : Rl G a b) (α : Kls G (A1 b)) (β : Kls G (A1 b)), type_of% (p37_21 (Ax := Hist G m .expressions ks) (a := a) (b := b) P α β)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 b)), type_of% (p37_15 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α)) ∧
    (∀ (P : Rl G a b) (Q : Rl G a b) (α : Kls G (A1 b)), type_of% (p37_211 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q α)) ∧
    (∀ (P : Rl G a b) (Q : Rl G a b) (α : Kls G (A1 b)) (β : Kls G (A1 b)), type_of% (p37_212 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q α β)) ∧
    (∀ (P : Rl G a b) (α : Kls G (A1 b)) (β : Kls G (A1 b)), type_of% (p37_22 (Ax := Hist G m .expressions ks) (a := a) (b := b) P α β)) ∧
    (∀ (P : Rl G a b) (Q : Rl G a b) (α : Kls G (A1 b)), type_of% (p37_221 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q α)) ∧
    (∀ (P : Rl G a b) (Q : Rl G a b) (α : Kls G (A1 b)) (β : Kls G (A1 b)), type_of% (p37_222 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q α β)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)) (γ : Kls G (A1 a)), type_of% (p37_17 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β γ)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)) (y : Nat) (hy : G y = some b), type_of% (p37_18 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β (y := y) hy)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)) (y : Nat) (hy : G y = some b), type_of% (p37_105 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α (y := y) hy)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)) (β : Kls G (A1 b)), type_of% (p37_171 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α β)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)), type_of% (p37_16 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)) (x : Nat) (hx : G x = some a), type_of% (p37_181 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α (x := x) hx)) ∧
    (∀ (R : Rl G a b), type_of% (p37_25 (Ax := Hist G m .expressions ks) (a := a) (b := b) R)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)), type_of% (p37_26 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β)) :=
  ⟨fun R β x hx => p37_1 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β (x := x) hx,
   fun P Q β => p37_13 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q β,
   fun P α β => p37_2 (Ax := Hist G m .expressions ks) (a := a) (b := b) P α β,
   fun P Q α => p37_201 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q α,
   fun P Q α β => p37_202 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q α β,
   fun P α β => p37_21 (Ax := Hist G m .expressions ks) (a := a) (b := b) P α β,
   fun R α => p37_15 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α,
   fun P Q α => p37_211 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q α,
   fun P Q α β => p37_212 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q α β,
   fun P α β => p37_22 (Ax := Hist G m .expressions ks) (a := a) (b := b) P α β,
   fun P Q α => p37_221 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q α,
   fun P Q α β => p37_222 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q α β,
   fun R β γ => p37_17 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β γ,
   fun R β y hy => p37_18 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β (y := y) hy,
   fun R α y hy => p37_105 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α (y := y) hy,
   fun R α β => p37_171 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α β,
   fun R α => p37_16 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α,
   fun R α x hx => p37_181 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α (x := x) hx,
   fun R => p37_25 (Ax := Hist G m .expressions ks) (a := a) (b := b) R,
   fun R β => p37_26 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β⟩

/-- **From ∗12·1 and ∗12·11**: ·262 ·27 ·264 ·29 ·261 ·263 ·271 ·28 ·265 ·33 ·3 ·301 ·302 ·32 ·321 ·322 ·323 ·8 ·81 ·82, for terms of any types. -/
theorem star37_red2 {a b c d : RTy} [Prd a] [Prd b] [Prd c] [Prd d] [RB G ks] :
    (∀ (R : Rl G a b) (β : Kls G (A1 b)) (δ : Kls G (A1 b)), type_of% (p37_262 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β δ)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)), type_of% (p37_27 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)) (β : Kls G (A1 b)), type_of% (p37_264 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α β)) ∧
    (∀ (R : Rl G a b), type_of% (p37_29 (Ax := Hist G m .expressions ks) (a := a) (b := b) R)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)), type_of% (p37_261 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)) (γ : Kls G (A1 a)), type_of% (p37_263 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α γ)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)), type_of% (p37_271 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α)) ∧
    (∀ (R : Rl G a b), type_of% (p37_28 (Ax := Hist G m .expressions ks) (a := a) (b := b) R)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)), type_of% (p37_265 (Ax := Hist G m .expressions ks) (a := a) R α)) ∧
    (∀ (P : Rl G a b) (Q : Rl G b c) (γ : Kls G (A1 c)), type_of% (p37_33 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q γ)) ∧
    (∀ (P : Rl G a b) (Q : Rl G b c) (z : Nat) (hz : G z = some c), type_of% (p37_3 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q (z := z) hz)) ∧
    (∀ (P : Rl G a b) (Q : Rl G b c) (x : Nat) (hx : G x = some a), type_of% (p37_301 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q (x := x) hx)) ∧
    (∀ (P : Rl G a b) (Q : Rl G b c) (R : Rl G a c) (x : Nat) (z : Nat) (hx : G x = some a) (hz : G z = some c), type_of% (p37_302 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q R (x := x) (z := z) hx hz)) ∧
    (∀ (P : Rl G a b) (Q : Rl G b c), type_of% (p37_32 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q)) ∧
    (∀ (P : Rl G a b) (Q : Rl G b c), type_of% (p37_321 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q)) ∧
    (∀ (P : Rl G a b) (Q : Rl G b c), type_of% (p37_322 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q)) ∧
    (∀ (P : Rl G a b) (Q : Rl G b c), type_of% (p37_323 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q)) ∧
    (∀ (Q : Rl G b c) (α : Kls G (A1 a)) (β : Kls G (A1 b)), type_of% (p37_8 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) Q α β)) ∧
    (∀ (P : Rl G a b) (γ : Kls G (A1 c)) (δ : Kls G (A1 b)), type_of% (p37_81 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P γ δ)) ∧
    (∀ (R : Rl G a b) (S : Rl G c d) (α : Kls G (A1 b)) (β : Kls G (A1 c)), type_of% (p37_82 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) (d := d) R S α β)) :=
  ⟨fun R β δ => p37_262 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β δ,
   fun R β => p37_27 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β,
   fun R α β => p37_264 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α β,
   fun R => p37_29 (Ax := Hist G m .expressions ks) (a := a) (b := b) R,
   fun R α => p37_261 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α,
   fun R α γ => p37_263 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α γ,
   fun R α => p37_271 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α,
   fun R => p37_28 (Ax := Hist G m .expressions ks) (a := a) (b := b) R,
   fun R α => p37_265 (Ax := Hist G m .expressions ks) (a := a) R α,
   fun P Q γ => p37_33 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q γ,
   fun P Q z hz => p37_3 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q (z := z) hz,
   fun P Q x hx => p37_301 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q (x := x) hx,
   fun P Q R x z hx hz => p37_302 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q R (x := x) (z := z) hx hz,
   fun P Q => p37_32 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q,
   fun P Q => p37_321 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q,
   fun P Q => p37_322 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q,
   fun P Q => p37_323 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q,
   fun Q α β => p37_8 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) Q α β,
   fun P γ δ => p37_81 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P γ δ,
   fun R S α β => p37_82 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) (d := d) R S α β⟩

/-- **From ∗12·1 and ∗12·11**: ·39 ·36 ·38 ·4 ·401 ·402 ·411 ·412 ·42 ·421 ·43 ·431 ·44 ·441 ·45 ·451 ·46 ·461 ·462 ·41, for terms of any types. -/
theorem star37_red3 {a b : RTy} [Prd a] [Prd b] [RB G ks] :
    (∀ (R : Rl G a a) (α : Kls G (A1 a)), type_of% (p37_39 (Ax := Hist G m .expressions ks) (a := a) R α)) ∧
    (∀ (R : Rl G a a), type_of% (p37_36 (Ax := Hist G m .expressions ks) (a := a) R)) ∧
    (∀ (R : Rl G a a) (x : Nat) (hx : G x = some a), type_of% (p37_38 (Ax := Hist G m .expressions ks) (a := a) R (x := x) hx)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)), type_of% (p37_4 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)), type_of% (p37_401 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)) (β : Kls G (A1 b)), type_of% (p37_402 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α β)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)) (β : Kls G (A1 b)), type_of% (p37_411 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α β)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)) (δ : Kls G (A1 b)), type_of% (p37_412 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β δ)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)) (β : Kls G (A1 b)), type_of% (p37_42 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α β)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)) (δ : Kls G (A1 b)), type_of% (p37_421 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β δ)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)), type_of% (p37_43 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)), type_of% (p37_431 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)), type_of% (p37_44 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)), type_of% (p37_441 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)), type_of% (p37_45 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)), type_of% (p37_451 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)) (x : Nat) (hx : G x = some a), type_of% (p37_46 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β (x := x) hx)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)) (x : Nat) (hx : G x = some a), type_of% (p37_461 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β (x := x) hx)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)) (y : Nat) (hy : G y = some b), type_of% (p37_462 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α (y := y) hy)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)), type_of% (p37_41 (Ax := Hist G m .expressions ks) (a := a) R α)) :=
  ⟨fun R α => p37_39 (Ax := Hist G m .expressions ks) (a := a) R α,
   fun R => p37_36 (Ax := Hist G m .expressions ks) (a := a) R,
   fun R x hx => p37_38 (Ax := Hist G m .expressions ks) (a := a) R (x := x) hx,
   fun R α => p37_4 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α,
   fun R β => p37_401 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β,
   fun R α β => p37_402 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α β,
   fun R α β => p37_411 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α β,
   fun R β δ => p37_412 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β δ,
   fun R α β => p37_42 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α β,
   fun R β δ => p37_421 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β δ,
   fun R β => p37_43 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β,
   fun R α => p37_431 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α,
   fun R β => p37_44 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β,
   fun R α => p37_441 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α,
   fun R β => p37_45 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β,
   fun R α => p37_451 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α,
   fun R β x hx => p37_46 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β (x := x) hx,
   fun R β x hx => p37_461 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β (x := x) hx,
   fun R α y hy => p37_462 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α (y := y) hy,
   fun R α => p37_41 (Ax := Hist G m .expressions ks) (a := a) R α⟩

/-- **From ∗12·1 and ∗12·11**: ·413 ·501 ·502 ·51 ·52, for terms of any types. -/
theorem star37_red4 {a b : RTy} [Prd a] [Prd b] [RB G ks] :
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) (β : Kls G (A1 a)), type_of% (p37_413 (Ax := Hist G m .expressions ks) (a := a) R α β)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)), type_of% (p37_501 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)), type_of% (p37_502 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)), type_of% (p37_51 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)), type_of% (p37_52 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α)) :=
  ⟨fun R α β => p37_413 (Ax := Hist G m .expressions ks) (a := a) R α β,
   fun R β => p37_501 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β,
   fun R α => p37_502 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α,
   fun R β => p37_51 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β,
   fun R α => p37_52 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α⟩

/-- **From ∗12·1 and ∗12·11**, through `red12`: ·101 ·102 ·103 ·11 ·111 ·12 ·131 ·14 ·23 ·231 ·24 ·34 ·341 ·37 ·35 ·351 ·352 ·353. K, L, M, N say whether the arguments are terms or classes. -/
theorem star37_redK1 {a b c s t u v : RTy} [Prd a] [Prd b] [Prd c] [Prd s] [Prd t] [Prd u] [Prd v] [RB G ks] :
    (∀ (x : Nat) (y : Nat) (R : Rl G a b) (hx : G x = some (cl (A1 a))) (hy : G y = some (cl (A1 b))), type_of% (p37_101 (Ax := Hist G m .expressions ks) (a := a) (b := b) (x := x) (y := y) R hx hy)) ∧
    (∀ (x : Nat) (y : Nat) (R : Rl G a b) (hx : G x = some (cl (A1 b))) (hy : G y = some (cl (A1 a))), type_of% (p37_102 (Ax := Hist G m .expressions ks) (a := a) (b := b) (x := x) (y := y) R hx hy)) ∧
    (∀ (x : Nat) (R : Rl G a b) (κ : Kls G (A1 (cl (A1 b)))) (hx : G x = some (cl (A1 a))), type_of% (p37_103 (Ax := Hist G m .expressions ks) (a := a) (b := b) (x := x) R κ hx)) ∧
    (∀ (y : Nat) (R : Rl G a b) (hy : G y = some (cl (A1 b))), type_of% (p37_11 (Ax := Hist G m .expressions ks) (a := a) (b := b) (y := y) R hy)) ∧
    (∀ (y : Nat) (R : Rl G a b) (hy : G y = some (cl (A1 b))), type_of% (p37_111 (Ax := Hist G m .expressions ks) (a := a) (b := b) (y := y) R hy)) ∧
    (∀ (R : Rl G a b) (S : Rl G (cl (A1 a)) (cl (A1 b))), type_of% (p37_12 (Ax := Hist G m .expressions ks) (a := a) (b := b) R S)) ∧
    (∀ (P : Rl G a b) (R : Rl G a b), type_of% (p37_131 (Ax := Hist G m .expressions ks) (a := a) (b := b) P R)) ∧
    (∀ (P : Rl G a b) (R : Rl G a b), type_of% (p37_14 (Ax := Hist G m .expressions ks) (a := a) (b := b) P R)) ∧
    (∀ (R : Rl G a b), type_of% (p37_23 (Ax := Hist G m .expressions ks) (a := a) (b := b) R)) ∧
    (∀ (R : Rl G a b), type_of% (p37_231 (Ax := Hist G m .expressions ks) (a := a) (b := b) R)) ∧
    (∀ (x : Nat) (R : Rl G a b) (hx : G x = some (cl (A1 a))), type_of% (p37_24 (Ax := Hist G m .expressions ks) (a := a) (b := b) (x := x) R hx)) ∧
    (∀ (P : Rl G a b) (Q : Rl G b c), type_of% (p37_34 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q)) ∧
    (∀ (P : Rl G a b) (Q : Rl G b c), type_of% (p37_341 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q)) ∧
    (∀ (R : Rl G a a), type_of% (p37_37 (Ax := Hist G m .expressions ks) (a := a) R)) ∧
    (∀ (K : Kd s) (L : Kd t) (M : Kd u) (R : Rl G s u) (P : Rl G s t) (Q : Rl G t u), type_of% (p37_35 (Ax := Hist G m .expressions ks) (s := s) (t := t) (u := u) (K := K) (L := L) (M := M) R P Q)) ∧
    (∀ (K : Kd s) (R : Rl G s (cl (A1 c))) (P : Rl G s (cl (A1 b))) (Q : Rl G b c), type_of% (p37_351 (Ax := Hist G m .expressions ks) (b := b) (c := c) (s := s) (K := K) R P Q)) ∧
    (∀ (R : Rl G a c) (P : Rl G (cl (A1 a)) (cl (A1 b))) (Q : Rl G b c), type_of% (p37_352 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) R P Q)) ∧
    (∀ (K : Kd s) (L : Kd t) (M : Kd u) (N : Kd v) (R : Rl G s v) (S : Rl G v u) (P : Rl G s t) (Q : Rl G t u), type_of% (p37_353 (Ax := Hist G m .expressions ks) (s := s) (t := t) (u := u) (v := v) (K := K) (L := L) (M := M) (N := N) R S P Q)) :=
  ⟨fun x y R hx hy => p37_101 (Ax := Hist G m .expressions ks) (a := a) (b := b) (x := x) (y := y) R hx hy,
   fun x y R hx hy => p37_102 (Ax := Hist G m .expressions ks) (a := a) (b := b) (x := x) (y := y) R hx hy,
   fun x R κ hx => p37_103 (Ax := Hist G m .expressions ks) (a := a) (b := b) (x := x) R κ hx,
   fun y R hy => p37_11 (Ax := Hist G m .expressions ks) (a := a) (b := b) (y := y) R hy,
   fun y R hy => p37_111 (Ax := Hist G m .expressions ks) (a := a) (b := b) (y := y) R hy,
   fun R S => p37_12 (Ax := Hist G m .expressions ks) (a := a) (b := b) R S,
   fun P R => p37_131 (Ax := Hist G m .expressions ks) (a := a) (b := b) P R,
   fun P R => p37_14 (Ax := Hist G m .expressions ks) (a := a) (b := b) P R,
   fun R => p37_23 (Ax := Hist G m .expressions ks) (a := a) (b := b) R,
   fun R => p37_231 (Ax := Hist G m .expressions ks) (a := a) (b := b) R,
   fun x R hx => p37_24 (Ax := Hist G m .expressions ks) (a := a) (b := b) (x := x) R hx,
   fun P Q => p37_34 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q,
   fun P Q => p37_341 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q,
   fun R => p37_37 (Ax := Hist G m .expressions ks) (a := a) R,
   fun K L M R P Q => p37_35 (Ax := Hist G m .expressions ks) (s := s) (t := t) (u := u) (K := K) (L := L) (M := M) R P Q,
   fun K R P Q => p37_351 (Ax := Hist G m .expressions ks) (b := b) (c := c) (s := s) (K := K) R P Q,
   fun R P Q => p37_352 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) R P Q,
   fun K L M N R S P Q => p37_353 (Ax := Hist G m .expressions ks) (s := s) (t := t) (u := u) (v := v) (K := K) (L := L) (M := M) (N := N) R S P Q⟩

/-- **From ∗12·1 and ∗12·11**, through `red12`: ·354 ·355 ·47 ·5 ·104 ·6 ·601 ·61 ·62 ·63 ·64 ·65 ·66 ·69 ·67 ·68 ·31 ·311. K, L, M, N say whether the arguments are terms or classes. -/
theorem star37_redK2 {a b c s t u v : RTy} [Prd a] [Prd b] [Prd c] [Prd s] [Prd t] [Prd u] [Prd v] [RB G ks] :
    (∀ (K : Kd s) (N : Kd v) (R : Rl G s v) (S : Rl G v (cl (A1 c))) (P : Rl G s (cl (A1 b))) (Q : Rl G b c), type_of% (p37_354 (Ax := Hist G m .expressions ks) (b := b) (c := c) (s := s) (v := v) (K := K) (N := N) R S P Q)) ∧
    (∀ (M : Kd u) (N : Kd v) (R : Rl G (cl (A1 a)) v) (S : Rl G v u) (P : Rl G a b) (Q : Rl G (cl (A1 b)) u), type_of% (p37_355 (Ax := Hist G m .expressions ks) (a := a) (b := b) (u := u) (v := v) (M := M) (N := N) R S P Q)) ∧
    (∀ (R : Rl G a a) (κ : Kls G (A1 (cl (A1 a)))), type_of% (p37_47 (Ax := Hist G m .expressions ks) (a := a) R κ)) ∧
    (∀ (P : Rl G a b) (Q : Rl G (cl (A1 a)) (cl (A1 b))), type_of% (p37_5 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q)) ∧
    (∀ (K : Kd s) (L : Kd t) (R : Rl G s t) (β : Kls G (A1 t)), type_of% (p37_104 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) R β)) ∧
    (∀ (K : Kd s) (L : Kd t) (R : Rl G s t) (β : Kls G (A1 t)), type_of% (p37_6 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) R β)) ∧
    (∀ (K : Kd s) (R : Rl G s b), type_of% (p37_601 (Ax := Hist G m .expressions ks) (b := b) (s := s) (K := K) R)) ∧
    (∀ (K : Kd s) (L : Kd t) (R : Rl G s t) (α : Kls G (A1 s)) (β : Kls G (A1 t)), type_of% (p37_61 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) R α β)) ∧
    (∀ (y : Nat) (K : Kd s) (L : Kd t) (R : Rl G s t) (β : Kls G (A1 t)) (hy : G y = some t), type_of% (p37_62 (Ax := Hist G m .expressions ks) (s := s) (t := t) (y := y) (K := K) (L := L) R β hy)) ∧
    (∀ (K : Kd s) (L : Kd t) (ψ : RF) (R : Rl G s t) (β : Kls G (A1 t)) (h : QTyped Predicative G (rpush s rnil) ψ), type_of% (p37_63 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) (ψ := ψ) R β h)) ∧
    (∀ (K : Kd s) (L : Kd t) (ψ : RF) (R : Rl G s t) (β : Kls G (A1 t)) (h : QTyped Predicative G (rpush s rnil) ψ), type_of% (p37_64 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) (ψ := ψ) R β h)) ∧
    (∀ (K : Kd s) (L : Kd t) (R : Rl G s t) (α : Kls G (A1 s)) (β : Kls G (A1 t)), type_of% (p37_65 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) R α β)) ∧
    (∀ (K : Kd s) (L : Kd t) (R : Rl G s t) (α : Kls G (A1 s)) (β : Kls G (A1 t)), type_of% (p37_66 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) R α β)) ∧
    (∀ (K : Kd s) (L : Kd t) (R : Rl G s t) (S : Rl G s t) (β : Kls G (A1 t)), type_of% (p37_69 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) R S β)) ∧
    (∀ (K : Kd s) (L : Kd t) (M : Kd u) (γ : Kls G (A1 u)) (R : Rl G s t) (S : Rl G t u), type_of% (p37_67 (Ax := Hist G m .expressions ks) (s := s) (t := t) (u := u) (K := K) (L := L) (M := M) γ R S)) ∧
    (∀ (K : Kd s) (L : Kd t) (M : Kd u) (γ : Kls G (A1 u)) (P : Rl G s t) (Q : Rl G t u) (R : Rl G s u), type_of% (p37_68 (Ax := Hist G m .expressions ks) (s := s) (t := t) (u := u) (K := K) (L := L) (M := M) γ P Q R)) ∧
    (∀ (P : Rl G a b) (Q : Rl G b c), type_of% (p37_31 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q)) ∧
    (∀ (P : Rl G a b) (Q : Rl G b c), type_of% (p37_311 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q)) :=
  ⟨fun K N R S P Q => p37_354 (Ax := Hist G m .expressions ks) (b := b) (c := c) (s := s) (v := v) (K := K) (N := N) R S P Q,
   fun M N R S P Q => p37_355 (Ax := Hist G m .expressions ks) (a := a) (b := b) (u := u) (v := v) (M := M) (N := N) R S P Q,
   fun R κ => p37_47 (Ax := Hist G m .expressions ks) (a := a) R κ,
   fun P Q => p37_5 (Ax := Hist G m .expressions ks) (a := a) (b := b) P Q,
   fun K L R β => p37_104 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) R β,
   fun K L R β => p37_6 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) R β,
   fun K R => p37_601 (Ax := Hist G m .expressions ks) (b := b) (s := s) (K := K) R,
   fun K L R α β => p37_61 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) R α β,
   fun y K L R β hy => p37_62 (Ax := Hist G m .expressions ks) (s := s) (t := t) (y := y) (K := K) (L := L) R β hy,
   fun K L ψ R β h => p37_63 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) (ψ := ψ) R β h,
   fun K L ψ R β h => p37_64 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) (ψ := ψ) R β h,
   fun K L R α β => p37_65 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) R α β,
   fun K L R α β => p37_66 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) R α β,
   fun K L R S β => p37_69 (Ax := Hist G m .expressions ks) (s := s) (t := t) (K := K) (L := L) R S β,
   fun K L M γ R S => p37_67 (Ax := Hist G m .expressions ks) (s := s) (t := t) (u := u) (K := K) (L := L) (M := M) γ R S,
   fun K L M γ P Q R => p37_68 (Ax := Hist G m .expressions ks) (s := s) (t := t) (u := u) (K := K) (L := L) (M := M) γ P Q R,
   fun P Q => p37_31 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q,
   fun P Q => p37_311 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) P Q⟩

/-- **From ∗12·1 and ∗12·11**, through `red12`: ·7 ·701 ·702 ·703 ·704 ·705 ·706 ·707 ·708 ·709 ·71 ·711 ·712 ·713 ·72 ·721 ·73 ·731. K, L, M, N say whether the arguments are terms or classes. -/
theorem star37_redK3 {a b c : RTy} [Prd a] [Prd b] [Prd c] [RB G ks] :
    (∀ (R : Rl G a b) (β : Kls G (A1 b)), type_of% (p37_7 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)), type_of% (p37_701 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)) (κ : Kls G (A1 (cl (A1 a)))), type_of% (p37_702 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β κ)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)) (μ : Kls G (A1 (cl (A1 b)))), type_of% (p37_703 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α μ)) ∧
    (∀ (y : Nat) (R : Rl G a b) (β : Kls G (A1 b)) (hy : G y = some b), type_of% (p37_704 (Ax := Hist G m .expressions ks) (a := a) (b := b) (y := y) R β hy)) ∧
    (∀ (x : Nat) (R : Rl G a b) (α : Kls G (A1 a)) (hx : G x = some a), type_of% (p37_705 (Ax := Hist G m .expressions ks) (a := a) (b := b) (x := x) R α hx)) ∧
    (∀ (ψ : RF) (R : Rl G a b) (β : Kls G (A1 b)) (h : QTyped Predicative G (rpush (cl (A1 a)) rnil) ψ), type_of% (p37_706 (Ax := Hist G m .expressions ks) (a := a) (b := b) (ψ := ψ) R β h)) ∧
    (∀ (ψ : RF) (R : Rl G a b) (α : Kls G (A1 a)) (h : QTyped Predicative G (rpush (cl (A1 b)) rnil) ψ), type_of% (p37_707 (Ax := Hist G m .expressions ks) (a := a) (b := b) (ψ := ψ) R α h)) ∧
    (∀ (ψ : RF) (R : Rl G a b) (β : Kls G (A1 b)) (h : QTyped Predicative G (rpush (cl (A1 a)) rnil) ψ), type_of% (p37_708 (Ax := Hist G m .expressions ks) (a := a) (b := b) (ψ := ψ) R β h)) ∧
    (∀ (ψ : RF) (R : Rl G a b) (α : Kls G (A1 a)) (h : QTyped Predicative G (rpush (cl (A1 b)) rnil) ψ), type_of% (p37_709 (Ax := Hist G m .expressions ks) (a := a) (b := b) (ψ := ψ) R α h)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)) (κ : Kls G (A1 (cl (A1 a)))), type_of% (p37_71 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β κ)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)) (μ : Kls G (A1 (cl (A1 b)))), type_of% (p37_711 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α μ)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)) (κ : Kls G (A1 (cl (A1 a)))), type_of% (p37_712 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β κ)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)) (μ : Kls G (A1 (cl (A1 b)))), type_of% (p37_713 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α μ)) ∧
    (∀ (R : Rl G a c) (P : Rl G a b) (Q : Rl G b c) (γ : Kls G (A1 c)), type_of% (p37_72 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) R P Q γ)) ∧
    (∀ (R : Rl G a c) (P : Rl G a b) (Q : Rl G b c) (γ : Kls G (A1 a)), type_of% (p37_721 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) R P Q γ)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)), type_of% (p37_73 (Ax := Hist G m .expressions ks) (a := a) R β)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)), type_of% (p37_731 (Ax := Hist G m .expressions ks) (a := a) R β)) :=
  ⟨fun R β => p37_7 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β,
   fun R α => p37_701 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α,
   fun R β κ => p37_702 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β κ,
   fun R α μ => p37_703 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α μ,
   fun y R β hy => p37_704 (Ax := Hist G m .expressions ks) (a := a) (b := b) (y := y) R β hy,
   fun x R α hx => p37_705 (Ax := Hist G m .expressions ks) (a := a) (b := b) (x := x) R α hx,
   fun ψ R β h => p37_706 (Ax := Hist G m .expressions ks) (a := a) (b := b) (ψ := ψ) R β h,
   fun ψ R α h => p37_707 (Ax := Hist G m .expressions ks) (a := a) (b := b) (ψ := ψ) R α h,
   fun ψ R β h => p37_708 (Ax := Hist G m .expressions ks) (a := a) (b := b) (ψ := ψ) R β h,
   fun ψ R α h => p37_709 (Ax := Hist G m .expressions ks) (a := a) (b := b) (ψ := ψ) R α h,
   fun R β κ => p37_71 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β κ,
   fun R α μ => p37_711 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α μ,
   fun R β κ => p37_712 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β κ,
   fun R α μ => p37_713 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α μ,
   fun R P Q γ => p37_72 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) R P Q γ,
   fun R P Q γ => p37_721 (Ax := Hist G m .expressions ks) (a := a) (b := b) (c := c) R P Q γ,
   fun R β => p37_73 (Ax := Hist G m .expressions ks) (a := a) R β,
   fun R β => p37_731 (Ax := Hist G m .expressions ks) (a := a) R β⟩

/-- **From ∗12·1 and ∗12·11**, through `red12`: ·74 ·75 ·76 ·761 ·77 ·771 ·772 ·773 ·78 ·781 ·79 ·791. K, L, M, N say whether the arguments are terms or classes. -/
theorem star37_redK4 {a b : RTy} [Prd a] [Prd b] [RB G ks] :
    (∀ (R : Rl G a b) (β : Kls G (A1 b)), type_of% (p37_74 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)), type_of% (p37_75 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α)) ∧
    (∀ (R : Rl G a b) (β : Kls G (A1 b)), type_of% (p37_76 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β)) ∧
    (∀ (R : Rl G a b) (α : Kls G (A1 a)), type_of% (p37_761 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α)) ∧
    (∀ (R : Rl G a b), type_of% (p37_77 (Ax := Hist G m .expressions ks) (a := a) (b := b) R)) ∧
    (∀ (R : Rl G a b), type_of% (p37_771 (Ax := Hist G m .expressions ks) (a := a) (b := b) R)) ∧
    (∀ (R : Rl G a b), type_of% (p37_772 (Ax := Hist G m .expressions ks) (a := a) (b := b) R)) ∧
    (∀ (R : Rl G a b), type_of% (p37_773 (Ax := Hist G m .expressions ks) (a := a) (b := b) R)) ∧
    (∀ (R : Rl G a b), type_of% (p37_78 (Ax := Hist G m .expressions ks) (a := a) (b := b) R)) ∧
    (∀ (R : Rl G a b), type_of% (p37_781 (Ax := Hist G m .expressions ks) (a := a) (b := b) R)) ∧
    (∀ (R : Rl G a b), type_of% (p37_79 (Ax := Hist G m .expressions ks) (a := a) (b := b) R)) ∧
    (∀ (R : Rl G a b), type_of% (p37_791 (Ax := Hist G m .expressions ks) (a := a) (b := b) R)) :=
  ⟨fun R β => p37_74 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β,
   fun R α => p37_75 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α,
   fun R β => p37_76 (Ax := Hist G m .expressions ks) (a := a) (b := b) R β,
   fun R α => p37_761 (Ax := Hist G m .expressions ks) (a := a) (b := b) R α,
   fun R => p37_77 (Ax := Hist G m .expressions ks) (a := a) (b := b) R,
   fun R => p37_771 (Ax := Hist G m .expressions ks) (a := a) (b := b) R,
   fun R => p37_772 (Ax := Hist G m .expressions ks) (a := a) (b := b) R,
   fun R => p37_773 (Ax := Hist G m .expressions ks) (a := a) (b := b) R,
   fun R => p37_78 (Ax := Hist G m .expressions ks) (a := a) (b := b) R,
   fun R => p37_781 (Ax := Hist G m .expressions ks) (a := a) (b := b) R,
   fun R => p37_79 (Ax := Hist G m .expressions ks) (a := a) (b := b) R,
   fun R => p37_791 (Ax := Hist G m .expressions ks) (a := a) (b := b) R⟩

/-- **∗37·106**, which rests on ∗13·16 and ∗13·101 too (∗30·33): these come from ∗12·1. -/
theorem star37_red106 {a b : RTy} [Prd a] [Prd b] [RB G ks] (R : Rl G a b) (α : Kls G (A1 a)) {y : Nat} (hy : G y = some b) :
    type_of% (p37_106 (Ax := Hist G m .expressions ks) R α (red12.symm (Prd.pr (a := a))) hy (red12.subs (Prd.pr (a := a)) (ty_yat R hy))) := p37_106 (Ax := Hist G m .expressions ks) R α (red12.symm (Prd.pr (a := a))) hy (red12.subs (Prd.pr (a := a)) (ty_yat R hy))
/-- **∗37·106** from comprehension by order, R having a predicative function: ∗13·101 at its section is had from that. -/
theorem star37_order106 {a : RTy} [Prd a] [B : OB G] (R : Rl G a a) [RdC (Hist G .order r ks) R] (α : Kls G (A1 a)) {y : Nat} (hy : G y = some a) :
    Pr G (Hist G .order r ks) (elim (.imp (EDs R y) (.iff (.base (rat y ∊(R.cnv “ α))) (Dsc R y (.base ∊α))))) :=
  p37_106 (Ax := Hist G .order r ks) R α (order_symm (r := r) (ks := ks) B.wf B.rich Prd.pr) hy fun hx hz =>
    ((subs2_strict (r := r) (ks := ks) B.wf B.rich (Prd.pr (a := a)) (Prd.pr (a := a)) rfl R).1 y hy hx hz).mono fun _ k => .ax (hist_strict_order k)

/-- **From comprehension by order, with no reducibility**, the terms being of one type and the letters of relations standing for functions that have predicative ones: ·1 ·13 ·2 ·201 ·202 ·21 ·15 ·211 ·212 ·22 ·221 ·222 ·17 ·18 ·105 ·171 ·16 ·181 ·25 ·26. -/
theorem star37_order1 [Prd a] [OB G] :
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R] (x : Nat) (hx : G x = some a), type_of% (p37_1 (Ax := Hist G .order r ks) (a := a) (b := a) R β (x := x) hx)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q], type_of% (p37_13 (Ax := Hist G .order r ks) (a := a) (b := a) P Q β)) ∧
    (∀ (P : Rl G a a) (α : Kls G (A1 a)) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) P], type_of% (p37_2 (Ax := Hist G .order r ks) (a := a) (b := a) P α β)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q], type_of% (p37_201 (Ax := Hist G .order r ks) (a := a) (b := a) P Q α)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) (α : Kls G (A1 a)) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q], type_of% (p37_202 (Ax := Hist G .order r ks) (a := a) (b := a) P Q α β)) ∧
    (∀ (P : Rl G a a) (α : Kls G (A1 a)) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) P], type_of% (p37_21 (Ax := Hist G .order r ks) (a := a) (b := a) P α β)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_15 (Ax := Hist G .order r ks) (a := a) (b := a) R α)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q], type_of% (p37_211 (Ax := Hist G .order r ks) (a := a) (b := a) P Q α)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) (α : Kls G (A1 a)) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q], type_of% (p37_212 (Ax := Hist G .order r ks) (a := a) (b := a) P Q α β)) ∧
    (∀ (P : Rl G a a) (α : Kls G (A1 a)) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) P], type_of% (p37_22 (Ax := Hist G .order r ks) (a := a) (b := a) P α β)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q], type_of% (p37_221 (Ax := Hist G .order r ks) (a := a) (b := a) P Q α)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) (α : Kls G (A1 a)) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q], type_of% (p37_222 (Ax := Hist G .order r ks) (a := a) (b := a) P Q α β)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) (γ : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_17 (Ax := Hist G .order r ks) (a := a) (b := a) R β γ)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R] (y : Nat) (hy : G y = some a), type_of% (p37_18 (Ax := Hist G .order r ks) (a := a) (b := a) R β (y := y) hy)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) (y : Nat) (hy : G y = some a), type_of% (p37_105 (Ax := Hist G .order r ks) (a := a) (b := a) R α (y := y) hy)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) (β : Kls G (A1 a)), type_of% (p37_171 (Ax := Hist G .order r ks) (a := a) (b := a) R α β)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_16 (Ax := Hist G .order r ks) (a := a) (b := a) R α)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) (x : Nat) (hx : G x = some a), type_of% (p37_181 (Ax := Hist G .order r ks) (a := a) (b := a) R α (x := x) hx)) ∧
    (∀ (R : Rl G a a) [RdC (Hist G .order r ks) R], type_of% (p37_25 (Ax := Hist G .order r ks) (a := a) (b := a) R)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_26 (Ax := Hist G .order r ks) (a := a) (b := a) R β)) :=
  ⟨fun R β _ x hx => p37_1 (Ax := Hist G .order r ks) (a := a) (b := a) R β (x := x) hx,
   fun P Q β _ _ => p37_13 (Ax := Hist G .order r ks) (a := a) (b := a) P Q β,
   fun P α β _ => p37_2 (Ax := Hist G .order r ks) (a := a) (b := a) P α β,
   fun P Q α _ _ => p37_201 (Ax := Hist G .order r ks) (a := a) (b := a) P Q α,
   fun P Q α β _ _ => p37_202 (Ax := Hist G .order r ks) (a := a) (b := a) P Q α β,
   fun P α β _ => p37_21 (Ax := Hist G .order r ks) (a := a) (b := a) P α β,
   fun R α _ => p37_15 (Ax := Hist G .order r ks) (a := a) (b := a) R α,
   fun P Q α _ _ => p37_211 (Ax := Hist G .order r ks) (a := a) (b := a) P Q α,
   fun P Q α β _ _ => p37_212 (Ax := Hist G .order r ks) (a := a) (b := a) P Q α β,
   fun P α β _ => p37_22 (Ax := Hist G .order r ks) (a := a) (b := a) P α β,
   fun P Q α _ _ => p37_221 (Ax := Hist G .order r ks) (a := a) (b := a) P Q α,
   fun P Q α β _ _ => p37_222 (Ax := Hist G .order r ks) (a := a) (b := a) P Q α β,
   fun R β γ _ => p37_17 (Ax := Hist G .order r ks) (a := a) (b := a) R β γ,
   fun R β _ y hy => p37_18 (Ax := Hist G .order r ks) (a := a) (b := a) R β (y := y) hy,
   fun R α y hy => p37_105 (Ax := Hist G .order r ks) (a := a) (b := a) R α (y := y) hy,
   fun R α β => p37_171 (Ax := Hist G .order r ks) (a := a) (b := a) R α β,
   fun R α _ => p37_16 (Ax := Hist G .order r ks) (a := a) (b := a) R α,
   fun R α x hx => p37_181 (Ax := Hist G .order r ks) (a := a) (b := a) R α (x := x) hx,
   fun R _ => p37_25 (Ax := Hist G .order r ks) (a := a) (b := a) R,
   fun R β _ => p37_26 (Ax := Hist G .order r ks) (a := a) (b := a) R β⟩

/-- **From comprehension by order, with no reducibility**, the terms being of one type and the letters of relations standing for functions that have predicative ones: ·262 ·27 ·264 ·29 ·261 ·263 ·271 ·28 ·265 ·33 ·3 ·301 ·302 ·32 ·321 ·322 ·323 ·8 ·81 ·82. -/
theorem star37_order2 [Prd a] [OB G] :
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) (δ : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_262 (Ax := Hist G .order r ks) (a := a) (b := a) R β δ)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) β], type_of% (p37_27 (Ax := Hist G .order r ks) (a := a) (b := a) R β)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_264 (Ax := Hist G .order r ks) (a := a) (b := a) R α β)) ∧
    (∀ (R : Rl G a a) [RdC (Hist G .order r ks) R], type_of% (p37_29 (Ax := Hist G .order r ks) (a := a) (b := a) R)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_261 (Ax := Hist G .order r ks) (a := a) (b := a) R α)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) (γ : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_263 (Ax := Hist G .order r ks) (a := a) (b := a) R α γ)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) α], type_of% (p37_271 (Ax := Hist G .order r ks) (a := a) (b := a) R α)) ∧
    (∀ (R : Rl G a a) [RdC (Hist G .order r ks) R], type_of% (p37_28 (Ax := Hist G .order r ks) (a := a) (b := a) R)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_265 (Ax := Hist G .order r ks) (a := a) R α)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) (γ : Kls G (A1 a)) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q], type_of% (p37_33 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q γ)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q] (z : Nat) (hz : G z = some a), type_of% (p37_3 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q (z := z) hz)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q] (x : Nat) (hx : G x = some a), type_of% (p37_301 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q (x := x) hx)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) (R : Rl G a a) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q] [RdC (Hist G .order r ks) R] (x : Nat) (z : Nat) (hx : G x = some a) (hz : G z = some a), type_of% (p37_302 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q R (x := x) (z := z) hx hz)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q], type_of% (p37_32 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q], type_of% (p37_321 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q], type_of% (p37_322 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q)) ∧
    (∀ (P : Rl G a a) (Q : Rl G a a) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q], type_of% (p37_323 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q)) ∧
    (∀ (Q : Rl G a a) [RdC (Hist G .order r ks) Q] (α : Kls G (A1 a)) (β : Kls G (A1 a)), type_of% (p37_8 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) Q α β)) ∧
    (∀ (P : Rl G a a) (γ : Kls G (A1 a)) [RdC (Hist G .order r ks) P] (δ : Kls G (A1 a)), type_of% (p37_81 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P γ δ)) ∧
    (∀ (R : Rl G a a) (S : Rl G a a) (α : Kls G (A1 a)) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) S], type_of% (p37_82 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) (d := a) R S α β)) :=
  ⟨fun R β δ _ => p37_262 (Ax := Hist G .order r ks) (a := a) (b := a) R β δ,
   fun R β _ _ => p37_27 (Ax := Hist G .order r ks) (a := a) (b := a) R β,
   fun R α β _ => p37_264 (Ax := Hist G .order r ks) (a := a) (b := a) R α β,
   fun R _ => p37_29 (Ax := Hist G .order r ks) (a := a) (b := a) R,
   fun R α _ => p37_261 (Ax := Hist G .order r ks) (a := a) (b := a) R α,
   fun R α γ _ => p37_263 (Ax := Hist G .order r ks) (a := a) (b := a) R α γ,
   fun R α _ _ => p37_271 (Ax := Hist G .order r ks) (a := a) (b := a) R α,
   fun R _ => p37_28 (Ax := Hist G .order r ks) (a := a) (b := a) R,
   fun R α _ => p37_265 (Ax := Hist G .order r ks) (a := a) R α,
   fun P Q γ _ _ => p37_33 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q γ,
   fun P Q _ _ z hz => p37_3 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q (z := z) hz,
   fun P Q _ _ x hx => p37_301 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q (x := x) hx,
   fun P Q R _ _ _ x z hx hz => p37_302 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q R (x := x) (z := z) hx hz,
   fun P Q _ _ => p37_32 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q,
   fun P Q _ _ => p37_321 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q,
   fun P Q _ _ => p37_322 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q,
   fun P Q _ _ => p37_323 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P Q,
   fun Q _ α β => p37_8 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) Q α β,
   fun P γ _ δ => p37_81 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) P γ δ,
   fun R S α β _ _ => p37_82 (Ax := Hist G .order r ks) (a := a) (b := a) (c := a) (d := a) R S α β⟩

/-- **From comprehension by order, with no reducibility**, the terms being of one type and the letters of relations standing for functions that have predicative ones: ·39 ·36 ·38 ·4 ·401 ·402 ·411 ·412 ·42 ·421 ·43 ·431 ·44 ·441 ·45 ·451 ·46 ·461 ·462 ·41. -/
theorem star37_order3 [Prd a] [OB G] :
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_39 (Ax := Hist G .order r ks) (a := a) R α)) ∧
    (∀ (R : Rl G a a) [RdC (Hist G .order r ks) R], type_of% (p37_36 (Ax := Hist G .order r ks) (a := a) R)) ∧
    (∀ (R : Rl G a a) [RdC (Hist G .order r ks) R] (x : Nat) (hx : G x = some a), type_of% (p37_38 (Ax := Hist G .order r ks) (a := a) R (x := x) hx)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)), type_of% (p37_4 (Ax := Hist G .order r ks) (a := a) (b := a) R α)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_401 (Ax := Hist G .order r ks) (a := a) (b := a) R β)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_402 (Ax := Hist G .order r ks) (a := a) (b := a) R α β)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_411 (Ax := Hist G .order r ks) (a := a) (b := a) R α β)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) (δ : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_412 (Ax := Hist G .order r ks) (a := a) (b := a) R β δ)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_42 (Ax := Hist G .order r ks) (a := a) (b := a) R α β)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) (δ : Kls G (A1 a)) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) β], type_of% (p37_421 (Ax := Hist G .order r ks) (a := a) (b := a) R β δ)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) β], type_of% (p37_43 (Ax := Hist G .order r ks) (a := a) (b := a) R β)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) α], type_of% (p37_431 (Ax := Hist G .order r ks) (a := a) (b := a) R α)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) β], type_of% (p37_44 (Ax := Hist G .order r ks) (a := a) (b := a) R β)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) α], type_of% (p37_441 (Ax := Hist G .order r ks) (a := a) (b := a) R α)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) β], type_of% (p37_45 (Ax := Hist G .order r ks) (a := a) (b := a) R β)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) α], type_of% (p37_451 (Ax := Hist G .order r ks) (a := a) (b := a) R α)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R] (x : Nat) (hx : G x = some a), type_of% (p37_46 (Ax := Hist G .order r ks) (a := a) (b := a) R β (x := x) hx)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R] (x : Nat) (hx : G x = some a), type_of% (p37_461 (Ax := Hist G .order r ks) (a := a) (b := a) R β (x := x) hx)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) R] (y : Nat) (hy : G y = some a), type_of% (p37_462 (Ax := Hist G .order r ks) (a := a) (b := a) R α (y := y) hy)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_41 (Ax := Hist G .order r ks) (a := a) R α)) :=
  ⟨fun R α _ => p37_39 (Ax := Hist G .order r ks) (a := a) R α,
   fun R _ => p37_36 (Ax := Hist G .order r ks) (a := a) R,
   fun R _ x hx => p37_38 (Ax := Hist G .order r ks) (a := a) R (x := x) hx,
   fun R α => p37_4 (Ax := Hist G .order r ks) (a := a) (b := a) R α,
   fun R β _ => p37_401 (Ax := Hist G .order r ks) (a := a) (b := a) R β,
   fun R α β _ => p37_402 (Ax := Hist G .order r ks) (a := a) (b := a) R α β,
   fun R α β _ => p37_411 (Ax := Hist G .order r ks) (a := a) (b := a) R α β,
   fun R β δ _ => p37_412 (Ax := Hist G .order r ks) (a := a) (b := a) R β δ,
   fun R α β _ => p37_42 (Ax := Hist G .order r ks) (a := a) (b := a) R α β,
   fun R β δ _ _ => p37_421 (Ax := Hist G .order r ks) (a := a) (b := a) R β δ,
   fun R β _ _ => p37_43 (Ax := Hist G .order r ks) (a := a) (b := a) R β,
   fun R α _ _ => p37_431 (Ax := Hist G .order r ks) (a := a) (b := a) R α,
   fun R β _ _ => p37_44 (Ax := Hist G .order r ks) (a := a) (b := a) R β,
   fun R α _ _ => p37_441 (Ax := Hist G .order r ks) (a := a) (b := a) R α,
   fun R β _ _ => p37_45 (Ax := Hist G .order r ks) (a := a) (b := a) R β,
   fun R α _ => p37_451 (Ax := Hist G .order r ks) (a := a) (b := a) R α,
   fun R β _ x hx => p37_46 (Ax := Hist G .order r ks) (a := a) (b := a) R β (x := x) hx,
   fun R β _ x hx => p37_461 (Ax := Hist G .order r ks) (a := a) (b := a) R β (x := x) hx,
   fun R α _ y hy => p37_462 (Ax := Hist G .order r ks) (a := a) (b := a) R α (y := y) hy,
   fun R α _ => p37_41 (Ax := Hist G .order r ks) (a := a) R α⟩

/-- **From comprehension by order, with no reducibility**, the terms being of one type and the letters of relations standing for functions that have predicative ones: ·413 ·501 ·502 ·51 ·52. -/
theorem star37_order4 [Prd a] [OB G] :
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_413 (Ax := Hist G .order r ks) (a := a) R α β)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_501 (Ax := Hist G .order r ks) (a := a) (b := a) R β)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) R], type_of% (p37_502 (Ax := Hist G .order r ks) (a := a) (b := a) R α)) ∧
    (∀ (R : Rl G a a) (β : Kls G (A1 a)) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) β], type_of% (p37_51 (Ax := Hist G .order r ks) (a := a) (b := a) R β)) ∧
    (∀ (R : Rl G a a) (α : Kls G (A1 a)) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) α], type_of% (p37_52 (Ax := Hist G .order r ks) (a := a) (b := a) R α)) :=
  ⟨fun R α β _ => p37_413 (Ax := Hist G .order r ks) (a := a) R α β,
   fun R β _ => p37_501 (Ax := Hist G .order r ks) (a := a) (b := a) R β,
   fun R α _ => p37_502 (Ax := Hist G .order r ks) (a := a) (b := a) R α,
   fun R β _ _ => p37_51 (Ax := Hist G .order r ks) (a := a) (b := a) R β,
   fun R α _ _ => p37_52 (Ax := Hist G .order r ks) (a := a) (b := a) R α⟩
end In

/-! ## 4. Discharged by definition -/

section Discharged
variable [PrA (A2 a b)] [PrA (A1 b)] (R : Rl G a b) (β : Kls G (A1 b))
/-- (∗37·01): R‘‘β is x̂{(∃y) . y ∈ β . xRy}. -/
theorem dis37_01 : (R “ β).f = .ex b (∊β ⋏ ∊R) := rfl
end Discharged
section Discharged
variable {s t : RTy} [Prd a] [Prd b] [Prd s] [Prd t] {K : Kd s} {L : Kd t} (R : Rl G a b) (S : Rl G s t) (β : Kls G (A1 t))
omit [Prd t] in
/-- (∗37·01) where the terms may be classes. -/
theorem dis37_01K (φ r : RF) : im t φ r = .ex t (φ ⋏ r) := rfl
/-- (∗37·04): "R‘‘‘κ" is written out as R_∈‘‘κ, so ∗37·103 has one formula at its two ends. -/
theorem dis37_04 (κ : Kls G (A1 (cl (A1 b)))) : im (cl (A1 b)) (inn (.cs b) κ) (rE a b ∊R) = .ex (cl (A1 b)) (inn (.cs b) κ ⋏ rE a b ∊R) := rfl
omit [Prd s] [Prd t] in
/-- (∗37·05) at ·104: E!!R‘‘β is y ∈ β .⊃ᵧ. E!R‘y. -/
theorem dis37_05 : EE K t (inn L β) (rl K L S) = .all t (inn L β ⊃ᶠ EV K (rl K L S)) := rfl
end Discharged
end M3

#print axioms M3.img11_red
#print axioms M3.img_carryR
#print axioms M3.img_carryB
#print axioms M3.img11_order
#print axioms M3.star37_red1
#print axioms M3.star37_red2
#print axioms M3.star37_red3
#print axioms M3.star37_red4
#print axioms M3.star37_redK1
#print axioms M3.star37_redK2
#print axioms M3.star37_redK3
#print axioms M3.star37_redK4
#print axioms M3.star37_red106
#print axioms M3.star37_order106
#print axioms M3.star37_order1
#print axioms M3.star37_order2
#print axioms M3.star37_order3
#print axioms M3.star37_order4
#print axioms M3.dis37_01
#print axioms M3.dis37_01K
#print axioms M3.dis37_04
#print axioms M3.dis37_05
