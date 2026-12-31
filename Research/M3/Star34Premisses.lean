import Research.M3.Star34
import Research.M3.Star33Premisses
/-
What ∗34 rests on. Experimental, AI-drafted, provisional. Codex's review of 30 December 2026 read this file and the records of ∗34, without running Lean; nothing here is independently verified. No existing file is changed.

  §1  ∗12·11 at "(∃y) . xRy . ySz". Comprehension by order gives R | S for an R and an S that have predicative functions, if y is of no higher order than the higher of x and z
  §2  the premisses of ∗34 gathered: `RB` is ∗12·1 and ∗12·11 for expressions; `OB` comprehension by order without them; `Low a b` "b is of no higher order than a"; `Mid a b c` the condition of §1
  §3  the propositions with these premisses put in
  §4  what cannot be spared: ∗12·11 at S for ·702 ·703
  §5  the citations of ∗34 that are discharged by definition

Not settled: whether strict comprehension gives any of ∗34; whether the conditions on orders can be spared; whether the propositions not named in §4 need ∗12·11 at their letters
or at a product, above all ·2 ·63 ·7 ·701, which speak of Cnv‘(R | S).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. ∗12·11 at the relative product -/

theorem prod11_red (pa : Predicative a) (pc : Predicative c) {m : CompMode} {ks : List Nat} (k2 : 2 ∈ ks) [PrA (A2 a b)] [PrA (A2 b c)] : Prod11 G (Hist G m .expressions ks) a b c :=
  ⟨fun R S _ _ => red_expressions (as := A2 a c) (pa2 pa pc) (R.prod S).ty k2⟩
theorem s_facL (cc : Closed Predicative G Ax) {C p q r : RF} (o : OK G r) (h : Pr G Ax (C ⊃ᶠ (p ≡ᶠ q))) : Pr G Ax (C ⊃ᶠ (p ⋏ r ≡ᶠ q ⋏ r)) := lin1 cc h fun _ => lin0 (by sig) (by prop)
theorem s_facR (cc : Closed Predicative G Ax) {C p q r : RF} (o : OK G r) (h : Pr G Ax (C ⊃ᶠ (p ≡ᶠ q))) : Pr G Ax (C ⊃ᶠ (r ⋏ p ≡ᶠ r ⋏ q)) := lin1 cc h fun _ => lin0 (by sig) (by prop)
section Carry
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b c)]
omit E1 in
/-- R | S for a function g!(x̂,ŷ) that is R, -/
theorem prod_carryL {g : Nat} (hg : G g = some (cl (A2 a b))) (R : Rl G a b) [RdC Ax R] {q : RF} (hq : TY G (pushN (A2 b c) rnil) q) :
    Pr G Ax (Coex (A2 a b) (lett (A2 a b) g) R.f ⊃ᶠ allN (A2 a c) (prodF b (lett (A2 a b) g) q ≡ᶠ prodF b ∊R q)) := by
  have tl := q_lett (G := G) (as := A2 a b) hg
  have t := tyI (as := A2 a b) tl (tyM R)
  have oC : OK G (allN (A2 a b) (lett (A2 a b) g ≡ᶠ ∊R)) := allN_q P0.pa t
  refine s_impT E0.cc (lett_carry hg R) (genC2 E0.rich P2.pa.1 P2.pa.2.1 (u := prodF b (lett (A2 a b) g) q ≡ᶠ prodF b ∊R q) (tyI (as := A2 a c) (ty_prodF tl hq) (ty_prodF (tyM R) hq)) oC fun x z hx hz => ?_)
  show Pr G Ax (_ ⊃ᶠ (rat2 x z (prodF b _ q) ≡ᶠ rat2 x z (prodF b _ q)))
  rw [open_prodF hq, open_prodF hq]
  refine Th_iffC hx hz tl hq (tyM R) hq E0.rich E0.cc oC fun y hy => ?_
  have o := ok2 hq hy hz
  have i : Pr G Ax (_ ⊃ᶠ (rat2 x y (lett (A2 a b) g) ≡ᶠ rat2 x y ∊R)) := at_two (Ax := Ax) (a := a) (b := b) E0.cc P0.pa.1 P0.pa.2.1 (u := lett (A2 a b) g ≡ᶠ ∊R) t hx hy
  exact s_facL E0.cc o i
omit P0 E0 in
/-- and one that is S. -/
theorem prod_carryR {h : Nat} (hh : G h = some (cl (A2 b c))) (S : Rl G b c) [RdC Ax S] {p : RF} (hp : TY G (pushN (A2 a b) rnil) p) :
    Pr G Ax (Coex (A2 b c) (lett (A2 b c) h) S.f ⊃ᶠ allN (A2 a c) (prodF b p (lett (A2 b c) h) ≡ᶠ prodF b p ∊S)) := by
  have tl := q_lett (G := G) (as := A2 b c) hh
  have t := tyI (as := A2 b c) tl (tyM S)
  have oC : OK G (allN (A2 b c) (lett (A2 b c) h ≡ᶠ ∊S)) := allN_q P1.pa t
  refine s_impT E1.cc (lett_carry hh S) (genC2 E1.rich P2.pa.1 P2.pa.2.1 (u := prodF b p (lett (A2 b c) h) ≡ᶠ prodF b p ∊S) (tyI (as := A2 a c) (ty_prodF hp tl) (ty_prodF hp (tyM S))) oC fun x z hx hz => ?_)
  show Pr G Ax (_ ⊃ᶠ (rat2 x z (prodF b p _) ≡ᶠ rat2 x z (prodF b p _)))
  rw [open_prodF tl, open_prodF (tyM S)]
  refine Th_iffC hx hz hp tl hp (tyM S) E1.rich E1.cc oC fun y hy => ?_
  have o := ok2 hp hx hy
  have i : Pr G Ax (_ ⊃ᶠ (rat2 y z (lett (A2 b c) h) ≡ᶠ rat2 y z ∊S)) := at_two (Ax := Ax) (a := b) (b := c) E1.cc P1.pa.1 P1.pa.2.1 (u := lett (A2 b c) h ≡ᶠ ∊S) t hy hz
  exact s_facR E1.cc o i
end Carry
theorem ord_lift1 {n : Nat} {p : RF} (h : ordF G (pushN (A2 a b) rnil) p ≤ n) : ordF G (rpush b (rpush c (rpush a rnil))) (lift1 p) ≤ n :=
  ord_apply (B := pushN (A2 a b) rnil) (fun _ hz => hz) (fun i hi => by match i, hi with | 0, hi => exact hi | 1, hi => exact hi | _+2, hi => exact hi) h
theorem ord_exch3 {n : Nat} {p : RF} (ha : order a ≤ n) (h : ordF G (pushN (A2 b c) rnil) p ≤ n) : ordF G (rpush b (rpush c (rpush a rnil))) (exch p) ≤ n :=
  ord_apply (B := pushN (A2 b c) rnil) (fun _ hz => hz) (fun i hi => by match i, hi with | 0, hi => exact hi | 1, hi => exact hi | 2, _ => exact ha | _+3, _ => exact Nat.zero_le _) h
/-- **∗34·01**: comprehension by order gives x̂ẑ{(∃y) . xRy . ySz}, if y is of no higher order than x or of no higher order than z, and R and S have predicative functions. -/
theorem prod11_order (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) (pc : Predicative c) (e : order b ≤ max (order a) (order c)) {r : RedMode} {ks : List Nat} :
    letI := prA2 pa pb; letI := prA2 pb pc; Prod11 G (Hist G .order r ks) a b c := by
  letI P0 := prA2 pa pb; letI P1 := prA2 pb pc; letI P2 := prA2 pa pc
  haveI := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI := cal_2_order hG rich pb pc (r := r) (ks := ks); haveI := cal_2_order hG rich pa pc (r := r) (ks := ks)
  refine ⟨fun R S i j => red_from (as := A2 a b) (bs := A2 a c) (fun g => prodF b (lett (A2 a b) g) ∊S) R.ty (R.prod S).ty (fun g hg => ty_prodF (q_lett hg) (tyM S)) i.red (fun g hg => ?_) fun g hg => prod_carryL hg R (tyM S)⟩
  refine red_from (as := A2 b c) (bs := A2 a c) (fun h => prodF b (lett (A2 a b) g) (lett (A2 b c) h)) S.ty (ty_prodF (q_lett hg) (tyM S)) (fun h hh => ty_prodF (q_lett hg) (q_lett hh)) j.red (fun h hh => ?_) fun h hh => prod_carryR hh S (q_lett hg)
  have t := qtyped_predicative.mp (ty_prodF (q_lett (as := A2 a b) hg) (q_lett (as := A2 b c) hh))
  have m : maxOrder (A2 a c) = max (order a) (max (order c) 0) := rfl
  exact .ax (.inl (.mk ⟨⟨predicativeA_wf _ P2.pa, Nat.lt_succ_self _⟩, t.1, Nat.max_le.mpr ⟨by show order b + 1 ≤ _; omega,
    Nat.max_le.mpr ⟨ord_lift1 (ord_lett2 hg (by omega) (by omega)), ord_exch3 (by omega) (ord_lett2 hh (by omega) (by omega))⟩⟩⟩ P2.pa t.2))

/-! ## 2. The premisses gathered -/

/-- "The order of x is one more than that of its arguments": the types PM use. -/
class Prd (a : RTy) : Prop where
  pr : Predicative a
instance : Prd .ind := ⟨trivial⟩
instance [P : PrA as] : Prd (cl as) := ⟨cl_pred P.pa⟩
instance [p : Prd a] : PrA (A1 a) := prA1 p.pr
instance [p : Prd a] [q : Prd b] : PrA (A2 a b) := prA2 p.pr q.pr
/-- b is of no higher order than a. -/
class Low (a b : RTy) : Prop where
  le : order b ≤ order a
instance : Low a a := ⟨Nat.le_refl _⟩
/-- b is of no higher order than a, or of no higher order than c. -/
class Mid (a b c : RTy) : Prop where
  le : order b ≤ max (order a) (order c)
instance : Mid a a b := ⟨Nat.le_max_left _ _⟩
instance : Mid b a a := ⟨Nat.le_max_right _ _⟩
/-- a is of order n. -/
class Ord (a : RTy) (n : outParam Nat) : Prop where
  eq : order a = n
instance (priority := 50) {n : Nat} [p : Ord a n] [q : Ord b n] : Low a b := ⟨by have := p.eq; have := q.eq; omega⟩
instance (priority := 50) {n : Nat} [p : Ord a n] [q : Ord b n] : Mid a b c := ⟨by have := p.eq; have := q.eq; omega⟩
/-- ∗12·1 and ∗12·11, for expressions. -/
class RB (G : RCtx) (ks : List Nat) : Prop where
  wf : WFC G
  rich : Rich G
  k1 : 1 ∈ ks
  k2 : 2 ∈ ks
/-- What comprehension by order asks. -/
class OB (G : RCtx) : Prop where
  wf : WFC G
  rich : Rich G
section Red
variable {m : CompMode} {ks : List Nat} [B : RB G ks]
instance [p : Prd a] : Cal G (Hist G m .expressions ks) (A1 a) := cal_1 B.wf B.rich p.pr B.k1
instance [p : Prd a] [q : Prd b] : Cal G (Hist G m .expressions ks) (A2 a b) := cal_2 B.wf B.rich p.pr q.pr B.k1 B.k2
instance [p : Prd a] (α : Kls G (A1 a)) : RdC (Hist G m .expressions ks) α := rdc_1 B.wf B.rich p.pr B.k1 α
instance [p : Prd a] [q : Prd b] (R : Rl G a b) : RdC (Hist G m .expressions ks) R := rdc_2 B.wf B.rich p.pr q.pr B.k1 B.k2 R
instance [p : Prd a] [q : Prd b] : Cnv11 G (Hist G m .expressions ks) a b := cnv11_red p.pr q.pr B.k2
instance [p : Prd a] [q : Prd b] : Arr11 G (Hist G m .expressions ks) a b := arr11_red p.pr q.pr B.k1 B.k2
instance [p : Prd a] [Prd b] [q : Prd c] : Prod11 G (Hist G m .expressions ks) a b c := prod11_red p.pr q.pr B.k2
instance [Prd a] [Prd b] [Prd c] [Prd d] (W : Mk G (Hist G m .expressions ks) a b c d) : D11 W := d11_red B.k2 W
instance [Prd a] [Prd b] [Prd c] [Prd d] (W : Mk G (Hist G m .expressions ks) a b c d) : D1 W := d1_red B.k1 W
end Red
section Order
variable {r : RedMode} {ks : List Nat} [B : OB G]
instance [p : Prd a] : Cal G (Hist G .order r ks) (A1 a) := cal_1_order B.wf B.rich p.pr
instance [p : Prd a] [q : Prd b] : Cal G (Hist G .order r ks) (A2 a b) := cal_2_order B.wf B.rich p.pr q.pr
instance [p : Prd a] [q : Prd b] : Cnv11 G (Hist G .order r ks) a b := cnv11_order B.wf B.rich p.pr q.pr
instance [p : Prd a] [q : Prd b] [e : Low a b] : Arr11 G (Hist G .order r ks) a b := arr11_order B.wf B.rich p.pr q.pr e.le
instance [p : Prd a] [q : Prd b] [s : Prd c] [e : Mid a b c] : Prod11 G (Hist G .order r ks) a b c := prod11_order B.wf B.rich p.pr q.pr s.pr e.le
instance [p : Prd a] [q : Prd b] : D11 (mD (G := G) (Ax := Hist G .order r ks) (a := a) (b := b)) := (d11_order B.wf B.rich p.pr q.pr).1
instance [p : Prd a] [q : Prd b] : D11 (mI (G := G) (Ax := Hist G .order r ks) (a := a) (b := b)) := (d11_order B.wf B.rich p.pr q.pr).2
instance [p : Prd a] : D11 (mC (G := G) (Ax := Hist G .order r ks) (a := a)) := d11_orderC B.wf B.rich p.pr
instance [p : Prd a] [q : Prd b] [e : Low a b] : D1 (mD (G := G) (Ax := Hist G .order r ks) (a := a) (b := b)) := d1_orderD B.wf B.rich p.pr q.pr e.le
instance [p : Prd a] [q : Prd b] [e : Low b a] : D1 (mI (G := G) (Ax := Hist G .order r ks) (a := a) (b := b)) := d1_orderI B.wf B.rich p.pr q.pr e.le
instance [p : Prd a] : D1 (mC (G := G) (Ax := Hist G .order r ks) (a := a)) := d1_orderC B.wf B.rich p.pr
end Order

/-! ## 3. With these premisses put in -/

section In
variable [Prd a] [Prd b] [Prd c] [Prd d] {m : CompMode} {r : RedMode} {ks : List Nat}
/-- **From ∗12·1 and ∗12·11**, whatever the comprehension and the orders: the 29 in which x, y and z may be of different types. -/
theorem star34_red [RB G ks] (P P' : Rl G a b) (Q Q' : Rl G b c) (R : Rl G c d) (T : Rl G b a) :
    (∀ x z (hx : G x = some a) (hz : G z = some c), type_of% (p34_1 (Ax := Hist G m .expressions ks) P Q hx hz)) ∧ (∀ x z (hx : G x = some a) (hz : G z = some c), type_of% (p34_11 (Ax := Hist G m .expressions ks) P Q hx hz)) ∧ (type_of% (p34_12 (Ax := Hist G m .expressions ks) P Q)) ∧
    (type_of% (p34_2 (Ax := Hist G m .expressions ks) P Q)) ∧ (type_of% (p34_202 (Ax := Hist G m .expressions ks) P Q)) ∧ (type_of% (p34_203 (Ax := Hist G m .expressions ks) P Q)) ∧
    (type_of% (p34_21 (Ax := Hist G m .expressions ks) P Q R)) ∧ (type_of% (p34_23 (Ax := Hist G m .expressions ks) P Q Q')) ∧ (type_of% (p34_24 (Ax := Hist G m .expressions ks) P P' Q)) ∧
    (type_of% (p34_25 (Ax := Hist G m .expressions ks) P Q Q')) ∧ (type_of% (p34_26 (Ax := Hist G m .expressions ks) P P' Q)) ∧ (type_of% (p34_27 (Ax := Hist G m .expressions ks) P P' Q)) ∧
    (type_of% (p34_28 (Ax := Hist G m .expressions ks) P Q Q')) ∧ (type_of% (p34_29 (Ax := Hist G m .expressions ks) P Q Q' R)) ∧ (type_of% (p34_3 (Ax := Hist G m .expressions ks) P Q)) ∧
    (type_of% (p34_301 (Ax := Hist G m .expressions ks) P Q)) ∧ (type_of% (p34_31 (Ax := Hist G m .expressions ks) P Q)) ∧ (type_of% (p34_32 (Ax := Hist G m .expressions ks) P Q)) ∧
    (∀ x (hx : G x = some a), type_of% (p34_33 (Ax := Hist G m .expressions ks) P hx)) ∧ (type_of% (p34_34 (Ax := Hist G m .expressions ks) P P' Q Q')) ∧ (type_of% (p34_35 (Ax := Hist G m .expressions ks) P Q)) ∧
    (type_of% (p34_351 (Ax := Hist G m .expressions ks) P Q)) ∧ (type_of% (p34_36 (Ax := Hist G m .expressions ks) P Q)) ∧ (type_of% (p34_361 (Ax := Hist G m .expressions ks) P Q R)) ∧
    (type_of% (p34_37 (Ax := Hist G m .expressions ks) P T)) ∧ (type_of% (p34_7 (Ax := Hist G m .expressions ks) P)) ∧ (type_of% (p34_701 (Ax := Hist G m .expressions ks) P)) ∧
    (type_of% (p34_702 (Ax := Hist G m .expressions ks) P)) ∧ (type_of% (p34_703 (Ax := Hist G m .expressions ks) P)) :=
  ⟨fun _ _ hx hz => p34_1 (Ax := Hist G m .expressions ks) P Q hx hz, fun _ _ hx hz => p34_11 (Ax := Hist G m .expressions ks) P Q hx hz, p34_12 (Ax := Hist G m .expressions ks) P Q, p34_2 (Ax := Hist G m .expressions ks) P Q, p34_202 (Ax := Hist G m .expressions ks) P Q, p34_203 (Ax := Hist G m .expressions ks) P Q, p34_21 (Ax := Hist G m .expressions ks) P Q R, p34_23 (Ax := Hist G m .expressions ks) P Q Q', p34_24 (Ax := Hist G m .expressions ks) P P' Q, p34_25 (Ax := Hist G m .expressions ks) P Q Q', p34_26 (Ax := Hist G m .expressions ks) P P' Q, p34_27 (Ax := Hist G m .expressions ks) P P' Q, p34_28 (Ax := Hist G m .expressions ks) P Q Q', p34_29 (Ax := Hist G m .expressions ks) P Q Q' R, p34_3 (Ax := Hist G m .expressions ks) P Q, p34_301 (Ax := Hist G m .expressions ks) P Q, p34_31 (Ax := Hist G m .expressions ks) P Q, p34_32 (Ax := Hist G m .expressions ks) P Q, fun _ hx => p34_33 (Ax := Hist G m .expressions ks) P hx, p34_34 (Ax := Hist G m .expressions ks) P P' Q Q', p34_35 (Ax := Hist G m .expressions ks) P Q, p34_351 (Ax := Hist G m .expressions ks) P Q, p34_36 (Ax := Hist G m .expressions ks) P Q, p34_361 (Ax := Hist G m .expressions ks) P Q R, p34_37 (Ax := Hist G m .expressions ks) P T, p34_7 (Ax := Hist G m .expressions ks) P, p34_701 (Ax := Hist G m .expressions ks) P, p34_702 (Ax := Hist G m .expressions ks) P, p34_703 (Ax := Hist G m .expressions ks) P⟩
/-- The 21 about relations between terms of one type. -/
theorem star34_redC [RB G ks] (P Q : Rl G a a) :
    (type_of% (p34_302 (Ax := Hist G m .expressions ks) P Q)) ∧ (type_of% (p34_38 (Ax := Hist G m .expressions ks) P Q)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p34_5 (Ax := Hist G m .expressions ks) P hx hy)) ∧
    (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p34_51 (Ax := Hist G m .expressions ks) P hx hy)) ∧ (type_of% (p34_52 (Ax := Hist G m .expressions ks) P)) ∧ (type_of% (p34_53 (Ax := Hist G m .expressions ks) P)) ∧
    (type_of% (p34_531 (Ax := Hist G m .expressions ks) P)) ∧ (∀ x (hx : G x = some a), type_of% (p34_54 (Ax := Hist G m .expressions ks) P hx)) ∧ (type_of% (p34_55 (Ax := Hist G m .expressions ks) P Q)) ∧
    (type_of% (p34_56 (Ax := Hist G m .expressions ks) P)) ∧ (type_of% (p34_6 (Ax := Hist G m .expressions ks) P Q)) ∧ (type_of% (p34_62 (Ax := Hist G m .expressions ks) P Q)) ∧
    (type_of% (p34_63 (Ax := Hist G m .expressions ks) P)) ∧ (type_of% (p34_73 (Ax := Hist G m .expressions ks) P Q)) ∧ (type_of% (p34_8 (Ax := Hist G m .expressions ks) P)) ∧
    (type_of% (p34_81 (Ax := Hist G m .expressions ks) P)) ∧ (∀ x (hx : G x = some a), type_of% (p34_82 (Ax := Hist G m .expressions ks) P hx)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p34_83 (Ax := Hist G m .expressions ks) P hx hy)) ∧
    (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p34_84 (Ax := Hist G m .expressions ks) P hx hy)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p34_841 (Ax := Hist G m .expressions ks) P hx hy)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p34_85 (Ax := Hist G m .expressions ks) P hx hy)) :=
  ⟨p34_302 (Ax := Hist G m .expressions ks) P Q, p34_38 (Ax := Hist G m .expressions ks) P Q, fun _ _ hx hy => p34_5 (Ax := Hist G m .expressions ks) P hx hy, fun _ _ hx hy => p34_51 (Ax := Hist G m .expressions ks) P hx hy, p34_52 (Ax := Hist G m .expressions ks) P, p34_53 (Ax := Hist G m .expressions ks) P, p34_531 (Ax := Hist G m .expressions ks) P, fun _ hx => p34_54 (Ax := Hist G m .expressions ks) P hx, p34_55 (Ax := Hist G m .expressions ks) P Q, p34_56 (Ax := Hist G m .expressions ks) P, p34_6 (Ax := Hist G m .expressions ks) P Q, p34_62 (Ax := Hist G m .expressions ks) P Q, p34_63 (Ax := Hist G m .expressions ks) P, p34_73 (Ax := Hist G m .expressions ks) P Q, p34_8 (Ax := Hist G m .expressions ks) P, p34_81 (Ax := Hist G m .expressions ks) P, fun _ hx => p34_82 (Ax := Hist G m .expressions ks) P hx, fun _ _ hx hy => p34_83 (Ax := Hist G m .expressions ks) P hx hy, fun _ _ hx hy => p34_84 (Ax := Hist G m .expressions ks) P hx hy, fun _ _ hx hy => p34_841 (Ax := Hist G m .expressions ks) P hx hy, fun _ _ hx hy => p34_85 (Ax := Hist G m .expressions ks) P hx hy⟩
/-- ·4 ·41 ·42; ∗13·16 and ∗13·101 come from ∗12·1. -/
theorem star34_redE [B : RB G ks] (P : Rl G a b) (Q : Rl G b c) (S : Rl G a c) :
    (∀ x y z, G x = some a → G y = some b → G z = some c → Pr G (Hist G m .expressions ks) (elim (eqR x P y) ⋏ elim (eqR y Q z) ⊃ᶠ elim (eqR x (P.prod Q) z))) ∧
    (∀ z, G z = some c → Pr G (Hist G m .expressions ks) (elim (EDs2 P Q z) ⊃ᶠ elim (dd41 P Q z))) ∧ Pr G (Hist G m .expressions ks) (elim (allDD2 S P Q) ⊃ᶠ S ≐ P.prod Q) := by
  have pa : Predicative a := Prd.pr; have pb : Predicative b := Prd.pr; have pc : Predicative c := Prd.pr
  have sa : HSymm G _ a := expressions_symm (c := m) B.wf B.rich pa B.k1; have sb : HSymm G _ b := expressions_symm (c := m) B.wf B.rich pb B.k1
  have sP := subs2_red (c := m) B.wf B.rich pa pb B.k1 P
  have sQ := (subs2_red (c := m) B.wf B.rich pb pc B.k1 Q).1; have sS := (subs2_red (c := m) B.wf B.rich pa pc B.k1 S).1
  exact ⟨fun x y z hx hy hz => p34_4 P Q sa sb sP sQ hx hy hz, fun z hz => p34_41 P Q sa sb sP sQ hz, p34_42 P Q S sa sb sP sQ sS⟩
/-- **From comprehension by order, with no reducibility**, if the letters stand for functions that have predicative ones and each middle variable is of no higher order than one of its
    neighbours: the 13 that ask only for products and converses. Where the types are a, b, c, one condition is enough, b ≤ max(a, c), which `Mid a b c` and `Mid c b a` both say.
    ·21 and ·29 ask for all four: b ≤ max(a, c), c ≤ max(a, d), c ≤ max(b, d), b ≤ max(a, d). ·11 and ·12 are below: the arrows also need a ≤ b and c ≤ b. -/
theorem star34_order [OB G] [Mid a b c] [Mid c b a] [Mid a c d] [Mid b c d] [Mid a b d] (P P' : Rl G a b) (Q Q' : Rl G b c) (R : Rl G c d) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) P'] [RdC (Hist G .order r ks) Q] [RdC (Hist G .order r ks) Q'] [RdC (Hist G .order r ks) R] :
    (∀ x z (hx : G x = some a) (hz : G z = some c), type_of% (p34_1 (Ax := Hist G .order r ks) P Q hx hz)) ∧ (type_of% (p34_2 (Ax := Hist G .order r ks) P Q)) ∧ (type_of% (p34_202 (Ax := Hist G .order r ks) P Q)) ∧
    (type_of% (p34_203 (Ax := Hist G .order r ks) P Q)) ∧ (type_of% (p34_21 (Ax := Hist G .order r ks) P Q R)) ∧ (type_of% (p34_23 (Ax := Hist G .order r ks) P Q Q')) ∧
    (type_of% (p34_24 (Ax := Hist G .order r ks) P P' Q)) ∧ (type_of% (p34_25 (Ax := Hist G .order r ks) P Q Q')) ∧ (type_of% (p34_26 (Ax := Hist G .order r ks) P P' Q)) ∧
    (type_of% (p34_27 (Ax := Hist G .order r ks) P P' Q)) ∧ (type_of% (p34_28 (Ax := Hist G .order r ks) P Q Q')) ∧ (type_of% (p34_29 (Ax := Hist G .order r ks) P Q Q' R)) ∧
    (type_of% (p34_34 (Ax := Hist G .order r ks) P P' Q Q')) :=
  ⟨fun _ _ hx hz => p34_1 (Ax := Hist G .order r ks) P Q hx hz, p34_2 (Ax := Hist G .order r ks) P Q, p34_202 (Ax := Hist G .order r ks) P Q, p34_203 (Ax := Hist G .order r ks) P Q, p34_21 (Ax := Hist G .order r ks) P Q R, p34_23 (Ax := Hist G .order r ks) P Q Q', p34_24 (Ax := Hist G .order r ks) P P' Q, p34_25 (Ax := Hist G .order r ks) P Q Q', p34_26 (Ax := Hist G .order r ks) P P' Q, p34_27 (Ax := Hist G .order r ks) P P' Q, p34_28 (Ax := Hist G .order r ks) P Q Q', p34_29 (Ax := Hist G .order r ks) P Q Q' R, p34_34 (Ax := Hist G .order r ks) P P' Q Q'⟩
/-- All 29, if all the types are of one order. -/
theorem star34_order_same [OB G] {n : Nat} [Ord a n] [Ord b n] [Ord c n] [Ord d n] (P P' : Rl G a b) (Q Q' : Rl G b c) (R : Rl G c d) (T : Rl G b a) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) P'] [RdC (Hist G .order r ks) Q] [RdC (Hist G .order r ks) Q'] [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) T] :
    (∀ x z (hx : G x = some a) (hz : G z = some c), type_of% (p34_1 (Ax := Hist G .order r ks) P Q hx hz)) ∧ (∀ x z (hx : G x = some a) (hz : G z = some c), type_of% (p34_11 (Ax := Hist G .order r ks) P Q hx hz)) ∧ (type_of% (p34_12 (Ax := Hist G .order r ks) P Q)) ∧
    (type_of% (p34_2 (Ax := Hist G .order r ks) P Q)) ∧ (type_of% (p34_202 (Ax := Hist G .order r ks) P Q)) ∧ (type_of% (p34_203 (Ax := Hist G .order r ks) P Q)) ∧
    (type_of% (p34_21 (Ax := Hist G .order r ks) P Q R)) ∧ (type_of% (p34_23 (Ax := Hist G .order r ks) P Q Q')) ∧ (type_of% (p34_24 (Ax := Hist G .order r ks) P P' Q)) ∧
    (type_of% (p34_25 (Ax := Hist G .order r ks) P Q Q')) ∧ (type_of% (p34_26 (Ax := Hist G .order r ks) P P' Q)) ∧ (type_of% (p34_27 (Ax := Hist G .order r ks) P P' Q)) ∧
    (type_of% (p34_28 (Ax := Hist G .order r ks) P Q Q')) ∧ (type_of% (p34_29 (Ax := Hist G .order r ks) P Q Q' R)) ∧ (type_of% (p34_3 (Ax := Hist G .order r ks) P Q)) ∧
    (type_of% (p34_301 (Ax := Hist G .order r ks) P Q)) ∧ (type_of% (p34_31 (Ax := Hist G .order r ks) P Q)) ∧ (type_of% (p34_32 (Ax := Hist G .order r ks) P Q)) ∧
    (∀ x (hx : G x = some a), type_of% (p34_33 (Ax := Hist G .order r ks) P hx)) ∧ (type_of% (p34_34 (Ax := Hist G .order r ks) P P' Q Q')) ∧ (type_of% (p34_35 (Ax := Hist G .order r ks) P Q)) ∧
    (type_of% (p34_351 (Ax := Hist G .order r ks) P Q)) ∧ (type_of% (p34_36 (Ax := Hist G .order r ks) P Q)) ∧ (type_of% (p34_361 (Ax := Hist G .order r ks) P Q R)) ∧
    (type_of% (p34_37 (Ax := Hist G .order r ks) P T)) ∧ (type_of% (p34_7 (Ax := Hist G .order r ks) P)) ∧ (type_of% (p34_701 (Ax := Hist G .order r ks) P)) ∧
    (type_of% (p34_702 (Ax := Hist G .order r ks) P)) ∧ (type_of% (p34_703 (Ax := Hist G .order r ks) P)) :=
  ⟨fun _ _ hx hz => p34_1 (Ax := Hist G .order r ks) P Q hx hz, fun _ _ hx hz => p34_11 (Ax := Hist G .order r ks) P Q hx hz, p34_12 (Ax := Hist G .order r ks) P Q, p34_2 (Ax := Hist G .order r ks) P Q, p34_202 (Ax := Hist G .order r ks) P Q, p34_203 (Ax := Hist G .order r ks) P Q, p34_21 (Ax := Hist G .order r ks) P Q R, p34_23 (Ax := Hist G .order r ks) P Q Q', p34_24 (Ax := Hist G .order r ks) P P' Q, p34_25 (Ax := Hist G .order r ks) P Q Q', p34_26 (Ax := Hist G .order r ks) P P' Q, p34_27 (Ax := Hist G .order r ks) P P' Q, p34_28 (Ax := Hist G .order r ks) P Q Q', p34_29 (Ax := Hist G .order r ks) P Q Q' R, p34_3 (Ax := Hist G .order r ks) P Q, p34_301 (Ax := Hist G .order r ks) P Q, p34_31 (Ax := Hist G .order r ks) P Q, p34_32 (Ax := Hist G .order r ks) P Q, fun _ hx => p34_33 (Ax := Hist G .order r ks) P hx, p34_34 (Ax := Hist G .order r ks) P P' Q Q', p34_35 (Ax := Hist G .order r ks) P Q, p34_351 (Ax := Hist G .order r ks) P Q, p34_36 (Ax := Hist G .order r ks) P Q, p34_361 (Ax := Hist G .order r ks) P Q R, p34_37 (Ax := Hist G .order r ks) P T, p34_7 (Ax := Hist G .order r ks) P, p34_701 (Ax := Hist G .order r ks) P, p34_702 (Ax := Hist G .order r ks) P, p34_703 (Ax := Hist G .order r ks) P⟩
/-- The 21 about relations between terms of one type, on no condition on orders. -/
theorem star34_orderC [OB G] (P Q : Rl G a a) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q] :
    (type_of% (p34_302 (Ax := Hist G .order r ks) P Q)) ∧ (type_of% (p34_38 (Ax := Hist G .order r ks) P Q)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p34_5 (Ax := Hist G .order r ks) P hx hy)) ∧
    (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p34_51 (Ax := Hist G .order r ks) P hx hy)) ∧ (type_of% (p34_52 (Ax := Hist G .order r ks) P)) ∧ (type_of% (p34_53 (Ax := Hist G .order r ks) P)) ∧
    (type_of% (p34_531 (Ax := Hist G .order r ks) P)) ∧ (∀ x (hx : G x = some a), type_of% (p34_54 (Ax := Hist G .order r ks) P hx)) ∧ (type_of% (p34_55 (Ax := Hist G .order r ks) P Q)) ∧
    (type_of% (p34_56 (Ax := Hist G .order r ks) P)) ∧ (type_of% (p34_6 (Ax := Hist G .order r ks) P Q)) ∧ (type_of% (p34_62 (Ax := Hist G .order r ks) P Q)) ∧
    (type_of% (p34_63 (Ax := Hist G .order r ks) P)) ∧ (type_of% (p34_73 (Ax := Hist G .order r ks) P Q)) ∧ (type_of% (p34_8 (Ax := Hist G .order r ks) P)) ∧
    (type_of% (p34_81 (Ax := Hist G .order r ks) P)) ∧ (∀ x (hx : G x = some a), type_of% (p34_82 (Ax := Hist G .order r ks) P hx)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p34_83 (Ax := Hist G .order r ks) P hx hy)) ∧
    (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p34_84 (Ax := Hist G .order r ks) P hx hy)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p34_841 (Ax := Hist G .order r ks) P hx hy)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p34_85 (Ax := Hist G .order r ks) P hx hy)) :=
  ⟨p34_302 (Ax := Hist G .order r ks) P Q, p34_38 (Ax := Hist G .order r ks) P Q, fun _ _ hx hy => p34_5 (Ax := Hist G .order r ks) P hx hy, fun _ _ hx hy => p34_51 (Ax := Hist G .order r ks) P hx hy, p34_52 (Ax := Hist G .order r ks) P, p34_53 (Ax := Hist G .order r ks) P, p34_531 (Ax := Hist G .order r ks) P, fun _ hx => p34_54 (Ax := Hist G .order r ks) P hx, p34_55 (Ax := Hist G .order r ks) P Q, p34_56 (Ax := Hist G .order r ks) P, p34_6 (Ax := Hist G .order r ks) P Q, p34_62 (Ax := Hist G .order r ks) P Q, p34_63 (Ax := Hist G .order r ks) P, p34_73 (Ax := Hist G .order r ks) P Q, p34_8 (Ax := Hist G .order r ks) P, p34_81 (Ax := Hist G .order r ks) P, fun _ hx => p34_82 (Ax := Hist G .order r ks) P hx, fun _ _ hx hy => p34_83 (Ax := Hist G .order r ks) P hx hy, fun _ _ hx hy => p34_84 (Ax := Hist G .order r ks) P hx hy, fun _ _ hx hy => p34_841 (Ax := Hist G .order r ks) P hx hy, fun _ _ hx hy => p34_85 (Ax := Hist G .order r ks) P hx hy⟩
/-- ·4 ·41, if x and y are of one order and z of no higher; and ·42. -/
theorem star34_orderE [B : OB G] (e : order b = order a) (e' : order c ≤ order b) (P : Rl G a b) (Q : Rl G b c) (S : Rl G a c) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) Q] [RdC (Hist G .order r ks) S] :
    haveI : Mid a b c := ⟨by omega⟩
    (∀ x y z, G x = some a → G y = some b → G z = some c → Pr G (Hist G .order r ks) (elim (eqR x P y) ⋏ elim (eqR y Q z) ⊃ᶠ elim (eqR x (P.prod Q) z))) ∧
    (∀ z, G z = some c → Pr G (Hist G .order r ks) (elim (EDs2 P Q z) ⊃ᶠ elim (dd41 P Q z))) ∧ Pr G (Hist G .order r ks) (elim (allDD2 S P Q) ⊃ᶠ S ≐ P.prod Q) := by
  haveI : Mid a b c := ⟨by omega⟩
  have pa : Predicative a := Prd.pr; have pb : Predicative b := Prd.pr; have pc : Predicative c := Prd.pr
  have sa : HSymm G _ a := order_symm (r := r) (ks := ks) B.wf B.rich pa; have sb : HSymm G _ b := order_symm (r := r) (ks := ks) B.wf B.rich pb
  have up : ∀ {t : RTy} {p : RF}, HSubs G (Hist G .strict r ks) t p → HSubs G (Hist G .order r ks) t p := fun h _ _ hx hy => (h hx hy).mono fun _ k => .ax (hist_strict_order k)
  have sP' := subs2_strict (r := r) (ks := ks) B.wf B.rich pa pb e P
  have sP : Subs2 (Hist G .order r ks) P := ⟨fun w hw => up (sP'.1 w hw), fun w hw => up (sP'.2 w hw)⟩
  have sQ : ∀ z, G z = some c → HSubs G (Hist G .order r ks) b (Q.yat z) := fun z hz => up (subs_x_strict B.wf B.rich pb pc e' Q hz)
  have sS : ∀ z, G z = some c → HSubs G (Hist G .order r ks) a (S.yat z) := fun z hz => up (subs_x_strict B.wf B.rich pa pc (by omega) S hz)
  exact ⟨fun x y z hx hy hz => p34_4 P Q sa sb sP sQ hx hy hz, fun z hz => p34_41 P Q sa sb sP sQ hz, p34_42 P Q S sa sb sP sQ sS⟩
end In

/-! ## 4. Where ∗12·11 cannot be spared -/

/-- **∗34·702 ·703 have instances that need ∗12·11.** w is x̂ŷ y!(x,y), for a function name y of order 2 or more, of two individuals. Whatever the comprehension, and with ∗12·1 if it is
    wanted, neither C‘(w | w̆) = D‘w nor C‘(w̆ | w) = ᗡ‘w is derivable: each says that there is D‘w or ᗡ‘w. -/
theorem star34_not_free (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} (l : ∀ i ∈ ks, i ≤ 1) {y n : Nat} (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) :
    haveI : OB G := ⟨hG, rich⟩
    let H := Hist G .order r ks
    let w : Rl G .ind .ind := rlAt G hy
    let N : RF → Prop := fun u => ¬ HTrace G (Hist G c r ks) u
    N (IotaEq id (A1 .ind) (uC H (w.prod w.cnv)) (uD H w)) ∧ N (IotaEq id (A1 .ind) (uC H (w.cnv.prod w)) (uI H w)) := by
  haveI : OB G := ⟨hG, rich⟩
  intro H w N
  have up : ∀ {u}, HTrace G (Hist G c r ks) u → Pr G H u := fun d => qtrace_predicative.mpr <| d.mono fun w h => by
    rcases h with h | h
    · cases c with
      | off => exact h.elim
      | strict => exact .ax (.inl (hmat_order h))
      | order => exact .ax (.inl h)
    · exact .ax (.inr h)
  have no : ¬ RedAt G H (A2 .ind .ind) w.f := fun d => arity_survives (k := 1) hG rich l hy hn ((red_lett (A2 .ind .ind) y).mp d)
  have no' : ¬ Pr G H (hasPhi w) := fun d => no (red_of_phi w d)
  let D := mD (G := G) (Ax := H) (a := .ind) (b := .ind); let I := mI (G := G) (Ax := H) (a := .ind) (b := .ind); let C := mC (G := G) (Ax := H) (a := .ind)
  exact ⟨fun d => no' (.mp (up d) (eqR_needs D w (ty_dV C (w.prod w.cnv)))), fun d => no' (.mp (up d) (eqR_needs I w (ty_dV C (w.cnv.prod w))))⟩

/-! ## 5. Discharged by definition -/

section Discharged
variable [PrA (A2 a b)] [PrA (A2 b c)] (R : Rl G a b) (S : Rl G b c)
/-- ∗34·01 at ·1: "x(R | S)z" is x[x̂ẑ{(∃y) . xRy . ySz}]z; -/
theorem dis34_01 : ∊(R.prod S) = inC (A2 a c) (.ex b (lift1 ∊R ⋏ exch ∊S)) := rfl
/-- ∗34·02 ·03 at ·5 ·51, ∗34·22 at ·29 ·361 ·52; -/
theorem dis34_02 [PrA (A2 c c)] (T : Rl G c c) : T.sq = T.prod T ∧ T.cu = (T.prod T).prod T := ⟨rfl, rfl⟩
/-- ∗30·01 with ∗21·072: "Cnv‘(R | S) = …", the scope being the smallest. -/
theorem dis34_2 [PrA (A2 a c)] [PrA (A2 c a)] (h : RF) : CnvD (R.prod S) h = Iota (A2 c a) (cnvV (R.prod S)) h := rfl
end Discharged
end M3

#print axioms M3.prod11_red
#print axioms M3.s_facL
#print axioms M3.s_facR
#print axioms M3.prod_carryL
#print axioms M3.prod_carryR
#print axioms M3.ord_lift1
#print axioms M3.ord_exch3
#print axioms M3.prod11_order
#print axioms M3.star34_red
#print axioms M3.star34_redC
#print axioms M3.star34_redE
#print axioms M3.star34_order
#print axioms M3.star34_order_same
#print axioms M3.star34_orderC
#print axioms M3.star34_orderE
#print axioms M3.star34_not_free
#print axioms M3.dis34_01
#print axioms M3.dis34_02
#print axioms M3.dis34_2
