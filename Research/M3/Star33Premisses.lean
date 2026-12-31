import Research.M3.Star33
import Research.M3.Star32Premisses
/-
What ∗33 rests on. Experimental, AI-drafted, provisional. Codex's review of 30 December 2026 read this file and the records of ∗33, without running Lean; nothing here is independently verified.

  §1  ∗12·1 and ∗12·11 at the functions of the definitions. "α = x̂{(∃y) . xRy}" is of too high an order for comprehension by order, because "=" is ∗13·01, but it is
      equivalent to an expression of a lower order without "=". So comprehension by order gives D, ᗡ, C and F, whatever the orders of x and y. It gives the class
      x̂{(∃y) . xRy} for an R that has a predicative function, if y is of no higher order than x; ŷ{(∃x) . xRy}, if x is of no higher order than y; and the class C‘R always
  §2  the propositions with these premisses put in
  §3  what cannot be spared: ∗12·11 at R for ·11 ·111 ·112 ·12 ·121 ·122 ·16 ·2 ·21 ·22 ·27 ·271 ·272 ·4 ·41 ·42; and for ·1 ·101 ·102 if ∗12·1 is given
  §4  the citations of ∗33 that are discharged by definition

Not settled: whether strict comprehension gives any of ∗33; whether comprehension by order gives ·45 ·46 ·6 ·61 ·62; whether the propositions not named in §3 need ∗12·11 at
their letters; whether the conditions on orders can be spared.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. ∗12·1 and ∗12·11 at the definitions -/

/-- α!x .≡ₓ. (∃y) . xRy, as a function of α and R. -/
def domL (a b : RTy) (p : RF) : RF := allN (A1 a) (.iff (.atom (app (bound 2) (bound 0))) (.ex b p))
section Low
variable [P0 : PrA (A2 a b)] [Pc : PrA (A2 c d)] [Pa : PrA (A1 a)] (W : Mk G Ax a b c d)
theorem ty_domL : TY G (pushN (Zs a c d) rnil) (domL a b W.p) := by
  have t : TY G (rpush a (rpush (cl (A2 c d)) (rpush (cl (A1 a)) rnil))) (.atom (app (bound 2) (bound 0))) := ⟨_, .ap (.idx (a := cl (A1 a)) rfl) (.idx rfl)⟩
  have t' : TY G (rpush a (rpush (cl (A2 c d)) (rpush (cl (A1 a)) rnil))) (.ex b W.p) := ⟨P0.pa.2.1, q_more1 W.ty _⟩
  exact ⟨Pa.pa.1, ⟨t, t'⟩, t', t⟩
omit Pa in
theorem domL_two {g h : Nat} (hh : G h = some (cl (A2 c d))) : rat2 g h (domL a b W.p) = Coex (A1 a) (lett (A1 a) g) (W.K (Kls.var (A2 c d) h hh)).f := by
  show rapply (openA (free h)) (rapply (under (openA (free g))) (allN _ _)) = _
  rw [apply_allN, apply_allN]
  have e : rapply (undN 2 (under (openA (free g)))) W.p = W.p := q_fix (fun _ => rfl) (fun j c e => by match j, e with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | _+3, e => cases e) W.ty
  show allN _ (.iff (.atom _) (.ex b (rapply (undN 2 (openA (free h))) (rapply (undN 2 (under (openA (free g)))) W.p)))) = _
  rw [e, W.op hh]; rfl
theorem domL_eq [Ea : Cal G Ax (A1 a)] : Pr G Ax (allN (Zs a c d) (.iff (domL a b W.p) (domF a b W.p))) := by
  refine gen0 Ea.rich (cl_pred Pa.pa) (u := .all (cl (A2 c d)) (.iff (domL a b W.p) (domF a b W.p))) fun g hg => gen0 Ea.rich (cl_pred Pc.pa) (u := rapply (under (openA (free g))) (.iff (domL a b W.p) (domF a b W.p))) fun h hh => ?_
  show Pr G Ax (.iff (rat2 g h (domL a b W.p)) (rat h (rapply (under (openA (free g))) (domF a b W.p))))
  rw [domL_two W hh, open_domF, open_domF2 W hh]
  exact ident_K (lawful_id G Ax Pa.pa) (W.K _).ty hg
end Low

/-! What gives the premisses. -/
section In
variable (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {m : CompMode} {r : RedMode} {ks : List Nat}
theorem d11_red (k2 : 2 ∈ ks) [PrA (A2 a b)] [Pc : PrA (A2 c d)] [Pa : PrA (A1 a)] (W : Mk G (Hist G m .expressions ks) a b c d) : D11 W :=
  ⟨red_expressions (as := Zs a c d) (pa2 (cl_pred Pa.pa) (cl_pred Pc.pa)) (ty_domF W) k2⟩
theorem d1_red (k : 1 ∈ ks) [P0 : PrA (A2 a b)] [PrA (A2 c d)] (W : Mk G (Hist G m .expressions ks) a b c d) : D1 W :=
  ⟨fun R _ => ⟨red_expressions (as := A1 a) (pa1 P0.pa.1) (W.K R).ty k⟩⟩
theorem df11_red (k2 : 2 ∈ ks) [P0 : PrA (A2 a a)] [Cal G (Hist G m .expressions ks) (A2 a a)] : DF11 G (Hist G m .expressions ks) a :=
  ⟨red_expressions (as := A2 a (cl (A2 a a))) (pa2 P0.pa.1 (cl_pred P0.pa)) (EF G _ a).ty k2⟩
theorem dl11_red (k : 1 ∈ ks) (k2 : 2 ∈ ks) [PrA (A2 a b)] [Pc : PrA (A2 c d)] [Pa : PrA (A1 a)] [Pn : PrA (Cs c d)] (W : Mk G (Hist G m .expressions ks) a b c d) : DL11 W :=
  ⟨red_expressions (as := A2 (cl (Cs c d)) (cl (A1 a))) (pa2 (cl_pred Pn.pa) (cl_pred Pa.pa)) (ty_relF W) k2, fun α _ => red_expressions (as := Cs c d) Pn.pa (W.J α).ty k⟩
include hG rich pa in
/-- ∗13·101 at "x = the z for which zSy", from ∗12·1. -/
theorem subs_the (k : 1 ∈ ks) {p : RF} (hp : TY G (rpush a rnil) p) : HSubs G (Hist G m .expressions ks) a (isThe a p) := fun hx hy => by
  have t := qtyped_predicative.mp (q_isThe pa hp)
  exact subs_of_comp (Ax := Hist G m .expressions ks) hG rich pa (hist_closed hG _ _ _) t.1 t.2 (by rw [comp_one]; exact .ax (.inr ⟨1, k, .mk (as := .cons a .nil) rfl (pa_one pa) t.1 t.2⟩)) hx hy

end In

section OrdK
theorem ord_domL {n : Nat} {p : RF} (h1 : order a + 1 ≤ n) (h2 : order b + 1 ≤ n) (h3 : order (cl (A1 a)) ≤ n) (h : ordF G (pushN (A2 a b) (rpush (cl (A2 c d)) (rpush (cl (A1 a)) rnil))) p ≤ n) :
    ordF G (pushN (Zs a c d) rnil) (domL a b p) ≤ n := by
  refine Nat.max_le.mpr ⟨h1, ord_iff ?_ (Nat.max_le.mpr ⟨h2, h⟩)⟩
  exact Nat.max_le.mpr ⟨h3, Nat.le_of_succ_le h1⟩
theorem ord_exch {n : Nat} {B : RCtx} {p : RF} (h : ordF G (rpush b (rpush a B)) p ≤ n) : ordF G (rpush a (rpush b B)) (exch p) ≤ n :=
  ord_apply (fun _ hz => hz) (fun i hi => by match i, hi with | 0, hi => exact hi | 1, hi => exact hi | _+2, hi => exact hi) h
end OrdK

section In
variable (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {r : RedMode} {ks : List Nat}
theorem d11_order_of [P0 : PrA (A2 a b)] [Pc : PrA (A2 c d)] [Pa : PrA (A1 a)] [Cal G (Hist G .order r ks) (A1 a)] [Py : PrA (Zs a c d)] [Cal G (Hist G .order r ks) (Zs a c d)] (W : Mk G (Hist G .order r ks) a b c d)
    (h2 : order b ≤ order (cl (A2 c d))) (h : ordF G (pushN (A2 a b) (rpush (cl (A2 c d)) (rpush (cl (A1 a)) rnil))) W.p ≤ maxOrder (Zs a c d) + 1) : D11 W := by
  have t := ty_domL W; have t' := qtyped_predicative.mp t
  have e1 : order (cl (A1 a)) = max (order a) 0 + 1 := rfl
  have e2 : maxOrder (Zs a c d) = max (order (cl (A1 a))) (max (order (cl (A2 c d))) 0) := rfl
  exact ⟨red_ext t (ty_domF W) (.ax (.inl (.mk ⟨⟨predicativeA_wf _ Py.pa, Nat.lt_succ_self _⟩, t'.1, ord_domL (by omega) (by omega) (by omega) h⟩ Py.pa t'.2))) (domL_eq W)⟩
include hG rich in
/-- **∗33·01 ·02**: comprehension by order gives D and ᗡ, whatever the orders of x and y. -/
theorem d11_order : letI := prA2 pa pb; letI := prA2 pb pa; letI := prA1 pa; letI := prA1 pb; haveI := cal_2_order hG rich pa pb (r := r) (ks := ks)
    D11 (mD (G := G) (Ax := Hist G .order r ks) (a := a) (b := b)) ∧ D11 (mI (G := G) (Ax := Hist G .order r ks) (a := a) (b := b)) := by
  letI P0 := prA2 pa pb; letI P1 := prA2 pb pa; letI Pa := prA1 pa; letI Pb := prA1 pb
  letI Py : PrA (Zs a a b) := prA2 (cl_pred Pa.pa) (cl_pred P0.pa); letI Pz : PrA (Zs b a b) := prA2 (cl_pred Pb.pa) (cl_pred P0.pa)
  haveI := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI := cal_1_order hG rich pa (r := r) (ks := ks); haveI := cal_1_order hG rich pb (r := r) (ks := ks)
  haveI := cal_2_order hG rich (cl_pred Pa.pa) (cl_pred P0.pa) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pb.pa) (cl_pred P0.pa) (r := r) (ks := ks)
  have e : order (cl (A2 a b)) = max (order a) (max (order b) 0) + 1 := rfl
  have o : ∀ e' : RTy, order (cl (A2 a b)) ≤ maxOrder (Zs e' a b) := fun e' => Nat.le_trans (Nat.le_max_left _ 0) (Nat.le_max_right _ _)
  have oa := o a; have ob := o b
  exact ⟨d11_order_of _ (by omega) (ord_in (by omega) (by omega) (by omega)), d11_order_of _ (by omega) (ord_exch (ord_in (by omega) (by omega) (by omega)))⟩
include hG rich in
/-- **∗33·03**, and C. -/
theorem d11_orderC : letI := prA2 pa pa; letI := prA1 pa; haveI := cal_2_order hG rich pa pa (r := r) (ks := ks); D11 (mC (G := G) (Ax := Hist G .order r ks) (a := a)) := by
  letI P0 := prA2 pa pa; letI Pa := prA1 pa; letI Py : PrA (Zs a a a) := prA2 (cl_pred Pa.pa) (cl_pred P0.pa)
  haveI := cal_2_order hG rich pa pa (r := r) (ks := ks); haveI := cal_1_order hG rich pa (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pa.pa) (cl_pred P0.pa) (r := r) (ks := ks)
  have e : order (cl (A2 a a)) = max (order a) (max (order a) 0) + 1 := rfl
  have o : order (cl (A2 a a)) ≤ maxOrder (Zs a a a) := Nat.le_trans (Nat.le_max_left _ 0) (Nat.le_max_right _ _)
  exact d11_order_of _ (by omega) (Nat.max_le.mpr ⟨ord_in (by omega) (by omega) (by omega), ord_exch (ord_in (by omega) (by omega) (by omega))⟩)

/-- ∗10·281 under a further variable. -/
theorem ex_carry [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Ea : Cal G Ax (A1 a)] {p q : RF} (p1 : TY G (pushN (A2 a b) rnil) p) (p2 : TY G (pushN (A2 a b) rnil) q) :
    Pr G Ax (allN (A2 a b) (p ≡ᶠ q) ⊃ᶠ allN (A1 a) (.ex b p ≡ᶠ .ex b q)) := by
  refine genC Ea.rich P0.pa.1 (allN_q P0.pa (p := p ≡ᶠ q) (tyI p1 p2)) (u := .ex b p ≡ᶠ .ex b q) (tyI (as := A1 a) (tyE p1) (tyE p2)) fun x hx => ?_
  have q1 := q_at (B := rnil) p1 hx; have q2 := q_at (B := rnil) p2 hx
  have o1 : OK G (allN (A1 b) (atx x p ≡ᶠ atx x q)) := allN_q Pb.pa (tyI (as := A1 b) q1 q2)
  exact s_impT Ea.cc (inst1 (tyI p1 p2) hx) (ex_iffC Ea.rich Ea.cc P0.pa.2.1 o1 (u := atx x p) (w := atx x q) q1 q2 fun y hy =>
    QTrace.inst (Ax := Ax) hy (u := atx x p ≡ᶠ atx x q) (tyI (as := A1 b) q1 q2) P0.pa.2.1)
/-- ∗12·1 at "(∃y) . xRy" for every R, from ∗12·1 at the same with g! for R, g being a predicative function: `L g` is that function of x and y, without "∊". -/
theorem d1_of [P0 : PrA (A2 a b)] [Pc : PrA (A2 c d)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Ea : Cal G Ax (A1 a)] [Ec : Cal G Ax (A2 c d)] (W : Mk G Ax a b c d) (L : Nat → RF)
    (tL : ∀ g, G g = some (cl (A2 c d)) → TY G (pushN (A2 a b) rnil) (L g)) (rL : ∀ g, G g = some (cl (A2 c d)) → RedAt G Ax (A1 a) (.ex b (L g)))
    (eL : ∀ g (R : Rl G c d) [RdC Ax R], G g = some (cl (A2 c d)) → Pr G Ax (Coex (A2 c d) (lett (A2 c d) g) R.f ⊃ᶠ allN (A2 a b) (L g ≡ᶠ (W.obj R).f))) : D1 W :=
  ⟨fun R i => ⟨red_from (fun g => .ex b (L g)) R.ty (W.K R).ty (fun g hg => tyE (tL g hg)) i.red rL fun g hg => s_impT Ea.cc (eL g R hg) (ex_carry (tL g hg) (W.obj R).ty)⟩⟩
theorem lett_carry [Pc : PrA (A2 c d)] [Ec : Cal G Ax (A2 c d)] {g : Nat} (hg : G g = some (cl (A2 c d))) (R : Rl G c d) [RdC Ax R] : Pr G Ax (Coex (A2 c d) (lett (A2 c d) g) R.f ⊃ᶠ allN (A2 c d) (lett (A2 c d) g ≡ᶠ ∊R)) :=
  lnI (p := lett (A2 c d) g ≡ᶠ R.f) (fc (f20_3 R) f0) (tyI (q_lett hg) R.ty) (tyI (q_lett hg) (tyM R)) (by tauto5)
theorem lett_carry' [Pc : PrA (A2 c d)] [PrA (A2 d c)] [Ec : Cal G Ax (A2 c d)] {g : Nat} (hg : G g = some (cl (A2 c d))) (R : Rl G c d) [RdC Ax R] : Pr G Ax (Coex (A2 c d) (lett (A2 c d) g) R.f ⊃ᶠ allN (A2 d c) (exch (lett (A2 c d) g) ≡ᶠ exch ∊R)) :=
  s_impT Ec.cc (lett_carry hg R) (s_iff1 Ec.cc (c11_2 (p := lett (A2 c d) g ≡ᶠ ∊R) (tyI (q_lett hg) (tyM R))))
theorem ord_lett2 {g n : Nat} (hg : G g = some (cl (A2 a b))) (h1 : order a + 1 ≤ n) (h2 : order b + 1 ≤ n) : ordF G (pushN (A2 a b) rnil) (lett (A2 a b) g) ≤ n := by
  have hg' : look G g = max (order a) (max (order b) 0) + 1 := by simp only [look, hg]; rfl
  show max (max (look G g) (order a)) (order b) ≤ n
  omega
theorem red_exL [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] {p : RF} (hp : TY G (pushN (A2 a b) rnil) p) (e : order b ≤ order a) (h : ordF G (pushN (A2 a b) rnil) p ≤ order a + 1) : RedAt G (Hist G .order r ks) (A1 a) (.ex b p) := by
  have t := qtyped_predicative.mp (tyE hp)
  exact .ax (.inl (.mk ⟨⟨predicativeA_wf _ Pa.pa, Nat.lt_succ_self _⟩, t.1, Nat.max_le.mpr ⟨by show order b + 1 ≤ max (order a) 0 + 1; omega, by show _ ≤ max (order a) 0 + 1; exact Nat.le_trans h (by omega)⟩⟩ Pa.pa t.2))
include hG rich in
/-- **∗33·11**: comprehension by order gives x̂{(∃y) . xRy}, if y is of no higher order than x, and R has a predicative function. -/
theorem d1_orderD (e : order b ≤ order a) : letI := prA2 pa pb; haveI := cal_2_order hG rich pa pb (r := r) (ks := ks); D1 (mD (G := G) (Ax := Hist G .order r ks) (a := a) (b := b)) := by
  letI P0 := prA2 pa pb; letI Pa := prA1 pa; letI Pb := prA1 pb; haveI := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI := cal_1_order hG rich pa (r := r) (ks := ks)
  exact d1_of _ (fun g => lett (A2 a b) g) (fun g hg => q_lett hg) (fun g hg => red_exL (q_lett hg) e (ord_lett2 hg (by omega) (by omega))) fun g R _ hg => lett_carry hg R
include hG rich in
/-- **∗33·111**: ŷ{(∃x) . xRy}, if x is of no higher order than y. -/
theorem d1_orderI (e : order a ≤ order b) : letI := prA2 pa pb; letI := prA2 pb pa; haveI := cal_2_order hG rich pa pb (r := r) (ks := ks); D1 (mI (G := G) (Ax := Hist G .order r ks) (a := a) (b := b)) := by
  letI P0 := prA2 pa pb; letI P1 := prA2 pb pa; letI Pa := prA1 pa; letI Pb := prA1 pb; haveI := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI := cal_1_order hG rich pb (r := r) (ks := ks)
  exact d1_of _ (fun g => exch (lett (A2 a b) g)) (fun g hg => q_swap (q_lett hg)) (fun g hg => red_exL (q_swap (q_lett hg)) e (ord_exch (ord_lett2 hg (by omega) (by omega)))) fun g R _ hg => lett_carry' hg R
include hG rich in
/-- **∗33·112**: x̂{(∃y) : xRy .∨. yRx}. -/
theorem d1_orderC : letI := prA2 pa pa; haveI := cal_2_order hG rich pa pa (r := r) (ks := ks); D1 (mC (G := G) (Ax := Hist G .order r ks) (a := a)) := by
  letI P0 := prA2 pa pa; letI Pa := prA1 pa; haveI E := cal_2_order hG rich pa pa (r := r) (ks := ks); haveI := cal_1_order hG rich pa (r := r) (ks := ks)
  refine d1_of _ (fun g => lett (A2 a a) g ⋎ exch (lett (A2 a a) g)) (fun g hg => ⟨q_lett hg, q_swap (q_lett hg)⟩) (fun g hg => red_exL (p := lett (A2 a a) g ⋎ exch (lett (A2 a a) g)) ⟨q_lett hg, q_swap (q_lett hg)⟩ (Nat.le_refl _)
    (Nat.max_le.mpr ⟨ord_lett2 hg (by omega) (by omega), ord_exch (ord_lett2 hg (by omega) (by omega))⟩)) fun g R _ hg => ?_
  have t := q_lett (G := G) (as := A2 a a) hg; have t' := q_swap t; have u := tyM R; have u' := R.cnv.ty
  have k := lines_two (Ax := Hist G .order r ks) E.rich E.cc P0.pa f0 (p := lett (A2 a a) g ≡ᶠ ∊R) (q := exch (lett (A2 a a) g) ≡ᶠ exch ∊R) (r := lett (A2 a a) g ⋎ exch (lett (A2 a a) g) ≡ᶠ ∊R ⋎ exch ∊R) (tyI t u) (tyI t' u') (tyI (as := A2 a a) ⟨t, t'⟩ ⟨u, u'⟩) (by
    intro v h h1 h2; simp only [↓pv_iff, ↓pv_disj] at *; exact or_congr h1 h2)
  show Pr G _ (_ ⊃ᶠ allN (A2 a a) (lett (A2 a a) g ⋎ exch (lett (A2 a a) g) ≡ᶠ ∊R ⋎ exch ∊R))
  have k1 := lett_carry (Ax := Hist G .order r ks) hg R; have k2 := lett_carry' (Ax := Hist G .order r ks) hg R
  have o := (pr_ok E.cc k1).1; have o2 := pr_ok E.cc k; have a1 := pr_ok E.cc k1; have a2 := pr_ok E.cc k2
  exact lin1 E.cc k1 fun _ => lin1 E.cc k2 fun _ => lin1 E.cc k fun _ => lin0 ⟨o2, a2, a1, o, o2.2⟩ (by prop)
include hG rich in
/-- **∗33·04**: F. -/
theorem df11_order : letI := prA2 pa pa; haveI := cal_2_order hG rich pa pa (r := r) (ks := ks); DF11 G (Hist G .order r ks) a := by
  letI P0 := prA2 pa pa; haveI := cal_2_order hG rich pa pa (r := r) (ks := ks)
  have pf := pa2 pa (cl_pred P0.pa)
  have t := qtyped_predicative.mp (EF G (Hist G .order r ks) a).ty
  have e : order (cl (A2 a a)) = max (order a) (max (order a) 0) + 1 := rfl
  have o : order (cl (A2 a a)) ≤ maxOrder (A2 a (cl (A2 a a))) := Nat.le_trans (Nat.le_max_left _ 0) (Nat.le_max_right _ _)
  exact ⟨.ax (.inl (.mk ⟨⟨predicativeA_wf _ pf, Nat.lt_succ_self _⟩, t.1, ord_exch (Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨ord_in (B := rnil) (by omega) (by omega) (by omega), ord_exch (ord_in (B := rnil) (by omega) (by omega) (by omega))⟩⟩)⟩ pf t.2))⟩
end In

/-! ## 2. The propositions with these premisses put in

The statements are those of `Star33`: `type_of% p` is what p proves. -/

section In
variable (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {m : CompMode} {r : RedMode} {ks : List Nat}
include hG rich in
/-- **From ∗12·1 and ∗12·11**: the 39 of ∗33 about D and ᗡ, for any letters and any orders. -/
theorem star33_red (k : 1 ∈ ks) (k2 : 2 ∈ ks) (R S : Rl G a b) (α : Kls G (A1 a)) (β : Kls G (A1 b)) :
    letI P0 := prA2 pa pb; letI P1 := prA2 pb pa; letI Pa := prA1 pa; letI Pb := prA1 pb; letI : PrA (Xs a b) := prA2 (cl_pred (pa1 pa)) pb; letI : PrA (Xs b a) := prA2 (cl_pred (pa1 pb)) pa
    letI : PrA (Zs a a b) := prA2 (cl_pred Pa.pa) (cl_pred P0.pa); letI : PrA (Zs b a b) := prA2 (cl_pred Pb.pa) (cl_pred P0.pa); letI : PrA (Zs a b a) := prA2 (cl_pred Pa.pa) (cl_pred P1.pa); letI : PrA (Zs b b a) := prA2 (cl_pred Pb.pa) (cl_pred P1.pa)
    letI Pn : PrA (Cs a b) := prA1 (cl_pred P0.pa); letI : PrA (A2 (cl (Cs a b)) (cl (A1 a))) := prA2 (cl_pred Pn.pa) (cl_pred Pa.pa); letI : PrA (A2 (cl (Cs a b)) (cl (A1 b))) := prA2 (cl_pred Pn.pa) (cl_pred Pb.pa)
    haveI := cal_2 hG rich pa pb (c := m) k k2; haveI := cal_2 hG rich pb pa (c := m) k k2; haveI := cal_1 hG rich pa (c := m) k; haveI := cal_1 hG rich pb (c := m) k
    haveI := cal_2 hG rich (cl_pred (pa1 pa)) pb (c := m) k k2; haveI := cal_2 hG rich (cl_pred (pa1 pb)) pa (c := m) k k2
    haveI := cal_2 hG rich (cl_pred Pa.pa) (cl_pred P0.pa) (c := m) k k2; haveI := cal_2 hG rich (cl_pred Pb.pa) (cl_pred P0.pa) (c := m) k k2; haveI := cal_2 hG rich (cl_pred Pa.pa) (cl_pred P1.pa) (c := m) k k2; haveI := cal_2 hG rich (cl_pred Pb.pa) (cl_pred P1.pa) (c := m) k k2
    haveI := cal_1 hG rich (cl_pred P0.pa) (c := m) k; haveI := cal_2 hG rich (cl_pred Pn.pa) (cl_pred Pa.pa) (c := m) k k2; haveI := cal_2 hG rich (cl_pred Pn.pa) (cl_pred Pb.pa) (c := m) k k2
    haveI := (cnv11_red (G := G) (c := m) pa pb k2).toConv11; haveI := (cnv11_red (G := G) (c := m) pb pa k2).toConv11
    haveI := arr11_red (G := G) (m := m) pa pb k k2; haveI := arr11_red (G := G) (m := m) pb pa k k2
    haveI := d11_red k2 (mD (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := b)); haveI := d11_red k2 (mI (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := b))
    haveI := d11_red k2 (mD (G := G) (Ax := Hist G m .expressions ks) (a := b) (b := a)); haveI := d11_red k2 (mI (G := G) (Ax := Hist G m .expressions ks) (a := b) (b := a))
    haveI := d1_red k (mD (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := b)); haveI := d1_red k (mI (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := b))
    haveI := d1_red k (mD (G := G) (Ax := Hist G m .expressions ks) (a := b) (b := a)); haveI := d1_red k (mI (G := G) (Ax := Hist G m .expressions ks) (a := b) (b := a))
    haveI := dl11_red k k2 (mD (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := b)); haveI := dl11_red k k2 (mI (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := b))
    haveI := rdc_2 hG rich pa pb (c := m) k k2 R; haveI := rdc_2 hG rich pa pb (c := m) k k2 S; haveI := rdc_1 hG rich pa (c := m) k α; haveI := rdc_1 hG rich pb (c := m) k β
    let H := Hist G m .expressions ks
    (type_of% (p33_1 (Ax := H) R α)) ∧ (type_of% (p33_101 (Ax := H) R β)) ∧ (type_of% (p33_11 (Ax := H) R)) ∧ (type_of% (p33_111 (Ax := H) R)) ∧
    (type_of% (p33_12 (Ax := H) R)) ∧ (type_of% (p33_121 (Ax := H) R)) ∧ (type_of% (p33_123 (Ax := H) R α)) ∧ (type_of% (p33_124 (Ax := H) R β)) ∧
    (∀ x (hx : G x = some a), type_of% (p33_13 (Ax := H) R hx)) ∧ (∀ y (hy : G y = some b), type_of% (p33_131 (Ax := H) R hy)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some b), type_of% (p33_14 (Ax := H) R hx hy)) ∧ (∀ y (hy : G y = some b), type_of% (p33_15 (Ax := H) R hy)) ∧
    (∀ x (hx : G x = some a), type_of% (p33_151 (Ax := H) R hx)) ∧ (type_of% (p33_2 (Ax := H) R)) ∧ (type_of% (p33_21 (Ax := H) R)) ∧ (type_of% (p33_25 (Ax := H) R S)) ∧
    (type_of% (p33_251 (Ax := H) R S)) ∧ (type_of% (p33_26 (Ax := H) R S)) ∧ (type_of% (p33_261 (Ax := H) R S)) ∧ (type_of% (p33_263 (Ax := H) R S)) ∧
    (type_of% (p33_264 (Ax := H) R S)) ∧ (type_of% (p33_3 (Ax := H) R α)) ∧ (type_of% (p33_31 (Ax := H) R β)) ∧ (type_of% (p33_32 (Ax := H) R S)) ∧
    (type_of% (p33_33 (Ax := H) R S)) ∧ (type_of% (p33_35 (Ax := H) R α)) ∧ (type_of% (p33_351 (Ax := H) R β)) ∧ (type_of% (p33_4 (Ax := H) R)) ∧
    (type_of% (p33_41 (Ax := H) R)) ∧ (∀ y (hy : G y = some b), type_of% (p33_43 (Ax := H) R hy)) ∧ (type_of% (p33_431 (Ax := H) R)) ∧ (type_of% (p33_432 (Ax := H) R)) ∧
    (∀ x (hx : G x = some a), type_of% (p33_44 (Ax := H) R hx)) ∧ (type_of% (p33_47 (Ax := H) R S)) ∧ (type_of% (p33_48 (Ax := H) R S)) ∧
    (type_of% (p33_45 (Ax := H) R S (expressions_symm hG rich pa k) fun _ hy => subs_the hG rich pa k (ty_yat S hy))) ∧ (type_of% (p33_46 (Ax := H) R S (expressions_symm hG rich pb k) fun _ hx => subs_the hG rich pb k (ty_yat S.cnv hx))) ∧
    (type_of% (p33_6 (Ax := H) R α)) ∧ (type_of% (p33_61 (Ax := H) R β)) := by
  letI P0 := prA2 pa pb; letI P1 := prA2 pb pa; letI Pa := prA1 pa; letI Pb := prA1 pb; letI : PrA (Xs a b) := prA2 (cl_pred (pa1 pa)) pb; letI : PrA (Xs b a) := prA2 (cl_pred (pa1 pb)) pa
  letI : PrA (Zs a a b) := prA2 (cl_pred Pa.pa) (cl_pred P0.pa); letI : PrA (Zs b a b) := prA2 (cl_pred Pb.pa) (cl_pred P0.pa); letI : PrA (Zs a b a) := prA2 (cl_pred Pa.pa) (cl_pred P1.pa); letI : PrA (Zs b b a) := prA2 (cl_pred Pb.pa) (cl_pred P1.pa)
  letI Pn : PrA (Cs a b) := prA1 (cl_pred P0.pa); letI : PrA (A2 (cl (Cs a b)) (cl (A1 a))) := prA2 (cl_pred Pn.pa) (cl_pred Pa.pa); letI : PrA (A2 (cl (Cs a b)) (cl (A1 b))) := prA2 (cl_pred Pn.pa) (cl_pred Pb.pa)
  haveI := cal_2 hG rich pa pb (c := m) k k2; haveI := cal_2 hG rich pb pa (c := m) k k2; haveI := cal_1 hG rich pa (c := m) k; haveI := cal_1 hG rich pb (c := m) k
  haveI := cal_2 hG rich (cl_pred (pa1 pa)) pb (c := m) k k2; haveI := cal_2 hG rich (cl_pred (pa1 pb)) pa (c := m) k k2
  haveI := cal_2 hG rich (cl_pred Pa.pa) (cl_pred P0.pa) (c := m) k k2; haveI := cal_2 hG rich (cl_pred Pb.pa) (cl_pred P0.pa) (c := m) k k2; haveI := cal_2 hG rich (cl_pred Pa.pa) (cl_pred P1.pa) (c := m) k k2; haveI := cal_2 hG rich (cl_pred Pb.pa) (cl_pred P1.pa) (c := m) k k2
  haveI := cal_1 hG rich (cl_pred P0.pa) (c := m) k; haveI := cal_2 hG rich (cl_pred Pn.pa) (cl_pred Pa.pa) (c := m) k k2; haveI := cal_2 hG rich (cl_pred Pn.pa) (cl_pred Pb.pa) (c := m) k k2
  haveI := (cnv11_red (G := G) (c := m) pa pb k2).toConv11; haveI := (cnv11_red (G := G) (c := m) pb pa k2).toConv11
  haveI := arr11_red (G := G) (m := m) pa pb k k2; haveI := arr11_red (G := G) (m := m) pb pa k k2
  haveI := d11_red k2 (mD (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := b)); haveI := d11_red k2 (mI (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := b))
  haveI := d11_red k2 (mD (G := G) (Ax := Hist G m .expressions ks) (a := b) (b := a)); haveI := d11_red k2 (mI (G := G) (Ax := Hist G m .expressions ks) (a := b) (b := a))
  haveI := d1_red k (mD (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := b)); haveI := d1_red k (mI (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := b))
  haveI := d1_red k (mD (G := G) (Ax := Hist G m .expressions ks) (a := b) (b := a)); haveI := d1_red k (mI (G := G) (Ax := Hist G m .expressions ks) (a := b) (b := a))
  haveI := dl11_red k k2 (mD (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := b)); haveI := dl11_red k k2 (mI (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := b))
  haveI := rdc_2 hG rich pa pb (c := m) k k2 R; haveI := rdc_2 hG rich pa pb (c := m) k k2 S; haveI := rdc_1 hG rich pa (c := m) k α; haveI := rdc_1 hG rich pb (c := m) k β
  let H := Hist G m .expressions ks
  exact ⟨p33_1 (Ax := H) R α, p33_101 (Ax := H) R β, p33_11 (Ax := H) R, p33_111 (Ax := H) R, p33_12 (Ax := H) R, p33_121 (Ax := H) R, p33_123 (Ax := H) R α, p33_124 (Ax := H) R β, fun _ hx => p33_13 (Ax := H) R hx, fun _ hy => p33_131 (Ax := H) R hy, fun _ _ hx hy => p33_14 (Ax := H) R hx hy, fun _ hy => p33_15 (Ax := H) R hy, fun _ hx => p33_151 (Ax := H) R hx, p33_2 (Ax := H) R, p33_21 (Ax := H) R, p33_25 (Ax := H) R S, p33_251 (Ax := H) R S, p33_26 (Ax := H) R S, p33_261 (Ax := H) R S, p33_263 (Ax := H) R S, p33_264 (Ax := H) R S, p33_3 (Ax := H) R α, p33_31 (Ax := H) R β, p33_32 (Ax := H) R S, p33_33 (Ax := H) R S, p33_35 (Ax := H) R α, p33_351 (Ax := H) R β, p33_4 (Ax := H) R, p33_41 (Ax := H) R, fun _ hy => p33_43 (Ax := H) R hy, p33_431 (Ax := H) R, p33_432 (Ax := H) R, fun _ hx => p33_44 (Ax := H) R hx, p33_47 (Ax := H) R S, p33_48 (Ax := H) R S,
    p33_45 (Ax := H) R S (expressions_symm hG rich pa k) fun _ hy => subs_the hG rich pa k (ty_yat S hy), p33_46 (Ax := H) R S (expressions_symm hG rich pb k) fun _ hx => subs_the hG rich pb k (ty_yat S.cnv hx), p33_6 (Ax := H) R α, p33_61 (Ax := H) R β⟩
include hG rich in
/-- Those about C and F, and ·5 ·28 ·29 ·62. -/
theorem star33_redC (k : 1 ∈ ks) (k2 : 2 ∈ ks) (R S : Rl G a a) (γ : Kls G (A1 a)) :
    letI P0 := prA2 pa pa; letI Pa := prA1 pa; letI : PrA (Xs a a) := prA2 (cl_pred (pa1 pa)) pa; letI : PrA (Zs a a a) := prA2 (cl_pred Pa.pa) (cl_pred P0.pa); letI : PrA (A2 a (cl (A2 a a))) := prA2 pa (cl_pred P0.pa)
    letI Pn : PrA (Cs a a) := prA1 (cl_pred P0.pa); letI : PrA (A2 (cl (Cs a a)) (cl (A1 a))) := prA2 (cl_pred Pn.pa) (cl_pred Pa.pa)
    haveI := cal_2 hG rich pa pa (c := m) k k2; haveI := cal_1 hG rich pa (c := m) k; haveI := cal_2 hG rich (cl_pred (pa1 pa)) pa (c := m) k k2; haveI := cal_2 hG rich (cl_pred Pa.pa) (cl_pred P0.pa) (c := m) k k2
    haveI := cal_2 hG rich pa (cl_pred P0.pa) (c := m) k k2; haveI := cal_1 hG rich (cl_pred P0.pa) (c := m) k; haveI := cal_2 hG rich (cl_pred Pn.pa) (cl_pred Pa.pa) (c := m) k k2
    haveI := (cnv11_red (G := G) (c := m) pa pa k2).toConv11; haveI := arr11_red (G := G) (m := m) pa pa k k2; haveI := df11_red (G := G) (m := m) (a := a) k2
    haveI := d11_red k2 (mD (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := a)); haveI := d11_red k2 (mI (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := a)); haveI := d11_red k2 (mC (G := G) (Ax := Hist G m .expressions ks) (a := a))
    haveI := d1_red k (mD (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := a)); haveI := d1_red k (mI (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := a)); haveI := d1_red k (mC (G := G) (Ax := Hist G m .expressions ks) (a := a))
    haveI := dl11_red k k2 (mC (G := G) (Ax := Hist G m .expressions ks) (a := a))
    haveI := rdc_2 hG rich pa pa (c := m) k k2 R; haveI := rdc_2 hG rich pa pa (c := m) k k2 S; haveI := rdc_1 hG rich pa (c := m) k γ
    let H := Hist G m .expressions ks
    (type_of% (p33_102 (Ax := H) R γ)) ∧ (∀ x (hx : G x = some a), type_of% (p33_103 (Ax := H) R hx)) ∧ (type_of% (p33_112 (Ax := H) R)) ∧ (type_of% (p33_122 (Ax := H) R)) ∧
    (type_of% (p33_125 (Ax := H) R γ)) ∧ (∀ x (hx : G x = some a), type_of% (p33_132 (Ax := H) R hx)) ∧ (∀ x (hx : G x = some a), type_of% (p33_152 (Ax := H) R hx)) ∧ (type_of% (p33_16 (Ax := H) R)) ∧
    (type_of% (p33_161 (Ax := H) R)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p33_17 (Ax := H) R hx hy)) ∧ (type_of% (p33_18 (Ax := H) R)) ∧ (type_of% (p33_181 (Ax := H) R)) ∧
    (type_of% (p33_182 (Ax := H) R)) ∧ (type_of% (p33_22 (Ax := H) R)) ∧ (type_of% (p33_24 (Ax := H) R)) ∧ (type_of% (p33_241 (Ax := H) R)) ∧
    (type_of% (p33_252 (Ax := H) R S)) ∧ (type_of% (p33_262 (Ax := H) R S)) ∧ (type_of% (p33_265 (Ax := H) R S)) ∧ (type_of% (p33_27 (Ax := H) R)) ∧
    (type_of% (p33_271 (Ax := H) R)) ∧ (type_of% (p33_272 (Ax := H) R)) ∧ (type_of% (p33_34 (Ax := H) R S)) ∧ (type_of% (p33_352 (Ax := H) R γ)) ∧
    (type_of% (p33_42 (Ax := H) R)) ∧ (∀ x (hx : G x = some a), type_of% (p33_51 (Ax := H) R hx)) ∧ (type_of% (p33_62 (Ax := H) R γ)) ∧
    (type_of% (p33_28 (G := G) (Ax := H) (a := a))) ∧ (type_of% (p33_29 (G := G) (Ax := H) (a := a))) ∧ (type_of% (p33_5 (G := G) (Ax := H) (a := a))) := by
  letI P0 := prA2 pa pa; letI Pa := prA1 pa; letI : PrA (Xs a a) := prA2 (cl_pred (pa1 pa)) pa; letI : PrA (Zs a a a) := prA2 (cl_pred Pa.pa) (cl_pred P0.pa); letI : PrA (A2 a (cl (A2 a a))) := prA2 pa (cl_pred P0.pa)
  letI Pn : PrA (Cs a a) := prA1 (cl_pred P0.pa); letI : PrA (A2 (cl (Cs a a)) (cl (A1 a))) := prA2 (cl_pred Pn.pa) (cl_pred Pa.pa)
  haveI := cal_2 hG rich pa pa (c := m) k k2; haveI := cal_1 hG rich pa (c := m) k; haveI := cal_2 hG rich (cl_pred (pa1 pa)) pa (c := m) k k2; haveI := cal_2 hG rich (cl_pred Pa.pa) (cl_pred P0.pa) (c := m) k k2
  haveI := cal_2 hG rich pa (cl_pred P0.pa) (c := m) k k2; haveI := cal_1 hG rich (cl_pred P0.pa) (c := m) k; haveI := cal_2 hG rich (cl_pred Pn.pa) (cl_pred Pa.pa) (c := m) k k2
  haveI := (cnv11_red (G := G) (c := m) pa pa k2).toConv11; haveI := arr11_red (G := G) (m := m) pa pa k k2; haveI := df11_red (G := G) (m := m) (a := a) k2
  haveI := d11_red k2 (mD (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := a)); haveI := d11_red k2 (mI (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := a)); haveI := d11_red k2 (mC (G := G) (Ax := Hist G m .expressions ks) (a := a))
  haveI := d1_red k (mD (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := a)); haveI := d1_red k (mI (G := G) (Ax := Hist G m .expressions ks) (a := a) (b := a)); haveI := d1_red k (mC (G := G) (Ax := Hist G m .expressions ks) (a := a))
  haveI := dl11_red k k2 (mC (G := G) (Ax := Hist G m .expressions ks) (a := a))
  haveI := rdc_2 hG rich pa pa (c := m) k k2 R; haveI := rdc_2 hG rich pa pa (c := m) k k2 S; haveI := rdc_1 hG rich pa (c := m) k γ
  let H := Hist G m .expressions ks
  exact ⟨p33_102 (Ax := H) R γ, fun _ hx => p33_103 (Ax := H) R hx, p33_112 (Ax := H) R, p33_122 (Ax := H) R, p33_125 (Ax := H) R γ, fun _ hx => p33_132 (Ax := H) R hx, fun _ hx => p33_152 (Ax := H) R hx, p33_16 (Ax := H) R, p33_161 (Ax := H) R, fun _ _ hx hy => p33_17 (Ax := H) R hx hy, p33_18 (Ax := H) R, p33_181 (Ax := H) R, p33_182 (Ax := H) R, p33_22 (Ax := H) R, p33_24 (Ax := H) R, p33_241 (Ax := H) R, p33_252 (Ax := H) R S, p33_262 (Ax := H) R S, p33_265 (Ax := H) R S, p33_27 (Ax := H) R, p33_271 (Ax := H) R, p33_272 (Ax := H) R, p33_34 (Ax := H) R S, p33_352 (Ax := H) R γ, p33_42 (Ax := H) R, fun _ hx => p33_51 (Ax := H) R hx, p33_62 (Ax := H) R γ, p33_28, p33_29, p33_5⟩
include hG rich in
/-- **From comprehension by order, with no reducibility**, if x and y are of the same order and the letters R, S, α, β stand for predicative functions: 35 of those about D and ᗡ, all but ·45 ·46 ·6 ·61. -/
theorem star33_order (e : order a = order b) {f s g h : Nat} (hf : G f = some (cl (A2 a b))) (hs : G s = some (cl (A2 a b))) (hg : G g = some (cl (A1 a))) (hh : G h = some (cl (A1 b))) :
    letI P0 := prA2 pa pb; letI P1 := prA2 pb pa; letI Pa := prA1 pa; letI Pb := prA1 pb; letI : PrA (Xs a b) := prA2 (cl_pred (pa1 pa)) pb; letI : PrA (Xs b a) := prA2 (cl_pred (pa1 pb)) pa
    letI : PrA (Zs a a b) := prA2 (cl_pred Pa.pa) (cl_pred P0.pa); letI : PrA (Zs b a b) := prA2 (cl_pred Pb.pa) (cl_pred P0.pa); letI : PrA (Zs a b a) := prA2 (cl_pred Pa.pa) (cl_pred P1.pa); letI : PrA (Zs b b a) := prA2 (cl_pred Pb.pa) (cl_pred P1.pa)
    letI Pn : PrA (Cs a b) := prA1 (cl_pred P0.pa); letI : PrA (A2 (cl (Cs a b)) (cl (A1 a))) := prA2 (cl_pred Pn.pa) (cl_pred Pa.pa); letI : PrA (A2 (cl (Cs a b)) (cl (A1 b))) := prA2 (cl_pred Pn.pa) (cl_pred Pb.pa)
    haveI := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI := cal_2_order hG rich pb pa (r := r) (ks := ks); haveI := cal_1_order hG rich pa (r := r) (ks := ks); haveI := cal_1_order hG rich pb (r := r) (ks := ks)
    haveI := cal_2_order hG rich (cl_pred (pa1 pa)) pb (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred (pa1 pb)) pa (r := r) (ks := ks)
    haveI := cal_2_order hG rich (cl_pred Pa.pa) (cl_pred P0.pa) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pb.pa) (cl_pred P0.pa) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pa.pa) (cl_pred P1.pa) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pb.pa) (cl_pred P1.pa) (r := r) (ks := ks)
    haveI := cal_1_order hG rich (cl_pred P0.pa) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pn.pa) (cl_pred Pa.pa) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pn.pa) (cl_pred Pb.pa) (r := r) (ks := ks)
    haveI := (cnv11_order hG rich pa pb (r := r) (ks := ks)).toConv11; haveI := (cnv11_order hG rich pb pa (r := r) (ks := ks)).toConv11
    haveI := arr11_order hG rich pa pb (r := r) (ks := ks) (by omega); haveI := arr11_order hG rich pb pa (r := r) (ks := ks) (by omega)
    haveI := (d11_order hG rich pa pb (r := r) (ks := ks)).1; haveI := (d11_order hG rich pa pb (r := r) (ks := ks)).2
    haveI := (d11_order hG rich pb pa (r := r) (ks := ks)).1; haveI := (d11_order hG rich pb pa (r := r) (ks := ks)).2
    haveI := d1_orderD hG rich pa pb (r := r) (ks := ks) (by omega); haveI := d1_orderI hG rich pa pb (r := r) (ks := ks) (by omega)
    haveI := d1_orderD hG rich pb pa (r := r) (ks := ks) (by omega); haveI := d1_orderI hG rich pb pa (r := r) (ks := ks) (by omega)
    haveI := rdVar (Ax := Hist G .order r ks) P0 inferInstance hf; haveI := rdVar (Ax := Hist G .order r ks) P0 inferInstance hs; haveI := rdVar (Ax := Hist G .order r ks) Pa inferInstance hg; haveI := rdVar (Ax := Hist G .order r ks) Pb inferInstance hh
    let R := Kls.var (A2 a b) f hf; let S := Kls.var (A2 a b) s hs; let α := Kls.var (A1 a) g hg; let β := Kls.var (A1 b) h hh
    let H := Hist G .order r ks
    (type_of% (p33_1 (Ax := H) R α)) ∧ (type_of% (p33_101 (Ax := H) R β)) ∧ (type_of% (p33_11 (Ax := H) R)) ∧ (type_of% (p33_111 (Ax := H) R)) ∧
    (type_of% (p33_12 (Ax := H) R)) ∧ (type_of% (p33_121 (Ax := H) R)) ∧ (type_of% (p33_123 (Ax := H) R α)) ∧ (type_of% (p33_124 (Ax := H) R β)) ∧
    (∀ x (hx : G x = some a), type_of% (p33_13 (Ax := H) R hx)) ∧ (∀ y (hy : G y = some b), type_of% (p33_131 (Ax := H) R hy)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some b), type_of% (p33_14 (Ax := H) R hx hy)) ∧ (∀ y (hy : G y = some b), type_of% (p33_15 (Ax := H) R hy)) ∧
    (∀ x (hx : G x = some a), type_of% (p33_151 (Ax := H) R hx)) ∧ (type_of% (p33_2 (Ax := H) R)) ∧ (type_of% (p33_21 (Ax := H) R)) ∧ (type_of% (p33_25 (Ax := H) R S)) ∧
    (type_of% (p33_251 (Ax := H) R S)) ∧ (type_of% (p33_26 (Ax := H) R S)) ∧ (type_of% (p33_261 (Ax := H) R S)) ∧ (type_of% (p33_263 (Ax := H) R S)) ∧
    (type_of% (p33_264 (Ax := H) R S)) ∧ (type_of% (p33_3 (Ax := H) R α)) ∧ (type_of% (p33_31 (Ax := H) R β)) ∧ (type_of% (p33_32 (Ax := H) R S)) ∧
    (type_of% (p33_33 (Ax := H) R S)) ∧ (type_of% (p33_35 (Ax := H) R α)) ∧ (type_of% (p33_351 (Ax := H) R β)) ∧ (type_of% (p33_4 (Ax := H) R)) ∧
    (type_of% (p33_41 (Ax := H) R)) ∧ (∀ y (hy : G y = some b), type_of% (p33_43 (Ax := H) R hy)) ∧ (type_of% (p33_431 (Ax := H) R)) ∧ (type_of% (p33_432 (Ax := H) R)) ∧
    (∀ x (hx : G x = some a), type_of% (p33_44 (Ax := H) R hx)) ∧ (type_of% (p33_47 (Ax := H) R S)) ∧ (type_of% (p33_48 (Ax := H) R S)) := by
  letI P0 := prA2 pa pb; letI P1 := prA2 pb pa; letI Pa := prA1 pa; letI Pb := prA1 pb; letI : PrA (Xs a b) := prA2 (cl_pred (pa1 pa)) pb; letI : PrA (Xs b a) := prA2 (cl_pred (pa1 pb)) pa
  letI : PrA (Zs a a b) := prA2 (cl_pred Pa.pa) (cl_pred P0.pa); letI : PrA (Zs b a b) := prA2 (cl_pred Pb.pa) (cl_pred P0.pa); letI : PrA (Zs a b a) := prA2 (cl_pred Pa.pa) (cl_pred P1.pa); letI : PrA (Zs b b a) := prA2 (cl_pred Pb.pa) (cl_pred P1.pa)
  letI Pn : PrA (Cs a b) := prA1 (cl_pred P0.pa); letI : PrA (A2 (cl (Cs a b)) (cl (A1 a))) := prA2 (cl_pred Pn.pa) (cl_pred Pa.pa); letI : PrA (A2 (cl (Cs a b)) (cl (A1 b))) := prA2 (cl_pred Pn.pa) (cl_pred Pb.pa)
  haveI := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI := cal_2_order hG rich pb pa (r := r) (ks := ks); haveI := cal_1_order hG rich pa (r := r) (ks := ks); haveI := cal_1_order hG rich pb (r := r) (ks := ks)
  haveI := cal_2_order hG rich (cl_pred (pa1 pa)) pb (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred (pa1 pb)) pa (r := r) (ks := ks)
  haveI := cal_2_order hG rich (cl_pred Pa.pa) (cl_pred P0.pa) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pb.pa) (cl_pred P0.pa) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pa.pa) (cl_pred P1.pa) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pb.pa) (cl_pred P1.pa) (r := r) (ks := ks)
  haveI := cal_1_order hG rich (cl_pred P0.pa) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pn.pa) (cl_pred Pa.pa) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pn.pa) (cl_pred Pb.pa) (r := r) (ks := ks)
  haveI := (cnv11_order hG rich pa pb (r := r) (ks := ks)).toConv11; haveI := (cnv11_order hG rich pb pa (r := r) (ks := ks)).toConv11
  haveI := arr11_order hG rich pa pb (r := r) (ks := ks) (by omega); haveI := arr11_order hG rich pb pa (r := r) (ks := ks) (by omega)
  haveI := (d11_order hG rich pa pb (r := r) (ks := ks)).1; haveI := (d11_order hG rich pa pb (r := r) (ks := ks)).2
  haveI := (d11_order hG rich pb pa (r := r) (ks := ks)).1; haveI := (d11_order hG rich pb pa (r := r) (ks := ks)).2
  haveI := d1_orderD hG rich pa pb (r := r) (ks := ks) (by omega); haveI := d1_orderI hG rich pa pb (r := r) (ks := ks) (by omega)
  haveI := d1_orderD hG rich pb pa (r := r) (ks := ks) (by omega); haveI := d1_orderI hG rich pb pa (r := r) (ks := ks) (by omega)
  haveI := rdVar (Ax := Hist G .order r ks) P0 inferInstance hf; haveI := rdVar (Ax := Hist G .order r ks) P0 inferInstance hs; haveI := rdVar (Ax := Hist G .order r ks) Pa inferInstance hg; haveI := rdVar (Ax := Hist G .order r ks) Pb inferInstance hh
  let R := Kls.var (A2 a b) f hf; let S := Kls.var (A2 a b) s hs; let α := Kls.var (A1 a) g hg; let β := Kls.var (A1 b) h hh
  let H := Hist G .order r ks
  exact ⟨p33_1 (Ax := H) R α, p33_101 (Ax := H) R β, p33_11 (Ax := H) R, p33_111 (Ax := H) R, p33_12 (Ax := H) R, p33_121 (Ax := H) R, p33_123 (Ax := H) R α, p33_124 (Ax := H) R β, fun _ hx => p33_13 (Ax := H) R hx, fun _ hy => p33_131 (Ax := H) R hy, fun _ _ hx hy => p33_14 (Ax := H) R hx hy, fun _ hy => p33_15 (Ax := H) R hy, fun _ hx => p33_151 (Ax := H) R hx, p33_2 (Ax := H) R, p33_21 (Ax := H) R, p33_25 (Ax := H) R S, p33_251 (Ax := H) R S, p33_26 (Ax := H) R S, p33_261 (Ax := H) R S, p33_263 (Ax := H) R S, p33_264 (Ax := H) R S, p33_3 (Ax := H) R α, p33_31 (Ax := H) R β, p33_32 (Ax := H) R S, p33_33 (Ax := H) R S, p33_35 (Ax := H) R α, p33_351 (Ax := H) R β, p33_4 (Ax := H) R, p33_41 (Ax := H) R, fun _ hy => p33_43 (Ax := H) R hy, p33_431 (Ax := H) R, p33_432 (Ax := H) R, fun _ hx => p33_44 (Ax := H) R hx, p33_47 (Ax := H) R S, p33_48 (Ax := H) R S⟩
include hG rich in
/-- The same for those about C and F, all but ·62. -/
theorem star33_orderC {f s g : Nat} (hf : G f = some (cl (A2 a a))) (hs : G s = some (cl (A2 a a))) (hg : G g = some (cl (A1 a))) :
    letI P0 := prA2 pa pa; letI Pa := prA1 pa; letI : PrA (Xs a a) := prA2 (cl_pred (pa1 pa)) pa; letI : PrA (Zs a a a) := prA2 (cl_pred Pa.pa) (cl_pred P0.pa); letI : PrA (A2 a (cl (A2 a a))) := prA2 pa (cl_pred P0.pa)
    letI Pn : PrA (Cs a a) := prA1 (cl_pred P0.pa); letI : PrA (A2 (cl (Cs a a)) (cl (A1 a))) := prA2 (cl_pred Pn.pa) (cl_pred Pa.pa)
    haveI := cal_2_order hG rich pa pa (r := r) (ks := ks); haveI := cal_1_order hG rich pa (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred (pa1 pa)) pa (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pa.pa) (cl_pred P0.pa) (r := r) (ks := ks)
    haveI := cal_2_order hG rich pa (cl_pred P0.pa) (r := r) (ks := ks); haveI := cal_1_order hG rich (cl_pred P0.pa) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pn.pa) (cl_pred Pa.pa) (r := r) (ks := ks)
    haveI := (cnv11_order hG rich pa pa (r := r) (ks := ks)).toConv11; haveI := arr11_order hG rich pa pa (r := r) (ks := ks) (by omega); haveI := df11_order hG rich pa (r := r) (ks := ks)
    haveI := (d11_order hG rich pa pa (r := r) (ks := ks)).1; haveI := (d11_order hG rich pa pa (r := r) (ks := ks)).2; haveI := d11_orderC hG rich pa (r := r) (ks := ks)
    haveI := d1_orderD hG rich pa pa (r := r) (ks := ks) (by omega); haveI := d1_orderI hG rich pa pa (r := r) (ks := ks) (by omega); haveI := d1_orderC hG rich pa (r := r) (ks := ks)
    haveI := rdVar (Ax := Hist G .order r ks) P0 inferInstance hf; haveI := rdVar (Ax := Hist G .order r ks) P0 inferInstance hs; haveI := rdVar (Ax := Hist G .order r ks) Pa inferInstance hg
    let R := Kls.var (A2 a a) f hf; let S := Kls.var (A2 a a) s hs; let γ := Kls.var (A1 a) g hg
    let H := Hist G .order r ks
    (type_of% (p33_102 (Ax := H) R γ)) ∧ (∀ x (hx : G x = some a), type_of% (p33_103 (Ax := H) R hx)) ∧ (type_of% (p33_112 (Ax := H) R)) ∧ (type_of% (p33_122 (Ax := H) R)) ∧
    (type_of% (p33_125 (Ax := H) R γ)) ∧ (∀ x (hx : G x = some a), type_of% (p33_132 (Ax := H) R hx)) ∧ (∀ x (hx : G x = some a), type_of% (p33_152 (Ax := H) R hx)) ∧ (type_of% (p33_16 (Ax := H) R)) ∧
    (type_of% (p33_161 (Ax := H) R)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some a), type_of% (p33_17 (Ax := H) R hx hy)) ∧ (type_of% (p33_18 (Ax := H) R)) ∧ (type_of% (p33_181 (Ax := H) R)) ∧
    (type_of% (p33_182 (Ax := H) R)) ∧ (type_of% (p33_22 (Ax := H) R)) ∧ (type_of% (p33_24 (Ax := H) R)) ∧ (type_of% (p33_241 (Ax := H) R)) ∧
    (type_of% (p33_252 (Ax := H) R S)) ∧ (type_of% (p33_262 (Ax := H) R S)) ∧ (type_of% (p33_265 (Ax := H) R S)) ∧ (type_of% (p33_27 (Ax := H) R)) ∧
    (type_of% (p33_271 (Ax := H) R)) ∧ (type_of% (p33_272 (Ax := H) R)) ∧ (type_of% (p33_34 (Ax := H) R S)) ∧ (type_of% (p33_352 (Ax := H) R γ)) ∧
    (type_of% (p33_42 (Ax := H) R)) ∧ (∀ x (hx : G x = some a), type_of% (p33_51 (Ax := H) R hx)) ∧
    (type_of% (p33_28 (G := G) (Ax := H) (a := a))) ∧ (type_of% (p33_29 (G := G) (Ax := H) (a := a))) ∧ (type_of% (p33_5 (G := G) (Ax := H) (a := a))) := by
  letI P0 := prA2 pa pa; letI Pa := prA1 pa; letI : PrA (Xs a a) := prA2 (cl_pred (pa1 pa)) pa; letI : PrA (Zs a a a) := prA2 (cl_pred Pa.pa) (cl_pred P0.pa); letI : PrA (A2 a (cl (A2 a a))) := prA2 pa (cl_pred P0.pa)
  letI Pn : PrA (Cs a a) := prA1 (cl_pred P0.pa); letI : PrA (A2 (cl (Cs a a)) (cl (A1 a))) := prA2 (cl_pred Pn.pa) (cl_pred Pa.pa)
  haveI := cal_2_order hG rich pa pa (r := r) (ks := ks); haveI := cal_1_order hG rich pa (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred (pa1 pa)) pa (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pa.pa) (cl_pred P0.pa) (r := r) (ks := ks)
  haveI := cal_2_order hG rich pa (cl_pred P0.pa) (r := r) (ks := ks); haveI := cal_1_order hG rich (cl_pred P0.pa) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pn.pa) (cl_pred Pa.pa) (r := r) (ks := ks)
  haveI := (cnv11_order hG rich pa pa (r := r) (ks := ks)).toConv11; haveI := arr11_order hG rich pa pa (r := r) (ks := ks) (by omega); haveI := df11_order hG rich pa (r := r) (ks := ks)
  haveI := (d11_order hG rich pa pa (r := r) (ks := ks)).1; haveI := (d11_order hG rich pa pa (r := r) (ks := ks)).2; haveI := d11_orderC hG rich pa (r := r) (ks := ks)
  haveI := d1_orderD hG rich pa pa (r := r) (ks := ks) (by omega); haveI := d1_orderI hG rich pa pa (r := r) (ks := ks) (by omega); haveI := d1_orderC hG rich pa (r := r) (ks := ks)
  haveI := rdVar (Ax := Hist G .order r ks) P0 inferInstance hf; haveI := rdVar (Ax := Hist G .order r ks) P0 inferInstance hs; haveI := rdVar (Ax := Hist G .order r ks) Pa inferInstance hg
  let R := Kls.var (A2 a a) f hf; let S := Kls.var (A2 a a) s hs; let γ := Kls.var (A1 a) g hg
  let H := Hist G .order r ks
  exact ⟨p33_102 (Ax := H) R γ, fun _ hx => p33_103 (Ax := H) R hx, p33_112 (Ax := H) R, p33_122 (Ax := H) R, p33_125 (Ax := H) R γ, fun _ hx => p33_132 (Ax := H) R hx, fun _ hx => p33_152 (Ax := H) R hx, p33_16 (Ax := H) R, p33_161 (Ax := H) R, fun _ _ hx hy => p33_17 (Ax := H) R hx hy, p33_18 (Ax := H) R, p33_181 (Ax := H) R, p33_182 (Ax := H) R, p33_22 (Ax := H) R, p33_24 (Ax := H) R, p33_241 (Ax := H) R, p33_252 (Ax := H) R S, p33_262 (Ax := H) R S, p33_265 (Ax := H) R S, p33_27 (Ax := H) R, p33_271 (Ax := H) R, p33_272 (Ax := H) R, p33_34 (Ax := H) R S, p33_352 (Ax := H) R γ, p33_42 (Ax := H) R, fun _ hx => p33_51 (Ax := H) R hx, p33_28, p33_29, p33_5⟩
end In

/-! ## 3. Where ∗12·11 cannot be spared -/

section Need
variable [P0 : PrA (A2 a b)] [Pc : PrA (A2 c d)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] (W : Mk G Ax a b c d) (α : Kls G (A1 a)) (R : Rl G c d)
  [Ea : Cal G Ax (A1 a)] [Ec : Cal G Ax (A2 c d)] [w : D11 W] [Py : PrA (Zs a c d)] [Ey : Cal G Ax (Zs a c d)]
omit Pb in
/-- **"αDR" gives ∗12·11 at R back**, -/
theorem isD_needs : Pr G Ax (isD W α R ⊃ᶠ hasPhi R) := by
  have k1 : Pr G Ax (isD W α R ≡ᶠ B2 id (A1 a) (A2 c d) α.f R.f (DOM W).f) := g21_3b (Lid Ax) α.ty R.ty (DOM W).ty w.red
  have oP := ok_hasPhi R
  refine s_impT Ea.cc (s_iff1 Ea.cc k1) (B2_E (Lid Ax) α.ty R.ty (DOM W).ty oP fun g h hg hh => ?_)
  have i := QTrace.exI (Ax := Ax) hh oP.2 (cl_pred Pc.pa)
  have e0 : rat h (allN (A2 c d) (.iff (lN (A2 c d) R.f) (cv (A2 c d)))) = Coex (A2 c d) R.f (lett (A2 c d) h) := by
    show rapply _ (allN _ _) = _
    rw [apply_allN]
    show allN _ (.iff (rapply _ (lN _ R.f)) (rapply _ (cv _))) = _
    rw [open_cv, open_lN]
  rw [e0] at i
  have i : Pr G Ax (.imp (Coex (A2 c d) R.f (lett (A2 c d) h)) (hasPhi R)) := i
  have l := q_lett (G := G) hh
  have j := lines_imp (Ax := Ax) Ec.rich Ec.cc Pc.pa f0 (p := .iff (lett (A2 c d) h) R.f) (q := .iff R.f (lett (A2 c d) h)) ⟨⟨l, R.ty⟩, R.ty, l⟩ ⟨⟨R.ty, l⟩, l, R.ty⟩ (by tauto5)
  have j : Pr G Ax (.imp (Coex (A2 c d) (lett (A2 c d) h) R.f) (Coex (A2 c d) R.f (lett (A2 c d) h))) := j
  have o1 := q_CoS (G := G) (B := rnil) (law_id (A1 a)) Pa.pa (q_lett hg) α.ty; have o2 := ok_at2 (G := G) (DOM W).ty hg hh
  exact lin1 Ec.cc i fun _ => lin1 Ec.cc j fun _ => lin0 (by sig) (by prop)
omit Pb in
/-- so does E! D‘R, -/
theorem DoE_needs : Pr G Ax (DoE W R ⊃ᶠ hasPhi R) := by
  have hu := ty_dV W R
  refine exE Ea.rich (cl_pred Pa.pa) (ok_hasPhi R) (q_IsVS (law_id _) hu) fun g hg => ?_
  rw [open_IsVS (law_id _)]
  have i := IsCS_at (Lid Ax) hu (q_lett hg) hg
  rw [open_dV] at i
  have i : Pr G Ax (.imp (IsCS id (A1 a) (dV W R) (lett (A1 a) g)) (.iff (isD W (Kls.var (A1 a) g hg) R) (CoS id (A1 a) (lett (A1 a) g) (lett (A1 a) g)))) := i
  exact lin1 Ea.cc i fun _ => lin1 Ea.cc (coS_refl (Lid Ax) (q_lett hg)) fun _ => lin1 Ea.cc (isD_needs W (Kls.var (A1 a) g hg) R) fun _ => lin0 (by sig) (by prop)
omit Pb in
/-- and with it whatever is said of D‘R. -/
theorem DoD_needs {h : RF} (hh : TY G (rpush (cl (A1 a)) rnil) h) : Pr G Ax (DoD W R h ⊃ᶠ hasPhi R) := s_impT Ea.cc (g14_21 (Lid Ax) (ty_dV W R) hh) (DoE_needs W R)
omit Pb in
/-- **∗33·1 (·101 ·102) with x̂{(∃y) . xRy} for α.** -/
theorem need_33_1 [i : RdC Ax (W.K R)] (k : Pr G Ax (isD W (W.K R) R ≡ᶠ W.K R ≐ W.K R)) : Pr G Ax (hasPhi R) := by
  have e : Pr G Ax (W.K R ≐ W.K R) := eqS_refl (Lid Ax) (W.K R).ty i.red
  exact lin1 Ea.cc k fun _ => lin1 Ea.cc e fun _ => lin1 Ea.cc (isD_needs W (W.K R) R) fun _ => lin0 (by sig) (by prop)
/-- "(ια)(fα) = β" as a function of the first of the two classes, β being (ια)(vα). -/
abbrev eqF1 (a : RTy) (v : RF) : RF := .ex (cl (A1 a)) (.conj (lift1 (IsVS id (A1 a) v)) (EqS id (A1 a) (lN (A1 a) (cv (A1 a))) (cv (A1 a))))
omit Pb in
/-- "D‘R = …", a description being on the other side: ·2 ·21 ·22 ·27 ·271, -/
theorem eqL_needs {v : RF} (hv : TY G (rpush (cl (A1 a)) rnil) v) : Pr G Ax (IotaEq id (A1 a) (dV W R) v ⊃ᶠ hasPhi R) := by
  have hu := ty_dV W R
  refine exE Ea.rich (cl_pred Pa.pa) (ok_hasPhi R) (u := .conj (IsVS id (A1 a) (dV W R)) (eqF1 a v)) ⟨q_IsVS (law_id _) hu, ty_IotaEq1 (law_id _) hv⟩ fun g hg => ?_
  have oI := q_IsVS (G := G) (law_id (A1 a)) hu
  have o1 := qrat_ok hg oI; have o2 := qrat_ok hg (ty_IotaEq1 (law_id (A1 a)) hv)
  have i := QTrace.exI (Ax := Ax) hg oI (cl_pred Pa.pa)
  have i : Pr G Ax (rat g (IsVS id (A1 a) (dV W R)) ⊃ᶠ DoE W R) := i
  show Pr G Ax (.imp (.conj (rat g (IsVS id (A1 a) (dV W R))) (rat g (eqF1 a v))) _)
  exact lin1 Ea.cc i fun _ => lin1 Ea.cc (DoE_needs W R) fun _ => lin0 (by sig) (by prop)
omit Pb in
/-- and "… = D‘R": the last part of ·272. -/
theorem eqR_needs {v : RF} (hv : TY G (rpush (cl (A1 a)) rnil) v) : Pr G Ax (IotaEq id (A1 a) v (dV W R) ⊃ᶠ hasPhi R) := by
  have hu := ty_dV W R
  refine exE Ea.rich (cl_pred Pa.pa) (ok_hasPhi R) (u := .conj (IsVS id (A1 a) v) (eqF1 a (dV W R))) ⟨q_IsVS (law_id _) hv, ty_IotaEq1 (law_id _) hu⟩ fun g hg => ?_
  show Pr G Ax (.imp (.conj (rat g (IsVS id (A1 a) v)) (rat g (eqF1 a (dV W R)))) _)
  rw [open_IotaEq1 (law_id _)]
  have o := qrat_ok hg (q_IsVS (G := G) (law_id (A1 a)) hv)
  have k : Pr G Ax (IotaS id (A1 a) (dV W R) (visV id (A1 a) (lett (A1 a) g)) ⊃ᶠ hasPhi R) := DoD_needs W R (q_visV (law_id _) (q_lett hg))
  exact lin1 Ea.cc k fun _ => lin0 (by sig) (by prop)
end Need
/-- **Sixteen of ∗33 have instances that need ∗12·11.** w is x̂ŷ y!(x,y), for a function name y of order 2 or more, of two individuals. Whatever the comprehension, and with ∗12·1 if it is
    wanted, none of these is derivable. In order: whatever is said of D‘w, ᗡ‘w, C‘w (∗33·11 ·111 ·112 ·16 ·4 ·41 ·42); ·12 ·121 ·122; ·2 ·21 ·22; ·27 ·271; ·272. -/
theorem star33_not_free (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} (l : ∀ i ∈ ks, i ≤ 1) {y n : Nat} (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) :
    letI : PrA (A2 .ind .ind) := prA2 trivial trivial; letI : PrA (A1 .ind) := prA1 trivial
    haveI := cal_2_order (a := .ind) (b := .ind) hG rich trivial trivial (r := r) (ks := ks)
    let H := Hist G .order r ks
    let w : Rl G .ind .ind := rlAt G hy
    let N : RF → Prop := fun u => ¬ HTrace G (Hist G c r ks) u
    let D := mD (G := G) (Ax := H) (a := .ind) (b := .ind); let I := mI (G := G) (Ax := H) (a := .ind) (b := .ind); let C := mC (G := G) (Ax := H) (a := .ind)
    (∀ h, TY G (rpush (cl (A1 .ind)) rnil) h → N (DoD D w h) ∧ N (DoD I w h) ∧ N (DoD C w h)) ∧ N (DoE D w) ∧ N (DoE I w) ∧ N (DoE C w) ∧
    N (IotaEq id (A1 .ind) (uI H w) (uD H w.cnv)) ∧ N (IotaEq id (A1 .ind) (uD H w) (uI H w.cnv)) ∧ N (IotaEq id (A1 .ind) (uC H w) (uC H w.cnv)) ∧
    N (IotaEq id (A1 .ind) (uC H w) (uD H (w ∪ᶜ w.cnv))) ∧ N (IotaEq id (A1 .ind) (uC H w) (uI H (w ∪ᶜ w.cnv))) ∧
    N (IotaEq id (A1 .ind) (uD H (w ∪ᶜ w.cnv)) (uI H (w ∪ᶜ w.cnv)) ⋏ IotaEq id (A1 .ind) (uI H (w ∪ᶜ w.cnv)) (uC H (w ∪ᶜ w.cnv)) ⋏ IotaEq id (A1 .ind) (uC H (w ∪ᶜ w.cnv)) (uC H w)) := by
  letI P0 : PrA (A2 .ind .ind) := prA2 trivial trivial; letI Pa : PrA (A1 .ind) := prA1 trivial
  letI : PrA (Zs .ind .ind .ind) := prA2 (cl_pred Pa.pa) (cl_pred P0.pa)
  haveI E0 := cal_2_order (a := .ind) (b := .ind) hG rich trivial trivial (r := r) (ks := ks)
  haveI := cal_1_order (a := .ind) hG rich trivial (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pa.pa) (cl_pred P0.pa) (r := r) (ks := ks)
  haveI := (d11_order (a := .ind) (b := .ind) hG rich trivial trivial (r := r) (ks := ks)).1; haveI := (d11_order (a := .ind) (b := .ind) hG rich trivial trivial (r := r) (ks := ks)).2
  haveI := d11_orderC (a := .ind) hG rich trivial (r := r) (ks := ks)
  intro H w N D I C
  have up : ∀ {u}, HTrace G (Hist G c r ks) u → Pr G H u := fun d => qtrace_predicative.mpr <| d.mono fun w h => by
    rcases h with h | h
    · cases c with
      | off => exact h.elim
      | strict => exact .ax (.inl (hmat_order h))
      | order => exact .ax (.inl h)
    · exact .ax (.inr h)
  have cc := hist_closed (G := G) hG .order r ks
  have no : ¬ RedAt G H (A2 .ind .ind) w.f := fun d => arity_survives (k := 1) hG rich l hy hn ((red_lett (A2 .ind .ind) y).mp d)
  have no' : ¬ Pr G H (hasPhi w) := fun d => no (red_of_phi w d)
  exact ⟨fun h hh => ⟨fun d => no' (.mp (up d) (DoD_needs D w hh)), fun d => no' (.mp (up d) (DoD_needs I w hh)), fun d => no' (.mp (up d) (DoD_needs C w hh))⟩,
    fun d => no' (.mp (up d) (DoE_needs D w)), fun d => no' (.mp (up d) (DoE_needs I w)), fun d => no' (.mp (up d) (DoE_needs C w)),
    fun d => no' (.mp (up d) (eqL_needs I w (ty_dV D _))), fun d => no' (.mp (up d) (eqL_needs D w (ty_dV I _))), fun d => no' (.mp (up d) (eqL_needs C w (ty_dV C _))),
    fun d => no' (.mp (up d) (eqL_needs C w (ty_dV D _))), fun d => no' (.mp (up d) (eqL_needs C w (ty_dV I _))), fun d => no' (.mp (right_needs cc (right_needs cc (up d))) (eqR_needs C w (ty_dV C _)))⟩
/-- With ∗12·1 and without ∗12·11, ·1 ·101 ·102 too have such instances: w for R, and x̂{(∃y) . xwy} (·101: ŷ{(∃x) . xwy}, ·102: x̂{(∃y) : xwy .∨. ywx}) for the class. -/
theorem star33_1_not_free (hG : WFC G) (rich : Rich G) {ks : List Nat} (k : 1 ∈ ks) (l : ∀ i ∈ ks, i ≤ 1) {y n : Nat} (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) :
    letI : PrA (A2 .ind .ind) := prA2 trivial trivial; letI : PrA (A1 .ind) := prA1 trivial
    haveI := cal_2_order (a := .ind) (b := .ind) hG rich trivial trivial (r := .expressions) (ks := ks)
    let H := Hist G .order .expressions ks
    let w : Rl G .ind .ind := rlAt G hy
    let N : RF → Prop := fun u => ¬ HTrace G H u
    let D := mD (G := G) (Ax := H) (a := .ind) (b := .ind); let I := mI (G := G) (Ax := H) (a := .ind) (b := .ind); let C := mC (G := G) (Ax := H) (a := .ind)
    N (isD D (D.K w) w ≡ᶠ D.K w ≐ D.K w) ∧ N (isD I (I.K w) w ≡ᶠ I.K w ≐ I.K w) ∧ N (isD C (C.K w) w ≡ᶠ C.K w ≐ C.K w) := by
  letI P0 : PrA (A2 .ind .ind) := prA2 trivial trivial; letI Pa : PrA (A1 .ind) := prA1 trivial
  letI : PrA (Zs .ind .ind .ind) := prA2 (cl_pred Pa.pa) (cl_pred P0.pa)
  haveI E0 := cal_2_order (a := .ind) (b := .ind) hG rich trivial trivial (r := .expressions) (ks := ks)
  haveI := cal_1_order (a := .ind) hG rich trivial (r := .expressions) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pa.pa) (cl_pred P0.pa) (r := .expressions) (ks := ks)
  haveI := (d11_order (a := .ind) (b := .ind) hG rich trivial trivial (r := .expressions) (ks := ks)).1; haveI := (d11_order (a := .ind) (b := .ind) hG rich trivial trivial (r := .expressions) (ks := ks)).2
  haveI := d11_orderC (a := .ind) hG rich trivial (r := .expressions) (ks := ks)
  intro H w N D I C
  have no : ¬ RedAt G H (A2 .ind .ind) w.f := fun d => arity_survives (k := 1) hG rich l hy hn ((red_lett (A2 .ind .ind) y).mp d)
  have no' : ¬ Pr G H (hasPhi w) := fun d => no (red_of_phi w d)
  haveI := rdc_1 (a := .ind) hG rich trivial (c := .order) k (D.K w); haveI := rdc_1 (a := .ind) hG rich trivial (c := .order) k (I.K w); haveI := rdc_1 (a := .ind) hG rich trivial (c := .order) k (C.K w)
  exact ⟨fun d => no' (need_33_1 D w (qtrace_predicative.mpr d)), fun d => no' (need_33_1 I w (qtrace_predicative.mpr d)), fun d => no' (need_33_1 C w (qtrace_predicative.mpr d))⟩

/-! ## 4. Discharged by definition -/

section Discharged
variable [PrA (A2 a b)] [PrA (A2 c d)] [PrA (A1 a)] (W : Mk G Ax a b c d) (α : Kls G (A1 a)) (R : Rl G c d)
/-- ∗33·01 ·02 ·03 at ·1 ·101 ·102: "αDR" is α{α̂R̂[α = x̂{(∃y) . xRy}]}R, by ∗21·08·081; -/
theorem dis33_1 : isD W α R = MemK2 id (A1 a) (A2 c d) (domF a b W.p) α.f R.f := rfl
/-- ∗30·01 with ∗20·072 and ∗14·02: "h(D‘R)" and "E! D‘R"; -/
theorem dis33_11 (h : RF) : DoD W R h = .ex (cl (A1 a)) (.conj (IsVS id (A1 a) (dV W R)) h) ∧ DoE W R = .ex (cl (A1 a)) (IsVS id (A1 a) (dV W R)) := ⟨rfl, rfl⟩
end Discharged
section Discharged
variable [PrA (A2 a b)] [PrA (A2 b a)] [Cal G Ax (A2 a b)] (R : Rl G a b)
/-- "x̂{(∃y) . xRy}" and "ŷ{(∃x) . xRy}" are made by D and ᗡ; -/
theorem dis33_P : ((mD (Ax := Ax)).K R).f = .ex b ∊R ∧ ((mI (Ax := Ax)).K R).f = .ex a (exch ∊R) := ⟨rfl, rfl⟩
/-- and "x̂{(∃y) : xRy .∨. yRx}" by C; ∗22·02 ·03 with two descriptions for the classes, each with the smallest scope. -/
theorem dis33_C [PrA (A2 c c)] [PrA (A1 c)] [Cal G Ax (A2 c c)] (T : Rl G c c) {u v : RF} (hu : TY G (rpush (cl (A1 c)) rnil) u) (hv : TY G (rpush (cl (A1 c)) rnil) v) :
    ((mC (Ax := Ax)).K T).f = .ex c (∊T ⋎ exch ∊T) ∧ (cupX hu hv).f = .disj (xIn c u) (xIn c v) ∧ (capX hu hv).f = .conj (xIn c u) (xIn c v) := ⟨rfl, rfl, rfl⟩
end Discharged
end M3

#print axioms M3.ty_domL
#print axioms M3.domL_two
#print axioms M3.domL_eq
#print axioms M3.d11_red
#print axioms M3.d1_red
#print axioms M3.df11_red
#print axioms M3.dl11_red
#print axioms M3.subs_the
#print axioms M3.ord_domL
#print axioms M3.ord_exch
#print axioms M3.d11_order_of
#print axioms M3.d11_order
#print axioms M3.d11_orderC
#print axioms M3.ex_carry
#print axioms M3.d1_of
#print axioms M3.lett_carry
#print axioms M3.lett_carry'
#print axioms M3.ord_lett2
#print axioms M3.red_exL
#print axioms M3.d1_orderD
#print axioms M3.d1_orderI
#print axioms M3.d1_orderC
#print axioms M3.df11_order
#print axioms M3.star33_red
#print axioms M3.star33_redC
#print axioms M3.star33_order
#print axioms M3.star33_orderC
#print axioms M3.isD_needs
#print axioms M3.DoE_needs
#print axioms M3.DoD_needs
#print axioms M3.need_33_1
#print axioms M3.eqL_needs
#print axioms M3.eqR_needs
#print axioms M3.star33_not_free
#print axioms M3.star33_1_not_free
#print axioms M3.dis33_1
#print axioms M3.dis33_11
#print axioms M3.dis33_P
#print axioms M3.dis33_C
