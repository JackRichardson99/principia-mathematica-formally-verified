import Research.M3.Star37I
/-
∗37 · The propositions in which the terms of a class or a relation are classes: ∗37·101 to ·14, ·23 to ·24, ·31, ·34 to ·37, ·47, ·5, ·6 to ·69.
Experimental, AI-drafted, provisional. What Codex reviewed, and what it did not: `handover/star37/ROUTES.md` §9. No existing file is changed.

A Greek letter, or a relation letter, that stands for any class or relation is a `Kls` or `Rl`. A Greek letter that is the variable of "R_∈‘β", "αR_∈β" or "α ∈ R‘‘‘κ" is the
name of a predicative function: "a Greek letter always stands for an expression of the form ẑ(φ!z)" (PM, p. 299). The proofs are in the files E to H; what is proved there of
functions is here said of classes and relations. `K`, `L`, `M`, `N` say of what kind the terms are (`Star37Kd.lean`).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d s t u v : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

section J
variable [F0 : Red12 G Ax] [Prd a] [Prd b] [Prd c] [Prd s] [Prd t] [Prd u] [Prd v] {x y z g : Nat} {K : Kd s} {L : Kd t} {M : Kd u} {N : Kd v} {r q p φ ψ C : RF}
/-- "y ∈ β" and "xRy" for a class and a relation. -/
abbrev inn (K : Kd s) (α : Kls G (A1 s)) : RF := isM K α.f
abbrev rl (K : Kd s) (L : Kd t) (R : Rl G s t) : RF := isR K L R.f
/-! ## 1. R_∈ and R‘‘‘κ -/
section Re
variable (P R : Rl G a b) (Q : Rl G b c) (S : Rl G (cl (A1 a)) (cl (A1 b))) (κ : Kls G (A1 (cl (A1 b))))
/-- **∗37·101**: α R_∈ β .≡. α = R‘‘β [∗21·3 . (∗37·02)]. -/
theorem p37_101 (hx : G x = some (cl (A1 a))) (hy : G y = some (cl (A1 b))) : Pr G Ax (rat2 x y (rE a b ∊R) ≡ᶠ eq1 (.tm a) (lett (A1 a) x) (im b (nm b y) ∊R)) := k37_101 (tyM R) hx hy
/-- **∗37·102**: α (R̆)_∈ β .≡. α = R̆‘‘β [∗37·101]. -/
theorem p37_102 (hx : G x = some (cl (A1 b))) (hy : G y = some (cl (A1 a))) : Pr G Ax (rat2 x y (rE b a ∊R.cnv) ≡ᶠ eq1 (.tm b) (lett (A1 b) x) (im a (nm a y) ∊R.cnv)) := p37_101 (Ax := Ax) R.cnv hx hy
/-- **∗37·103**: α ∈ R‘‘‘κ .≡. (∃β) . β ∈ κ . α = R‘‘β .≡. α ∈ R_∈‘‘κ [∗37·1·101 . (∗37·04)]. By ∗37·04 the first and the last are the same. -/
theorem p37_103 (hx : G x = some (cl (A1 a))) : Pr G Ax ((rat x (isM (.cs a) (im (cl (A1 b)) (inn (.cs b) κ) (rE a b ∊R))) ≡ᶠ Im (cl (A1 b)) (inn (.cs b) κ) (reF a b ∊R) x) ⋏ (Im (cl (A1 b)) (inn (.cs b) κ) (reF a b ∊R) x ≡ᶠ rat x (isM (.cs a) (im (cl (A1 b)) (inn (.cs b) κ) (rE a b ∊R))))) := by
  have R' := rER (Ax := Ax) (tyM R); have cκ := claM (Ax := Ax) (.cs b) κ; have t0 := ty_reF (tyM R)
  have l1 := k37_1 (Ax := Ax) cκ R' hx -- ∗37·1
  have l2 : Pr G Ax (Im (cl (A1 b)) (inn (.cs b) κ) (rE a b ∊R) x ≡ᶠ Im (cl (A1 b)) (inn (.cs b) κ) (reF a b ∊R) x) := by -- ∗37·101, under (∃β)
    refine ex_iff F0.rich F0.cc (cl_pred PrA.pa) (u := inn (.cs b) κ ⋏ atx x (rE a b ∊R)) (w := inn (.cs b) κ ⋏ atx x (reF a b ∊R)) ⟨cκ.ty, q_at R'.ty hx⟩ ⟨cκ.ty, q_at t0 hx⟩ fun y hy => ?_
    show Pr G Ax (rat y (inn (.cs b) κ) ⋏ rat2 x y (rE a b ∊R) ≡ᶠ rat y (inn (.cs b) κ) ⋏ rat2 x y (reF a b ∊R))
    have o := qrat_ok hy cκ.ty; have k := p37_101 (Ax := Ax) R hx hy
    rw [← reF_at (tyM R) hy] at k
    exact by5 F0.cc [k]
  have l3 := iff_syll F0.cc l1 l2
  exact s_and F0.cc l3 (iff_comm' F0.cc l3)
/-- **∗37·11**: R_∈‘β = R‘‘β [∗37·101 . ∗30·3]. -/
theorem p37_11 (hy : G y = some (cl (A1 b))) : Pr G Ax (isDe a (rat y (rE a b ∊R)) (im b (nm b y) ∊R)) := k37_11 (tyM R) hy
/-- **∗37·111**: E!R_∈‘β [∗37·11 . ∗14·21]. -/
theorem p37_111 (hy : G y = some (cl (A1 b))) : Pr G Ax (rat y (EV (.cs a) (rE a b ∊R))) := k37_111 (tyM R) hy
/-- **∗37·12**: (β) . R‘‘β = Q‘β .≡. R_∈ = Q [∗30·42 . ∗37·111·11]. -/
theorem p37_12 : Pr G Ax (.all (cl (A1 b)) (deF a (rl (.cs a) (.cs b) S) (imF b (gv (.tm b)) ∊R)) ≡ᶠ eq2 (.cs a) (.cs b) (reF a b ∊R) S.f) := k37_12 (tyM R) S.ty
/-- **∗37·131**: P = Q .⊃. P_∈ = Q_∈. -/
theorem p37_131 : Pr G Ax (P ≐ R ⊃ᶠ eq2 (.cs a) (.cs b) (reF a b ∊P) (reF a b ∊R)) := k37_131 P.ty R.ty
/-- **∗37·14**: P = Q .≡. P_∈ = Q_∈. -/
theorem p37_14 : Pr G Ax (P ≐ R ≡ᶠ eq2 (.cs a) (.cs b) (reF a b ∊P) (reF a b ∊R)) := k37_14 P.ty R.ty

/-! ### ∗37·23·231·24 -/
theorem claD (hr : TY G (pushN (A2 s t) rnil) r) : Cla G Ax K (fD_ K L r) := ⟨ty_fD_ K L hr, fun x x' hx hx' =>
  ex_impC F0.rich F0.cc Prd.pr (ok_Eqn K hx hx') (u := atx x (isR K L r)) (w := atx x' (isR K L r)) (q_at (ty_isR K L hr) hx) (q_at (ty_isR K L hr) hx') fun y hy => (isR_ext K L hr).1 x x' y hx hx' hy⟩
theorem claI (hr : TY G (pushN (A2 s t) rnil) r) : Cla G Ax L (fI_ K L r) := ⟨ty_fI_ K L hr, fun y y' hy hy' =>
  ex_impC F0.rich F0.cc Prd.pr (ok_Eqn L hy hy') (u := atx y (exch (isR K L r))) (w := atx y' (exch (isR K L r))) (q_at (q_swap (ty_isR K L hr)) hy) (q_at (q_swap (ty_isR K L hr)) hy') fun x hx => by
    rw [ex_at, ex_at, open_swap, open_swap]; exact (isR_ext K L hr).2 x y y' hx hy hy'⟩
/-- **∗33·13** and **∗33·131** at these types: x ∈ D‘R .≡. (∃y) . xRy; y ∈ ᗡ‘R .≡. (∃x) . xRy. -/
theorem kD13 (hr : TY G (pushN (A2 s t) rnil) r) (hx : G x = some s) : Pr G Ax (DDo K L r (rat x (gv K)) ≡ᶠ rat x (fD_ K L r)) := by
  have c := claD (Ax := Ax) (K := K) (L := L) hr
  refine putD K L hr (qtyped_apply (open_maps hx) (ty_gv K rnil)) (qrat_ok hx c.ty) fun g hg => ?_
  have lg := q_lett (as := A1 s) hg
  rw [open_swap, show rat2 g x (gv K) = rat x (isM K (lett (A1 s) g)) from congrArg (rat x) (at_gv K g)]
  have o := q_CoS (G := G) (B := rnil) (law1 K) PrA.pa lg c.ty
  have i : Pr G Ax (CoS (op1 K) (A1 s) (lett (A1 s) g) (fD_ K L r) ⊃ᶠ (rat x (isM K (lett (A1 s) g)) ≡ᶠ rat x (isM K (fD_ K L r)))) := s_impT F0.cc (s_iff2 F0.cc (eqS_co (Ax := Ax) (lawful1 K) lg c.ty (F0.red PrA.pa lg))) (eq1_E (Ax := Ax) K lg c.ty hx)
  have j := isM_3 (Ax := Ax) K c.ty c.ex hx
  exact lin1 F0.cc i fun _ => lin1 F0.cc j fun _ => lin0 (by sig) (by prop)
theorem kI13 (hr : TY G (pushN (A2 s t) rnil) r) (hy : G y = some t) : Pr G Ax (IIo K L r (rat y (gv L)) ≡ᶠ rat y (fI_ K L r)) := by
  have c := claI (Ax := Ax) (K := K) (L := L) hr
  refine putI K L hr (qtyped_apply (open_maps hy) (ty_gv L rnil)) (qrat_ok hy c.ty) fun g hg => ?_
  have lg := q_lett (as := A1 t) hg
  rw [open_swap, show rat2 g y (gv L) = rat y (isM L (lett (A1 t) g)) from congrArg (rat y) (at_gv L g)]
  have o := q_CoS (G := G) (B := rnil) (law1 L) PrA.pa lg c.ty
  have i : Pr G Ax (CoS (op1 L) (A1 t) (lett (A1 t) g) (fI_ K L r) ⊃ᶠ (rat y (isM L (lett (A1 t) g)) ≡ᶠ rat y (isM L (fI_ K L r)))) := s_impT F0.cc (s_iff2 F0.cc (eqS_co (Ax := Ax) (lawful1 L) lg c.ty (F0.red PrA.pa lg))) (eq1_E (Ax := Ax) L lg c.ty hy)
  have j := isM_3 (Ax := Ax) L c.ty c.ex hy
  exact lin1 F0.cc i fun _ => lin1 F0.cc j fun _ => lin0 (by sig) (by prop)
/-- κ = λ from x ∈ κ .≡. x ∈ λ, for every x: ∗10·11 . ∗20·43. -/
theorem eq1_all (hp : TY G (rpush s rnil) p) (hq : TY G (rpush s rnil) q) (k : ∀ x, G x = some s → Pr G Ax (rat x (isM K p) ≡ᶠ rat x (isM K q))) : Pr G Ax (eq1 K p q) :=
  iff_mp' F0.cc (gen0 F0.rich Prd.pr (u := isM K p ≡ᶠ isM K q) k) (eq1_43 K hp hq)
/-- (∃β) . αR_∈β .≡. (∃β) . α = R‘‘β. -/
theorem claX : Cla G Ax (.cs a) (.ex (cl (A1 b)) (reF a b ∊R)) := by
  have R0 := reR (Ax := Ax) (tyM R)
  exact ⟨⟨cl_pred PrA.pa, R0.ty⟩, fun x x' hx hx' => ex_impC F0.rich F0.cc (cl_pred PrA.pa) (ok_Eqn (.cs a) hx hx') (u := atx x (reF a b ∊R)) (w := atx x' (reF a b ∊R)) (q_at R0.ty hx) (q_at R0.ty hx') fun y hy => R0.ex.1 x x' y hx hx' hy⟩
theorem ex101 (hx : G x = some (cl (A1 a))) : Pr G Ax (rat x (fD_ (.cs a) (.cs b) (reF a b ∊R)) ≡ᶠ rat x (.ex (cl (A1 b)) (reF a b ∊R))) := by
  have R' := rER (Ax := Ax) (tyM R); have t0 := ty_reF (tyM R)
  exact ex_iff F0.rich F0.cc (cl_pred PrA.pa) (u := atx x (rE a b ∊R)) (w := atx x (reF a b ∊R)) (q_at R'.ty hx) (q_at t0 hx) fun y hy => by
    have k := p37_101 (Ax := Ax) R hx hy; rw [← reF_at (tyM R) hy] at k; exact k
/-- **∗37·23**: D‘R_∈ = α̂{(∃β) . α = R‘‘β} [∗37·101 . ∗33·11]. -/
theorem p37_23 : Pr G Ax (DDis (.cs a) (.cs b) (reF a b ∊R) (.ex (cl (A1 b)) (reF a b ∊R))) := by
  have t0 := ty_reF (tyM R); have cX := claX (Ax := Ax) R; have cD := claD (Ax := Ax) (K := .cs a) (L := .cs b) t0
  have l1 : Pr G Ax (DDis (.cs a) (.cs b) (reF a b ∊R) (fD_ (.cs a) (.cs b) (reF a b ∊R))) := kD11 (.cs a) (.cs b) t0 -- ∗33·11
  have l2 : Pr G Ax (eq1 (.cs a) (fD_ (.cs a) (.cs b) (reF a b ∊R)) (.ex (cl (A1 b)) (reF a b ∊R))) := eq1_all cD.ty cX.ty fun x hx => -- ∗37·101; uncited: ∗20·15
    iff_syll F0.cc (isM_3 (.cs a) cD.ty cD.ex hx) (iff_syll F0.cc (ex101 R hx) (iff_comm' F0.cc (isM_3 (.cs a) cX.ty cX.ex hx)))
  exact by_iff F0.cc l2 (iff_comm' F0.cc (DD_eq (.cs a) (.cs b) t0 cX.ty))
/-- "α ∈ Cls", α a name: ∗20·41. -/
theorem inCls (hy : G y = some (cl (A1 b))) : Pr G Ax (rat y (isM (.cs b) (isCls (A1 b)))) := by
  have tC : TY G (rpush (cl (A1 b)) rnil) (isCls (A1 b)) := isCls_typed PrA.pa rnil
  show Pr G Ax (rat y (inKV (as := A1 b) (G := G) ⟨isCls (A1 b), tC⟩))
  rw [open_inKV _ hy]
  exact p20_41 (Ax := Ax) F0.rich F0.cc PrA.pa (q_lett (as := A1 b) hy) (F0.red PrA.pa (q_lett (as := A1 b) hy)) (F0.red PrA.pa tC)
/-- **∗37·231**: ᗡ‘R_∈ = Cls. -/
theorem p37_231 : Pr G Ax (IIis (.cs a) (.cs b) (reF a b ∊R) (isCls (A1 b))) := by
  have t0 := ty_reF (tyM R); have cI := claI (Ax := Ax) (K := .cs a) (L := .cs b) t0
  have tC : TY G (rpush (cl (A1 b)) rnil) (isCls (A1 b)) := isCls_typed PrA.pa rnil
  have R' := rER (Ax := Ax) (tyM R)
  refine by_iff F0.cc ?_ (iff_comm' F0.cc (II_eq (.cs a) (.cs b) t0 tC))
  refine eq1_all cI.ty tC fun y hy => ?_ -- uncited: ∗10·11 . ∗20·43 at ᗡ‘R_∈
  have cφ := im_cla (Ax := Ax) (K := .tm a) (nmC hy) (relT (tyM R))
  have oI := qrat_ok hy cI.ty
  have l2 : Pr G Ax (rat y (fI_ (.cs a) (.cs b) (reF a b ∊R))) := has_name (.tm a) cφ.ty oI fun g hg => by -- (2): ∗20·2 . ∗10·24, α being given by a name
    have i := QTrace.exI (Ax := Ax) hg (u := atx y (exch (rE a b ∊R))) (q_at (q_swap R'.ty) hy) (cl_pred PrA.pa)
    have i : Pr G Ax (rat g (atx y (exch (rE a b ∊R))) ⊃ᶠ rat y (fI_ (.cs a) (.cs b) (reF a b ∊R))) := i
    rw [ex_at, open_swap] at i
    exact s_impT F0.cc (s_iff2 F0.cc (p37_101 (Ax := Ax) R hg hy)) i -- ∗37·101, (1)
  have l3 := isM_3 (Ax := Ax) (.cs b) cI.ty cI.ex hy -- ∗33·131
  exact by5 F0.cc [l2, l3, inCls (Ax := Ax) hy] -- (3) . (4)
/-- The middle lines of ∗37·24, for z: (∃β,y) . y ∈ β . zRy; (∃y,β) . y ∈ β . zRy (∗11·23); (∃y) : zRy : (∃β) . y ∈ β (∗11·55); (∃y) . zRy (∗10·5). -/
theorem l37_24 {p : RF} (tp : TY G (rpush b rnil) p) : Pr G Ax (.ex (cl (A1 b)) (.ex b (gv (.tm b) ⋏ p)) ⊃ᶠ .ex b p) := by
  have pc : Predicative (cl (A1 b)) := cl_pred PrA.pa
  have tf : TY G (rpush b (rpush (cl (A1 b)) rnil)) (gv (.tm b) ⋏ p) := ⟨ty_gv _ _, q_more tp _⟩
  have tg : TY G (rpush (cl (A1 b)) (rpush b rnil)) (exch (gv (.tm b))) := q_swap (ty_gv _ _)
  have l1 : Pr G Ax (.ex (cl (A1 b)) (.ex b (gv (.tm b) ⋏ p)) ≡ᶠ .ex b (.ex (cl (A1 b)) (exch (gv (.tm b) ⋏ p)))) :=
    cite11_23 (Ax := Ax) F0.rich F0.cc pc Prd.pr tf fun x y => open_exch x y _ -- ∗11·23
  have l2 : Pr G Ax (.ex b (.ex (cl (A1 b)) (exch (gv (.tm b) ⋏ p))) ≡ᶠ .ex b (p ⋏ .ex (cl (A1 b)) (exch (gv (.tm b))))) := by -- ∗11·55
    refine ex_iff F0.rich F0.cc Prd.pr ⟨pc, q_swap tf⟩ (w := p ⋏ .ex (cl (A1 b)) (exch (gv (.tm b)))) ⟨tp, pc, tg⟩ fun w hw => ?_
    refine exPull F0.rich F0.cc pc (qrat_ok hw tp) (u := atx w (exch (gv (.tm b) ⋏ p))) (w := atx w (exch (gv (.tm b)))) (q_at (q_swap tf) hw) (q_at tg hw) fun g hg => ?_
    rw [← open_exch, ← open_exch]
    have e : rat w (atx g (gv (.tm b) ⋏ p)) = (rat w (atx g (gv (.tm b))) ⋏ rat w p) := by
      show (_ ⋏ rat w (atx g p)) = _
      rw [show atx g p = p from fix1 tp (fun _ => rfl) rfl]
    have o1 := qrat_ok hw (q_at (ty_gv (.tm b) rnil) hg); have o2 := qrat_ok hw tp
    rw [e]; exact lin0 (by sig) (by prop)
  have l3 : Pr G Ax (.ex b (p ⋏ .ex (cl (A1 b)) (exch (gv (.tm b)))) ⊃ᶠ .ex b p) := -- ∗10·5
    ex_imp F0.rich F0.cc Prd.pr (u := p ⋏ .ex (cl (A1 b)) (exch (gv (.tm b)))) (w := p) ⟨tp, pc, tg⟩ tp fun w hw => by
      have o1 := qrat_ok hw tp; have o2 : OK G (rat w (.ex (cl (A1 b)) (exch (gv (.tm b))))) := qrat_ok hw (⟨pc, tg⟩ : TY G (rpush b rnil) (.ex (cl (A1 b)) (exch (gv (.tm b)))))
      show Pr G Ax (_ ⋏ _ ⊃ᶠ _); exact lin0 (by sig) (by prop)
  exact s_impT F0.cc (s_iff1 F0.cc (iff_syll F0.cc l1 l2)) l3
/-- **∗37·24**: α ∈ D‘R_∈ .⊃. α ⊂ D‘R. -/
theorem p37_24 (hx : G x = some (cl (A1 a))) : Pr G Ax (DDo (.cs a) (.cs b) (reF a b ∊R) (rat x (gv (.cs a))) ⊃ᶠ allN (A1 a) (nm a x ⊃ᶠ xIn a (uD Ax R))) := by
  have t0 := ty_reF (tyM R); have R' := rER (Ax := Ax) (tyM R); have I := iD (Ax := Ax) R
  have tn := (nmC (Ax := Ax) hx).ty
  have oT : OK G (.all a (nm a x ⊃ᶠ xIn a (uD Ax R))) := ⟨Prd.pr, tn, I.tyx⟩
  refine s_impT F0.cc (s_iff1 F0.cc (kD13 (Ax := Ax) (K := .cs a) (L := .cs b) t0 hx)) ?_ -- ∗33·13
  refine exE F0.rich (cl_pred PrA.pa) oT (u := atx x (rE a b ∊R)) (q_at R'.ty hx) fun y hy => ?_
  show Pr G Ax (rat2 x y (rE a b ∊R) ⊃ᶠ _)
  have cφ := im_cla (Ax := Ax) (K := .tm a) (nmC hy) (relT (tyM R))
  refine s_impT F0.cc (s_iff1 F0.cc (p37_101 (Ax := Ax) R hx hy)) (genC F0.rich Prd.pr (ok_eq1 _ (q_lett (as := A1 a) hx) cφ.ty) (u := nm a x ⊃ᶠ xIn a (uD Ax R)) ⟨tn, I.tyx⟩ fun z hz => ?_) -- ∗37·101
  have m1 := eq1_E (Ax := Ax) (.tm a) (q_lett (as := A1 a) hx) cφ.ty hz -- ∗20·33
  have m2 := k37_1 (Ax := Ax) (K := .tm a) (nmC hy) (relT (tyM R)) hz -- ∗37·1
  have tz : TY G (rpush b rnil) (atx z ∊R) := q_at (tyM R) hz
  have tE : TY G (rpush (cl (A1 b)) rnil) (.ex b (gv (.tm b) ⋏ atx z ∊R)) := ⟨Prd.pr, ty_gv _ _, q_more tz _⟩
  have n1 : Pr G Ax (Im b (nm b y) ∊R z ⊃ᶠ .ex (cl (A1 b)) (.ex b (gv (.tm b) ⋏ atx z ∊R))) := by -- from the case β to (∃β); with the elimination of (∃β) above, ∗11·61
    have k : Pr G Ax (rat y (.ex b (gv (.tm b) ⋏ atx z ∊R)) ⊃ᶠ .ex (cl (A1 b)) (.ex b (gv (.tm b) ⋏ atx z ∊R))) := .exI hy tE (cl_pred PrA.pa)
    have e : rat y (.ex b (gv (.tm b) ⋏ atx z ∊R)) = Im b (nm b y) ∊R z := by
      show RF.ex b (atx y (gv (.tm b)) ⋏ atx y (atx z ∊R)) = _
      rw [show atx y (atx z ∊R) = atx z ∊R from fix1 tz (fun _ => rfl) rfl, show atx y (gv (.tm b)) = nm b y from at_gv _ y]; rfl
    rwa [e] at k
  have m3 : Pr G Ax (Im b (nm b y) ∊R z ⊃ᶠ .ex b (R.xat z)) := s_impT F0.cc n1 (l37_24 tz) -- ∗11·23 . ∗11·55 . ∗10·5
  have m4 : Pr G Ax (rat z (xIn a (uD Ax R)) ≡ᶠ .ex b (R.xat z)) := by
    have k := (I.app).at1 hz; exact iff_syll F0.cc k (iff_rr (⟨Prd.pr, q_at (tyM R) hz⟩ : OK G (.ex b (R.xat z)))) -- ∗33·13
  show Pr G Ax (_ ⊃ᶠ (rat z (nm a x) ⊃ᶠ rat z (xIn a (uD Ax R))))
  exact by5 F0.cc [m1, m2, m3, m4]
end Re

/-! ## 2. Relative products: ∗37·31 to ·37 -/
section Prod
variable (P : Rl G a b) (Q : Rl G b c)
instance {a b : RTy} [Prd a] [Prd b] : Cnv11 G Ax a b := ⟨F0.red PrA.pa ty_CnvF⟩
/-- x(P | Q)z is the same with "xPy" and "yQz" in the function: ∗34·1. -/
theorem prod_prd {x z : Nat} (hx : G x = some a) (hz : G z = some c) : Pr G Ax (rat2 x z ∊(P.prod Q) ≡ᶠ rat2 x z (prd b ∊P ∊Q)) := by
  rw [at_prd (tyM P) (tyM Q)]; exact p34_1 (Ax := Ax) P Q hx hz
/-- S = T .≡. S = T′, if T and T′ are the same at every x and y. -/
theorem eq2_cong {p p' q q' : RF} (hp : TY G (pushN (A2 s t) rnil) p) (hp' : TY G (pushN (A2 s t) rnil) p') (hq : TY G (pushN (A2 s t) rnil) q) (hq' : TY G (pushN (A2 s t) rnil) q')
    (k : ∀ x y, G x = some s → G y = some t → Pr G Ax (rat2 x y (isR K L p) ≡ᶠ rat2 x y (isR K L p'))) (k' : ∀ x y, G x = some s → G y = some t → Pr G Ax (rat2 x y (isR K L q) ≡ᶠ rat2 x y (isR K L q'))) (e : Pr G Ax (eq2 K L p q)) : Pr G Ax (eq2 K L p' q') :=
  .mp e (eq2_I K L hp' hq' (ok_eq2 K L hp hq) fun x y hx hy => by exact by5 F0.cc [eq2_E (Ax := Ax) K L hp hq hx hy, k x y hx hy, k' x y hx hy])
omit [Prd s] [Prd u] in
theorem prd_cong {p p' : RF} {q q' : RF} (hp : TY G (pushN (A2 s t) rnil) p) (hp' : TY G (pushN (A2 s t) rnil) p') (hq : TY G (pushN (A2 t u) rnil) q) (hq' : TY G (pushN (A2 t u) rnil) q')
    (k : ∀ x y, G x = some s → G y = some t → Pr G Ax (rat2 x y p ≡ᶠ rat2 x y p')) (k' : ∀ x y, G x = some t → G y = some u → Pr G Ax (rat2 x y q ≡ᶠ rat2 x y q')) {x z : Nat} (hx : G x = some s) (hz : G z = some u) : Pr G Ax (rat2 x z (prd t p q) ≡ᶠ rat2 x z (prd t p' q')) := by
  rw [at_prd hp hq, at_prd hp' hq']
  refine ex_iff F0.rich F0.cc Prd.pr (u := atx x p ⋏ rat z q) (w := atx x p' ⋏ rat z q') ⟨q_at hp hx, ty_at2 hq hz⟩ ⟨q_at hp' hx, ty_at2 hq' hz⟩ fun y hy => ?_
  show Pr G Ax (rat2 x y p ⋏ rat y (rat z q) ≡ᶠ rat2 x y p' ⋏ rat y (rat z q'))
  rw [open_swap, open_swap]; exact by5 F0.cc [k x y hx hy, k' y z hy hz]
/-- **∗37·34**: (P | Q)_∈ = P_∈ | Q_∈. -/
theorem p37_34 : Pr G Ax (eq2 (.cs a) (.cs c) (reF a c ∊(P.prod Q)) (prd (cl (A1 b)) (rE a b ∊P) (rE b c ∊Q))) := by
  have t := ty_prd (tyM P) (tyM Q); have R2 := prdR (rER (Ax := Ax) (tyM P)) (rER (Ax := Ax) (tyM Q))
  exact eq2_cong (ty_reF t) (ty_reF (tyM (P.prod Q))) R2.ty R2.ty (reF_cong t (tyM (P.prod Q)) fun x z hx hz => iff_comm' F0.cc (prod_prd P Q hx hz)) (fun x z hx hz => iff_rr (ok2 (ty_isR (.cs a) (.cs c) R2.ty) hx hz)) (k37_34 (tyM P) (tyM Q))
/-- **∗37·341**: {Cnv‘(P | Q)}_∈ = (Q̆)_∈ | (P̆)_∈ [∗34·2 . ∗37·34]. -/
theorem p37_341 : Pr G Ax (eq2 (.cs c) (.cs a) (reF c a (cnvM (P.prod Q))) (prd (cl (A1 b)) (rE c b ∊Q.cnv) (rE b a ∊P.cnv))) := by
  have R2 := prdR (rER (Ax := Ax) (tyM Q.cnv)) (rER (Ax := Ax) (tyM P.cnv)); have tC := ty_cnvM (P.prod Q)
  have k : ∀ z x, G z = some c → G x = some a → Pr G Ax (rat2 z x ∊(Q.cnv.prod P.cnv) ≡ᶠ rat2 z x (cnvM (P.prod Q))) := fun z x hz hx => by -- ∗34·2
    rw [show rat2 z x (cnvM (P.prod Q)) = cnvAt (P.prod Q) z x from open_xDy (ty_cnvV _) z x]; exact iff_comm' F0.cc (l2 P Q hz hx)
  exact eq2_cong (ty_reF (tyM (Q.cnv.prod P.cnv))) (ty_reF tC) R2.ty R2.ty (reF_cong (tyM (Q.cnv.prod P.cnv)) tC k) (fun x z hx hz => iff_rr (ok2 (ty_isR (.cs c) (.cs a) R2.ty) hx hz)) (p37_34 (Ax := Ax) Q.cnv P.cnv)
/-- **∗37·37**: (R²)_∈ = (R_∈)² [∗37·34]. -/
theorem p37_37 (R : Rl G a a) : Pr G Ax (eq2 (.cs a) (.cs a) (reF a a ∊R.sq) (prd (cl (A1 a)) (rE a a ∊R) (rE a a ∊R))) := p37_34 (Ax := Ax) R R
end Prod
section Desc
/-- **∗37·35**: (z) . R‘z = P‘Q‘z .⊃. (γ) . R‘‘γ = P‘‘Q‘‘γ. -/
theorem p37_35 (R : Rl G s u) (P : Rl G s t) (Q : Rl G t u) : Pr G Ax (.all u (DDV K (rl K M R) (cmp L (rl K L P) (rl L M Q))) ⊃ᶠ q35 K L M (rl K M R) (rl K L P) (rl L M Q)) := k37_35g (relR K M R) (relR K L P) (relR L M Q)
/-- **∗37·351**: (α) . R‘α = P‘Q‘‘α .⊃. (κ) . R‘‘κ = P‘‘Q‘‘‘κ. -/
theorem p37_351 (R : Rl G s (cl (A1 c))) (P : Rl G s (cl (A1 b))) (Q : Rl G b c) : Pr G Ax (.all (cl (A1 c)) (DDV K (rl K (.cs c) R) (pQ b c (rl K (.cs b) P) ∊Q)) ⊃ᶠ q35 K (.cs b) (.cs c) (rl K (.cs c) R) (rl K (.cs b) P) (rE b c ∊Q)) := k37_351 (relR K _ R) (relR K _ P) (tyM Q)
/-- **∗37·352**: (α) . R‘‘α = P‘Q‘‘α .⊃. (κ) . R‘‘‘κ = P‘‘Q‘‘‘κ. -/
theorem p37_352 (R : Rl G a c) (P : Rl G (cl (A1 a)) (cl (A1 b))) (Q : Rl G b c) : Pr G Ax (.all (cl (A1 c)) (deF a (pQ b c (rl (.cs a) (.cs b) P) ∊Q) (imF c (gv (.tm c)) ∊R)) ⊃ᶠ q35 (.cs a) (.cs b) (.cs c) (rE a c ∊R) (rl (.cs a) (.cs b) P) (rE b c ∊Q)) := k37_352 (tyM R) (relR _ _ P) (tyM Q)
/-- **∗37·353**: (z) . R‘S‘z = P‘Q‘z .⊃. (γ) . R‘‘S‘‘γ = P‘‘Q‘‘γ. -/
theorem p37_353 (R : Rl G s v) (S : Rl G v u) (P : Rl G s t) (Q : Rl G t u) : Pr G Ax (.all u (DDV K (cmp N (rl K N R) (rl N M S)) (cmp L (rl K L P) (rl L M Q))) ⊃ᶠ q353 K L M N (rl K N R) (rl N M S) (rl K L P) (rl L M Q)) := k37_353g (relR K N R) (relR N M S) (relR K L P) (relR L M Q)
/-- **∗37·354**: (α) . R‘S‘α = P‘Q‘‘α .⊃. (κ) . R‘‘S‘‘κ = P‘‘Q‘‘‘κ. -/
theorem p37_354 (R : Rl G s v) (S : Rl G v (cl (A1 c))) (P : Rl G s (cl (A1 b))) (Q : Rl G b c) : Pr G Ax (.all (cl (A1 c)) (DDV K (cmp N (rl K N R) (rl N (.cs c) S)) (pQ b c (rl K (.cs b) P) ∊Q)) ⊃ᶠ q353 K (.cs b) (.cs c) N (rl K N R) (rl N (.cs c) S) (rl K (.cs b) P) (rE b c ∊Q)) := k37_354 (relR K N R) (relR N _ S) (relR K _ P) (tyM Q)
/-- **∗37·355**: (z) . R‘S‘z = P‘‘Q‘z .⊃. (γ) . R‘‘S‘‘γ = P‘‘‘Q‘‘γ. The scope of Q‘z is the equation. -/
theorem p37_355 (R : Rl G (cl (A1 a)) v) (S : Rl G v u) (P : Rl G a b) (Q : Rl G (cl (A1 b)) u) : Pr G Ax (.all u (DVV (.cs a) (cmp N (rl (.cs a) N R) (rl N M S)) (cmp (.cs b) (reF a b ∊P) (rl (.cs b) M Q))) ⊃ᶠ q353 (.cs a) (.cs b) M N (rl (.cs a) N R) (rl N M S) (rE a b ∊P) (rl (.cs b) M Q)) := k37_355 (relR _ N R) (relR N M S) (tyM P) (relR _ M Q)
/-- **∗37·47**: ∃!α .≡. ∃!R‘‘‘α .≡. ∃!R̆‘‘‘α. -/
theorem p37_47 (R : Rl G a a) (κ : Kls G (A1 (cl (A1 a)))) : Pr G Ax ((.ex (cl (A1 a)) (inn (.cs a) κ) ≡ᶠ .ex (cl (A1 a)) (isM (.cs a) (im (cl (A1 a)) (inn (.cs a) κ) (rE a a ∊R)))) ⋏ (.ex (cl (A1 a)) (isM (.cs a) (im (cl (A1 a)) (inn (.cs a) κ) (rE a a ∊R))) ≡ᶠ .ex (cl (A1 a)) (isM (.cs a) (im (cl (A1 a)) (inn (.cs a) κ) (rE a a ∊R.cnv))))) := by
  have l1 := k37_47 (Ax := Ax) (tyM R) κ; have l2 := k37_47 (Ax := Ax) (tyM R.cnv) κ -- (1), (2)
  exact s_and F0.cc l1 (iff_syll F0.cc (iff_comm' F0.cc l1) l2)
/-- **∗37·5**: (β) . P‘‘β = Q‘β .⊃. (κ) . P‘‘‘κ = Q‘‘κ. -/
theorem p37_5 (P : Rl G a b) (Q : Rl G (cl (A1 a)) (cl (A1 b))) : Pr G Ax (.all (cl (A1 b)) (deF a (rl (.cs a) (.cs b) Q) (imF b (gv (.tm b)) ∊P)) ⊃ᶠ q5 (.cs a) (.cs b) (rE a b ∊P) (rl (.cs a) (.cs b) Q)) := k37_5 (tyM P) Q.ty
end Desc

/-! ## 3. E!!R‘‘β: ∗37·104, ·6 to ·69 -/
section Six
variable (R S : Rl G s t) (α : Kls G (A1 s)) (β : Kls G (A1 t))
/-- **∗37·104**: E!!R‘‘β .≡: y ∈ β .⊃ᵧ. E!R‘y [∗4·2 . (∗37·05)]. -/
theorem p37_104 : Pr G Ax (EE K t (inn L β) (rl K L R) ≡ᶠ .all t (inn L β ⊃ᶠ EV K (rl K L R))) := iff_rr (ok_EE K (claM (Ax := Ax) L β).ty (relR (Ax := Ax) K L R).ty)
/-- **∗37·6**: E!!R‘‘β .⊃. R‘‘β = x̂{(∃y) . y ∈ β . x = R‘y}. -/
theorem p37_6 : Pr G Ax (EE K t (inn L β) (rl K L R) ⊃ᶠ eq1 K (im t (inn L β) (rl K L R)) (im t (inn L β) (eqV K (rl K L R)))) := k37_6 (claM L β) (relR K L R)
/-- **∗37·601**: (x) . E!R‘x .⊃. R‘‘V = x̂{(∃y) . x = R‘y}. -/
theorem p37_601 (R : Rl G s b) : Pr G Ax (.all b (EV K (rl K (.tm b) R)) ⊃ᶠ eq1 K (im b (inn (.tm b) (𝐕 : Kls G (A1 b))) (rl K (.tm b) R)) (.ex b (eqV K (rl K (.tm b) R)))) :=
  k37_601 (claM (.tm b) 𝐕) (fun _ hy => .mp (p24_104 (as := A1 b)) (QTrace.inst (Ax := Ax) hy (tyM (𝐕 : Kls G (A1 b))) Prd.pr)) (relR K _ R)
/-- **∗37·61**: E!!R‘‘β .⊃:. R‘‘β ⊂ α .≡: y ∈ β .⊃ᵧ. R‘y ∈ α. -/
theorem p37_61 : Pr G Ax (EE K t (inn L β) (rl K L R) ⊃ᶠ (sb s (isM K (im t (inn L β) (rl K L R))) (inn K α) ≡ᶠ .all t (inn L β ⊃ᶠ DV K (rl K L R) (inn K α)))) := k37_63a (claM L β) (relR K L R) (claM K α)
/-- **∗37·62**: E!R‘y . y ∈ α .⊃. R‘y ∈ R‘‘α. -/
theorem p37_62 (hy : G y = some t) : Pr G Ax (rat y (EV K (rl K L R)) ⋏ rat y (inn L β) ⊃ᶠ rat y (DV K (rl K L R) (isM K (im t (inn L β) (rl K L R))))) := k37_62 (claM L β) (relR K L R) hy
/-- **∗37·63**: E!!R‘‘α .⊃:. x ∈ R‘‘α .⊃ₓ. ψx :≡: y ∈ α .⊃ᵧ. ψ(R‘y). -/
theorem p37_63 (h : TY G (rpush s rnil) ψ) : Pr G Ax (EE K t (inn L β) (rl K L R) ⊃ᶠ (sb s (isM K (im t (inn L β) (rl K L R))) (op1 K ψ) ≡ᶠ .all t (inn L β ⊃ᶠ DV K (rl K L R) (op1 K ψ)))) := k37_63a (claM L β) (relR K L R) (op1_same K h)
/-- **∗37·64**: E!!R‘‘α .⊃: (∃y) . y ∈ α . ψ(R‘y) .≡. (∃x) . x ∈ R‘‘α . ψx. -/
theorem p37_64 (h : TY G (rpush s rnil) ψ) : Pr G Ax (EE K t (inn L β) (rl K L R) ⊃ᶠ (.ex t (inn L β ⋏ DV K (rl K L R) (op1 K ψ)) ≡ᶠ .ex s (isM K (im t (inn L β) (rl K L R)) ⋏ op1 K ψ))) := k37_64 (claM L β) (relR K L R) (op1_same K h)
/-- "y ∈ R̆‘‘α ∩ β", "yR̆x" being given by r. -/
def cap65 (K : Kd s) (L : Kd t) (p q r : RF) : RF := isM L (isM L (im s (isM K p) r) ⋏ isM L q)
omit [Prd s] [Prd t] in
theorem at_flip (x y : Nat) (r : RF) : rat2 y x (exch r) = rat2 x y r := by show rat x (atx y (exch r)) = _; rw [ex_at, open_swap]
omit [Prd s] [Prd t] in
/-- r′ is a relation if it is the same as one at every x and y. -/
theorem Rela.of (hr : Rela G Ax K L r) (hq : TY G (pushN (A2 s t) rnil) q) (k : ∀ x y, G x = some s → G y = some t → Pr G Ax (rat2 x y q ≡ᶠ rat2 x y r)) : Rela G Ax K L q :=
  ⟨hq, fun x x' y hx hx' hy => by exact by5 F0.cc [hr.ex.1 x x' y hx hx' hy, k x y hx hy, k x' y hx' hy], fun x y y' hx hy hy' => by exact by5 F0.cc [hr.ex.2 x y y' hx hy hy', k x y hx hy, k x y' hx hy']⟩
/-- What ∗37·65 asks of R̆‘‘α ∩ β. -/
theorem cap65_ok (hr : Rela G Ax K L r) (hq : TY G (pushN (A2 t s) rnil) q) (k : ∀ x y, G x = some s → G y = some t → Pr G Ax (rat2 y x q ≡ᶠ rat2 x y r)) :
    Cla G Ax L (cap65 K L α.f β.f q) ∧ ∀ y, G y = some t → Pr G Ax (rat y (cap65 K L α.f β.f q) ≡ᶠ .ex s (inn K α ⋏ rat y r) ⋏ rat y (inn L β)) := by
  have Rq : Rela G Ax L K q := hr.flip.of hq fun y x hy hx => by rw [at_flip]; exact k x y hx hy
  have cα := claM (Ax := Ax) K α; have c1 := im_cla (Ax := Ax) cα Rq; have cβ := claM (Ax := Ax) L β; have c2 := (mCla (Ax := Ax) c1).and cβ
  refine ⟨mCla c2, fun y hy => ?_⟩
  have m1 : Pr G Ax (rat y (cap65 K L α.f β.f q) ≡ᶠ rat y (isM L (im s (inn K α) q)) ⋏ rat y (inn L β)) := isM_3 (Ax := Ax) L c2.ty c2.ex hy -- ∗22·33
  have m2 := k37_1 (Ax := Ax) cα Rq hy
  have m3 : Pr G Ax (Im s (inn K α) q y ≡ᶠ .ex s (inn K α ⋏ rat y r)) := ex_iff F0.rich F0.cc Prd.pr (u := inn K α ⋏ atx y q) (w := inn K α ⋏ rat y r) ⟨cα.ty, q_at hq hy⟩ ⟨cα.ty, ty_at2 hr.ty hy⟩ fun x hx => by
    show Pr G Ax (rat x (inn K α) ⋏ rat2 y x q ≡ᶠ rat x (inn K α) ⋏ rat x (rat y r)); rw [open_swap]
    have o := qrat_ok hx cα.ty; exact by5 F0.cc [k x y hx hy]
  have o := qrat_ok hy cβ.ty
  exact by5 F0.cc [m1, m2, m3]
/-- "yR̆x": x̂ŷ(yRx) at y and x. -/
abbrev rcv (K : Kd s) (L : Kd t) (R : Rl G s t) : RF := isR L K (exch (rl K L R))
theorem rcv_at {x y : Nat} (hx : G x = some s) (hy : G y = some t) : Pr G Ax (rat2 y x (rcv K L R) ≡ᶠ rat2 x y (rl K L R)) := by
  have R' := (relR (Ax := Ax) K L R).flip; have k := isR_3 (Ax := Ax) L K R'.ty R'.ex hy hx; rwa [at_flip] at k
/-- **∗37·65**: E!!R‘‘β . α ⊂ R‘‘β .⊃. α = R‘‘(R̆‘‘α ∩ β). -/
theorem p37_65 : Pr G Ax (EE K t (inn L β) (rl K L R) ⋏ sb s (inn K α) (isM K (im t (inn L β) (rl K L R))) ⊃ᶠ eq1 K α.f (im t (cap65 K L α.f β.f (rcv K L R)) (rl K L R))) := by
  have h := cap65_ok (Ax := Ax) α β (relR K L R) (ty_isR L K (relR (Ax := Ax) K L R).flip.ty) fun x y hx hy => rcv_at R hx hy
  exact k37_65 (claM L β) (relR K L R) α.ty h.1 h.2
/-- **∗37·66**: E!!R‘‘β .⊃: α ⊂ R‘‘β .≡. (∃γ) . γ ⊂ β . α = R‘‘γ. -/
theorem p37_66 : Pr G Ax (EE K t (inn L β) (rl K L R) ⊃ᶠ (sb s (inn K α) (isM K (im t (inn L β) (rl K L R))) ≡ᶠ ex66 K L α.f (inn L β) (rl K L R))) := k37_66 (claM L β) (relR K L R) α.ty
/-- **∗37·69**: y ∈ β .⊃ᵧ. R‘y = S‘y :⊃. R‘‘β = S‘‘β. -/
theorem p37_69 : Pr G Ax (.all t (inn L β ⊃ᶠ DDV K (rl K L R) (rl K L S)) ⊃ᶠ eq1 K (im t (inn L β) (rl K L R)) (im t (inn L β) (rl K L S))) := k37_69 (claM L β) (relR K L R) (relR K L S)
end Six
section Two
variable (γ : Kls G (A1 u))
/-- **∗37·67**: z ∈ γ .⊃ᵤ. E!R‘S‘z :⊃. R‘‘S‘‘γ = x̂{(∃z) . z ∈ γ . x = R‘S‘z}. -/
theorem p37_67 (R : Rl G s t) (S : Rl G t u) : Pr G Ax (.all u (inn M γ ⊃ᶠ EV K (cmp L (rl K L R) (rl L M S))) ⊃ᶠ eq1 K (im t (isM L (im u (inn M γ) (rl L M S))) (rl K L R)) (im u (inn M γ) (eqV K (cmp L (rl K L R) (rl L M S))))) := k37_67 (claM M γ) (relR K L R) (relR L M S)
/-- **∗37·68**: z ∈ γ .⊃ᵤ. P‘Q‘z = R‘z :⊃. P‘‘Q‘‘γ = R‘‘γ. -/
theorem p37_68 (P : Rl G s t) (Q : Rl G t u) (R : Rl G s u) : Pr G Ax (.all u (inn M γ ⊃ᶠ DDV K (cmp L (rl K L P) (rl L M Q)) (rl K M R)) ⊃ᶠ eq1 K (im t (isM L (im u (inn M γ) (rl L M Q))) (rl K L P)) (im u (inn M γ) (rl K M R))) := k37_68 (claM M γ) (relR K L P) (relR L M Q) (relR K M R)
end Two
end J
end M3

#print axioms M3.p37_101
#print axioms M3.p37_102
#print axioms M3.p37_103
#print axioms M3.p37_11
#print axioms M3.p37_111
#print axioms M3.p37_12
#print axioms M3.p37_131
#print axioms M3.p37_14
#print axioms M3.claD
#print axioms M3.claI
#print axioms M3.kD13
#print axioms M3.kI13
#print axioms M3.eq1_all
#print axioms M3.claX
#print axioms M3.ex101
#print axioms M3.p37_23
#print axioms M3.inCls
#print axioms M3.p37_231
#print axioms M3.l37_24
#print axioms M3.p37_24
#print axioms M3.prod_prd
#print axioms M3.eq2_cong
#print axioms M3.prd_cong
#print axioms M3.p37_34
#print axioms M3.p37_341
#print axioms M3.p37_37
#print axioms M3.p37_35
#print axioms M3.p37_351
#print axioms M3.p37_352
#print axioms M3.p37_353
#print axioms M3.p37_354
#print axioms M3.p37_355
#print axioms M3.p37_47
#print axioms M3.p37_5
#print axioms M3.p37_104
#print axioms M3.p37_6
#print axioms M3.p37_601
#print axioms M3.p37_61
#print axioms M3.p37_62
#print axioms M3.p37_63
#print axioms M3.p37_64
#print axioms M3.at_flip
#print axioms M3.Rela.of
#print axioms M3.cap65_ok
#print axioms M3.rcv_at
#print axioms M3.p37_65
#print axioms M3.p37_66
#print axioms M3.p37_69
#print axioms M3.p37_67
#print axioms M3.p37_68
