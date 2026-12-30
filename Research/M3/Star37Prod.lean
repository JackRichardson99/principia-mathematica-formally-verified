import Research.M3.Star37
/-
∗37, plural descriptive functions (pp. 293–310): R‘‘β and the relative product, ∗37·3 to ·302, ·32 to ·33, ·36, ·38, ·39, ·8 to ·82.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- {sg‘R}‘y = x̂(xRy), and x̂(xRy) = K: then {sg‘R}‘y = K. -/
theorem sgY_to [P0 : PrA (A2 a b)] [Pc : PrA (A2 c d)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [_Py : PrA (Ys a b c d)] [_E0 : Cal G Ax (A2 c d)] [Ea : Cal G Ax (A1 a)] [_Ex : Cal G Ax (Xs a b)] [_Ey : Cal G Ax (Ys a b c d)] (W : Arr G Ax a b c d) [_w : Sg11 W] (R : Rl G c d) [_r : RdC Ax R] {y : Nat} (hy : G y = some b) [t : RdC Ax ((W.obj R).sec y hy)] (K : Kls G (A1 a))
    (l1 : Pr G Ax (SgY W R y (isK ((W.obj R).sec y hy)))) (l2 : Pr G Ax ((W.obj R).sec y hy ≐ K)) : Pr G Ax (SgY W R y (isK K)) :=
  have k : Pr G Ax (IsCS id (A1 a) (sgY W R y) (rat y (W.obj R).f)) := by_iff Ea.cc (iff_mp' Ea.cc l1 (g20_59 (Lid Ax) (ty_sgY W R hy) ((W.obj R).sec y hy).ty t.red)) (g30_3 (Lid Ax) (ty_sgY W R hy) ((W.obj R).sec y hy).ty t.red)
  iff_mp' Ea.cc l2 (putS_eq (Lid Ax) (ty_sgY W R hy) ((W.obj R).sec y hy).ty t.red k K.ty)

/-- {sg‘R}‘y = K .≡. x̂(xRy) = K, for sg, gs and R⃗ (∗32·23). -/
theorem sgY_iff [P0 : PrA (A2 a b)] [Pc : PrA (A2 c d)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Py : PrA (Ys a b c d)] [E0 : Cal G Ax (A2 c d)] [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] [Ey : Cal G Ax (Ys a b c d)] (W : Arr G Ax a b c d) [w : Sg11 W] (R : Rl G c d) [r : RdC Ax R] {y : Nat} (hy : G y = some b) [t : RdC Ax (sect (W.obj R))] [u : Sec1 Ax (W.obj R)] (K : Kls G (A1 a)) :
    Pr G Ax (SgY W R y (isK K) ≡ᶠ (W.obj R).sec y hy ≐ K) :=
  putS_eq (Lid Ax) (ty_sgY W R hy) ((W.obj R).sec y hy).ty (u.at_ y hy).red (sgY_all W R hy) K.ty
theorem ref_iff [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] (R : Rl G a b) {y : Nat} (hy : G y = some b) [t : RdC Ax (sect R)] [u : Sec1 Ax R] (K : Kls G (A1 a)) : Pr G Ax (RefD R y (isK K) ≡ᶠ R.sec y hy ≐ K) :=
  putS_eq (Lid Ax) (ty_refV R hy) (R.sec y hy).ty (u.at_ y hy).red (q13_all R hy) K.ty
/-- R⃗ = S⃗ .⊃. x̂(xRy) = x̂(xSy), by the lines of ∗32·14 (∗11·2, ∗20·15), which PM pass over. -/
theorem arr_at [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] (P Q : Rl G a b) [RdC Ax (sect P)] [RdC Ax (sect Q)] [s : Sec1 Ax P] [s' : Sec1 Ax Q] {y : Nat} (hy : G y = some b) : Pr G Ax (eqRef (sect P) (sect Q) ⊃ᶠ P.sec y hy ≐ Q.sec y hy) :=
  haveI := s.at_ y hy
  s_impT Ea.cc (s_iff1 Ea.cc (q14 P Q)) (s_impT Ea.cc (at_y (Ax := Ax) hy (tyI (as := A2 a b) P.ty Q.ty)).2 (s_iff1 Ea.cc (k20_15 (P.sec y hy) (Q.sec y hy))))

/-! ## 3. The relative product: ∗37·3 to ·302, ·32 to ·33, ·36, ·38, ·39 -/
section Dp
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [Q0 : PrA (A2 b a)] [Q1 : PrA (A2 c b)] [Q2 : PrA (A2 c a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Pc : PrA (A1 c)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b c)] [E2 : Cal G Ax (A2 a c)] [E1' : Cal G Ax (A2 c b)] [E2' : Cal G Ax (A2 c a)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Ec : Cal G Ax (A1 c)]
  [M0 : Img11 G Ax a b] [M1 : Img11 G Ax b c] [M2 : Img11 G Ax a c] [W : Prod11 G Ax a b c] (P : Rl G a b) (Q : Rl G b c) (R : Rl G a c) (γ : Kls G (A1 c)) [r : RdC Ax P] [s : RdC Ax Q] [t : RdC Ax R]
omit Q0 Q2 E0 E1 E1' E2' Ec in
/-- **∗37·33**: (P | Q)‘‘γ = P‘‘Q‘‘γ. -/
theorem p37_33 : Pr G Ax (P.prod Q “ γ ≐ P “ Q “ γ) := klAt _ _ fun x hx => by -- ∗10·11 . ∗20·43, let go by p. 272
  have rich := Ea.rich; have cc := Ea.cc; have pb := P0.pa.2.1; have pc := P1.pa.2.1
  have tP : TY G (rpush b rnil) (atx x ∊P) := q_at (tyM P) hx; have tQ := tyM Q; have tγ := tyM γ
  have l1 := p37_1 (Ax := Ax) (P.prod Q) γ hx -- ∗37·1
  -- (∃z) . z ∈ γ . x(P | Q)z .≡. (∃z,y) . z ∈ γ . xPy . yQz: ∗34·1 . ∗11·55
  have t2 : TY G (rpush b (rpush c rnil)) (rshift ∊γ ⋏ lift1 (atx x ∊P) ⋏ exch ∊Q) := ⟨q_shift tγ b, q_lift tP c, q_swap tQ⟩
  have l2 : Pr G Ax (Im c ∊γ ∊(P.prod Q) x ≡ᶠ .ex c (.ex b (rshift ∊γ ⋏ lift1 (atx x ∊P) ⋏ exch ∊Q))) := by
    refine ex_iff rich cc pc (ty_Im hx tγ (tyM (P.prod Q))) (w := .ex b (rshift ∊γ ⋏ lift1 (atx x ∊P) ⋏ exch ∊Q)) ⟨pb, t2⟩ fun z hz => ?_
    have m := p34_1 (Ax := Ax) P Q hx hz
    have tT := ty_Th (a := a) (c := c) hx hz (tyM P) tQ
    have m1 : Pr G Ax (rat z ∊γ ⋏ .ex b (atx x ∊P ⋏ rat z ∊Q) ≡ᶠ .ex b (rshift (rat z ∊γ) ⋏ atx x ∊P ⋏ rat z ∊Q)) := cite10_35 (Ax := Ax) rich cc pb (qrat_ok hz tγ) tT
    show Pr G Ax (rat z ∊γ ⋏ rat2 x z ∊(P.prod Q) ≡ᶠ .ex b (atx z (rshift ∊γ) ⋏ atx z (lift1 (atx x ∊P)) ⋏ atx z (exch ∊Q)))
    rw [show atx z (rshift ∊γ) = rshift (rat z ∊γ) from under_shift _ _, show atx z (exch ∊Q) = rat z ∊Q from exch_at (a := b) ∊Q z,
      show atx z (lift1 (atx x ∊P)) = atx x ∊P from (by rw [lift_one tP]; exact fix1 tP (fun _ => rfl) rfl)]
    have o := qrat_ok hz tγ
    have m : Pr G Ax (rat2 x z ∊(P.prod Q) ≡ᶠ .ex b (atx x ∊P ⋏ rat z ∊Q)) := m
    exact by5 cc [m, m1]
  have l3 := ex11_2 (Ax := Ax) (P0 := Q1) rich cc t2 -- ∗11·23
  have e : exch (rshift ∊γ ⋏ lift1 (atx x ∊P) ⋏ exch ∊Q) = (∊γ ⋏ rshift (atx x ∊P) ⋏ ∊Q) := by
    show RF.conj (exch _) (RF.conj (exch (lift1 _)) (exch (exch _))) = _
    rw [lift_one tP, exch_one tP, exch2, exch_sh tγ]
  rw [e] at l3
  have t4 : TY G (pushN (A2 b c) rnil) (∊γ ⋏ rshift (atx x ∊P) ⋏ ∊Q) := ⟨q_more tγ _, q_shift tP c, tQ⟩
  have l4 : Pr G Ax (.ex b (.ex c (∊γ ⋏ rshift (atx x ∊P) ⋏ ∊Q)) ≡ᶠ Im b ∊(Q “ γ) ∊P x) := by -- ∗11·55 . ∗37·1
    refine ex_iff rich cc pb (u := .ex c (∊γ ⋏ rshift (atx x ∊P) ⋏ ∊Q)) ⟨pc, t4⟩ (ty_Im hx (tyM _) (tyM P)) fun y hy => ?_
    have oP := ok2 (tyM P) hx hy
    show Pr G Ax (.ex c (atx y ∊γ ⋏ atx y (rshift (atx x ∊P)) ⋏ atx y ∊Q) ≡ᶠ rat y ∊(Q “ γ) ⋏ rat2 x y ∊P)
    rw [show atx y ∊γ = ∊γ from fix1 tγ (fun _ => rfl) rfl, show atx y (rshift (atx x ∊P)) = rshift (rat2 x y ∊P) from under_shift _ _]
    have m1 : Pr G Ax (.ex c (∊γ ⋏ rshift (rat2 x y ∊P) ⋏ atx y ∊Q) ≡ᶠ rat2 x y ∊P ⋏ .ex c (∊γ ⋏ atx y ∊Q)) := exPull rich cc pc oP (u := ∊γ ⋏ rshift (rat2 x y ∊P) ⋏ atx y ∊Q) ⟨tγ, q_shift oP c, q_at tQ hy⟩ (ty_Im hy tγ tQ) fun z hz => by
      have o1 := qrat_ok hz tγ; have o2 := ok2 tQ hy hz
      show Pr G Ax (rat z ∊γ ⋏ rat z (rshift _) ⋏ rat2 y z ∊Q ≡ᶠ rat2 x y ∊P ⋏ rat z ∊γ ⋏ rat2 y z ∊Q)
      rw [ratShift]; exact lin0 (by sig) (by prop)
    have m2 : Pr G Ax (rat y ∊(Q “ γ) ≡ᶠ .ex c (∊γ ⋏ atx y ∊Q)) := p37_1 (Ax := Ax) Q γ hy
    exact by5 cc [m1, m2]
  exact iff_syll cc l1 (iff_syll cc l2 (iff_syll cc l3 (iff_syll cc l4 (iff_comm' cc (p37_1 (Ax := Ax) P (Q “ γ) hx))))) -- ∗37·1
/-! ### ∗37·3, ·301 -/
section
variable [Xb : PrA (Xs b c)] [X2 : PrA (Xs a c)] [V2 : PrA (Ys a c a c)] [Fb : Cal G Ax (Xs b c)] [Fx : Cal G Ax (Xs a c)] [K1 : Arr11 G Ax b c] [K2 : Arr11 G Ax a c] [Vw : Cal G Ax (Ys a c a c)] [S2 : Sg11 (wR (G := G) (Ax := Ax) (a := a) (b := c))]
omit Q1 Pc E1' Ec M1 in
theorem rdRef (Q : Rl G b c) [RdC Ax Q] {z : Nat} (hz : G z = some c) : Fa G Ax (A1 b) (∊(Q.hat.sec z hz) ≡ᶠ inRef Q.hat z) := mkF (fc (rIs (Ax := Ax) Q.hat hz).mem f0) (tyI (tyM _) (ty_inRef Q.hat hz)) (by tauto5)
omit Q1 Pc E1' Ec M1 in
omit Q0 Q2 E2' M2 in
/-- **∗37·3**: {sg‘(P | Q)}‘z = P‘‘Q⃗‘z. -/
theorem p37_3 {z : Nat} (hz : G z = some c) : Pr G Ax (SgY (sgW G Ax a c) (P.prod Q) z (isK (imgK (ty_inRef Q.hat hz) (tyM P)))) := by
  have rich := Ea.rich; have cc := Ea.cc; have pb := P0.pa.2.1
  haveI : RdC Ax (imgK (ty_inRef Q.hat hz) (tyM P)) := rd_img P (rdRef Q hz)
  haveI : RdC Ax (((sgW G Ax a c).obj (P.prod Q)).sec z hz) := (inferInstance : Sec1 Ax ((sgW G Ax a c).obj (P.prod Q))).at_ z hz
  have l1 : Pr G Ax (SgY (sgW G Ax a c) (P.prod Q) z (isK (((sgW G Ax a c).obj (P.prod Q)).sec z hz))) := sgY_13 (sgW G Ax a c) (P.prod Q) hz -- ∗32·23·13
  have l2 : Pr G Ax (((sgW G Ax a c).obj (P.prod Q)).sec z hz ≐ imgK (ty_inRef Q.hat hz) (tyM P)) := klAt _ _ fun x hx => by -- uncited: ∗20·15
    have m0 : Pr G Ax (rat x ∊(((sgW G Ax a c).obj (P.prod Q)).sec z hz) ≡ᶠ rat x (rat z ∊(P.prod Q))) := (f20_3 (((sgW G Ax a c).obj (P.prod Q)).sec z hz)).at1 hx
    rw [open_swap] at m0
    have m1 : Pr G Ax (rat2 x z ∊(P.prod Q) ≡ᶠ .ex b (atx x ∊P ⋏ rat z ∊Q)) := p34_1 (Ax := Ax) P Q hx hz -- ∗34·1
    have m2 : Pr G Ax (.ex b (atx x ∊P ⋏ rat z ∊Q) ≡ᶠ Im b (inRef Q.hat z) ∊P x) := by -- ∗32·18, under (∃y)
      refine ex_iff rich cc pb ⟨q_at (tyM P) hx, qtyped_apply (open_maps hz) (tyM Q)⟩ (ty_Im hx (ty_inRef Q.hat hz) (tyM P)) fun y hy => ?_
      have m : Pr G Ax (RrD Q z (inAt b y) ≡ᶠ rat2 y z ∊Q) := p32_18 (Ax := Ax) Q hy hz
      show Pr G Ax (rat2 x y ∊P ⋏ rat y (rat z ∊Q) ≡ᶠ rat y (xIn b (refV Q.hat z)) ⋏ rat2 x y ∊P)
      rw [open_xIn (ty_refV Q.hat hz), open_swap]
      have o := ok2 (tyM P) hx hy
      have g : Pr G Ax (rat2 x y ∊P ⋏ rat2 y z ∊Q ≡ᶠ RrD Q z (inAt b y) ⋏ rat2 x y ∊P) := by5 cc [m]
      exact g
    have m3 := imgK_at (Ax := Ax) hx (ty_inRef Q.hat hz) (tyM P) -- (∗37·01), with ∗20·3
    exact iff_syll cc m0 (iff_syll cc m1 (iff_syll cc m2 (iff_comm' cc m3)))
  exact sgY_to (sgW G Ax a c) (P.prod Q) hz _ l1 l2
end
section
variable [Xb : PrA (Xs b a)] [X2 : PrA (Xs c a)] [V2 : PrA (Ys c a a c)] [Fb : Cal G Ax (Xs b a)] [Fx : Cal G Ax (Xs c a)] [Vw : Cal G Ax (Ys c a a c)] [D0 : Cal G Ax (A2 b a)] [K1 : Arr11 G Ax b a] [K2 : Arr11 G Ax c a] [C0 : Conv11 G Ax a b] [C1 : Conv11 G Ax b c] [C2 : Conv11 G Ax a c] [M1' : Img11 G Ax c b] [S2 : Sg11 (wL (G := G) (Ax := Ax) (a := a) (b := c))]
omit Pa E0 Ea M0 D0 in
theorem rdRef' (P : Rl G a b) [RdC Ax P] {x : Nat} (hx : G x = some a) : Fa G Ax (A1 b) (∊(P.cnv.sec x hx) ≡ᶠ inRef P.cnv x) := mkF (fc (rIs (Ax := Ax) P.cnv hx).mem f0) (tyI (tyM _) (ty_inRef P.cnv hx)) (by tauto5)
omit E0 M0 D0 in
omit E1 E2' M1 M2 in
/-- **∗37·301**: {gs‘(P | Q)}‘x = Q̆‘‘P⃖‘x. "Similar proof." -/
theorem p37_301 {x : Nat} (hx : G x = some a) : Pr G Ax (SgY (gsW G Ax a c) (P.prod Q) x (isK (imgK (ty_inRef P.cnv hx) (tyM Q.cnv)))) := by
  have rich := Ea.rich; have cc := Ea.cc; have pb := P0.pa.2.1
  haveI : RdC Ax (imgK (ty_inRef P.cnv hx) (tyM Q.cnv)) := rd_img Q.cnv (rdRef' P hx)
  haveI : RdC Ax (((gsW G Ax a c).obj (P.prod Q)).sec x hx) := (inferInstance : Sec1 Ax ((gsW G Ax a c).obj (P.prod Q))).at_ x hx
  have l1 : Pr G Ax (SgY (gsW G Ax a c) (P.prod Q) x (isK (((gsW G Ax a c).obj (P.prod Q)).sec x hx))) := sgY_13 (gsW G Ax a c) (P.prod Q) hx -- ∗32·231·131
  have l2 : Pr G Ax (((gsW G Ax a c).obj (P.prod Q)).sec x hx ≐ imgK (ty_inRef P.cnv hx) (tyM Q.cnv)) := klAt _ _ fun z hz => by
    have m0 : Pr G Ax (rat z ∊(((gsW G Ax a c).obj (P.prod Q)).sec x hx) ≡ᶠ rat z (rat x (P.prod Q).cnv.f)) := (f20_3 (((gsW G Ax a c).obj (P.prod Q)).sec x hx)).at1 hz
    rw [open_swap] at m0
    rw [show rat2 z x (P.prod Q).cnv.f = rat2 x z ∊(P.prod Q) from cv_at (P.prod Q) z x] at m0
    have m1 : Pr G Ax (rat2 x z ∊(P.prod Q) ≡ᶠ .ex b (atx x ∊P ⋏ rat z ∊Q)) := p34_1 (Ax := Ax) P Q hx hz -- ∗34·1
    have m2 : Pr G Ax (.ex b (atx x ∊P ⋏ rat z ∊Q) ≡ᶠ Im b (inRef P.cnv x) ∊Q.cnv z) := by -- ∗32·181, under (∃y); uncited: ∗31·11
      refine ex_iff rich cc pb ⟨q_at (tyM P) hx, qtyped_apply (open_maps hz) (tyM Q)⟩ (ty_Im hz (ty_inRef P.cnv hx) (tyM Q.cnv)) fun y hy => ?_
      have m : Pr G Ax (RlD P x (inAt b y) ≡ᶠ rat2 x y ∊P) := p32_181 (Ax := Ax) P hx hy
      show Pr G Ax (rat2 x y ∊P ⋏ rat y (rat z ∊Q) ≡ᶠ rat y (xIn b (refV P.cnv x)) ⋏ rat2 z y ∊Q.cnv)
      rw [open_xIn (ty_refV P.cnv hx), open_swap]
      have g : Pr G Ax (rat2 x y ∊P ⋏ rat2 y z ∊Q ≡ᶠ RlD P x (inAt b y) ⋏ rat2 z y ∊Q.cnv) := by5 cc [m, p31_11 (Ax := Ax) Q hz hy]
      exact g
    have m3 := imgK_at (Ax := Ax) hz (ty_inRef P.cnv hx) (tyM Q.cnv)
    exact iff_syll cc m0 (iff_syll cc m1 (iff_syll cc m2 (iff_comm' cc m3)))
  exact sgY_to (gsW G Ax a c) (P.prod Q) hx _ l1 l2
end
section
variable [Xb : PrA (Xs b c)] [X2 : PrA (Xs a c)] [V2 : PrA (Ys a c a c)] [Fb : Cal G Ax (Xs b c)] [Fx : Cal G Ax (Xs a c)] [K1 : Arr11 G Ax b c] [K2 : Arr11 G Ax a c] [Vw : Cal G Ax (Ys a c a c)] [S2 : Sg11 (wR (G := G) (Ax := Ax) (a := a) (b := c))]
  [Xb' : PrA (Xs b a)] [X2' : PrA (Xs c a)] [V2' : PrA (Ys c a a c)] [Fb' : Cal G Ax (Xs b a)] [Fx' : Cal G Ax (Xs c a)] [Vw' : Cal G Ax (Ys c a a c)] [D0 : Cal G Ax (A2 b a)] [K1' : Arr11 G Ax b a] [K2' : Arr11 G Ax c a] [C0 : Conv11 G Ax a b] [C1 : Conv11 G Ax b c] [C2 : Conv11 G Ax a c] [M1' : Img11 G Ax c b] [S2' : Sg11 (wL (G := G) (Ax := Ax) (a := a) (b := c))]
omit M1 D0 in
omit E2' M2 in
/-- **∗37·302** [∗37·3·301 . ∗32·23·231·16]: R = P | Q .⊃. R⃗‘z = P‘‘Q⃗‘z . R⃖‘x = Q̆‘‘P⃖‘x. -/
theorem p37_302 {x z : Nat} (hx : G x = some a) (hz : G z = some c) : Pr G Ax (R ≐ P.prod Q ⊃ᶠ RrD R z (isK (imgK (ty_inRef Q.hat hz) (tyM P))) ⋏ RlD R x (isK (imgK (ty_inRef P.cnv hx) (tyM Q.cnv)))) := by
  let K := imgK (ty_inRef Q.hat hz) (tyM P); let L := imgK (ty_inRef P.cnv hx) (tyM Q.cnv)
  have l3 : Pr G Ax ((P.prod Q).hat.sec z hz ≐ K) := by_iff Ea.cc (p37_3 (Ax := Ax) P Q hz) (sgY_iff (sgW G Ax a c) (P.prod Q) hz K) -- ∗37·3 . ∗32·23
  have l4 : Pr G Ax ((P.prod Q).cnv.sec x hx ≐ L) := by_iff Ea.cc (p37_301 (Ax := Ax) P Q hx) (sgY_iff (gsW G Ax a c) (P.prod Q) hx L) -- ∗37·301 . ∗32·231
  haveI : RdC Ax (R.hat.sec z hz) := (inferInstance : Sec1 Ax R.hat).at_ z hz
  haveI : RdC Ax (R.cnv.sec x hx) := (inferInstance : Sec1 Ax R.cnv).at_ x hx
  haveI : RdC Ax ((P.prod Q).hat.sec z hz) := (inferInstance : Sec1 Ax (P.prod Q).hat).at_ z hz
  haveI : RdC Ax ((P.prod Q).cnv.sec x hx) := (inferInstance : Sec1 Ax (P.prod Q).cnv).at_ x hx
  haveI : RdC Ax K := rd_img P (rdRef Q hz)
  haveI : RdC Ax L := rd_img Q.cnv (rdRef' P hx)
  have l1 := p32_16 (Ax := Ax) R (P.prod Q) -- ∗32·16
  have l5 : Pr G Ax (eqRef R.arr (P.prod Q).arr ⊃ᶠ R.hat.sec z hz ≐ (P.prod Q).hat.sec z hz) := arr_at R.hat (P.prod Q).hat hz -- uncited
  have l6 : Pr G Ax (eqRef R.arl (P.prod Q).arl ⊃ᶠ R.cnv.sec x hx ≐ (P.prod Q).cnv.sec x hx) := arr_at R.cnv (P.prod Q).cnv hx
  have r1 : Pr G Ax (RrD R z (isK K) ≡ᶠ R.hat.sec z hz ≐ K) := ref_iff R.hat hz K
  have r2 : Pr G Ax (RlD R x (isK L) ≡ᶠ R.cnv.sec x hx ≐ L) := ref_iff R.cnv hx L
  have j1 := eqJoin (Ax := Ax) (R.hat.sec z hz) ((P.prod Q).hat.sec z hz) K
  have j2 := eqJoin (Ax := Ax) (R.cnv.sec x hx) ((P.prod Q).cnv.sec x hx) L
  have o1 : OK G (eqRef R.arr (P.prod Q).arr) := ok_eqRef _ _
  have o2 : OK G (eqRef R.arl (P.prod Q).arl) := ok_eqRef _ _
  have g : Pr G Ax (R ≐ P.prod Q ⊃ᶠ RrD R z (isK K) ⋏ RlD R x (isK L)) := by5 Ea.cc [l1, l3, l4, l5, l6, r1, r2, j1, j2]
  exact g
end

/-! ### D‘(P | Q) and ᗡ‘(P | Q) -/
/-- P‘‘D‘Q and Q̆‘‘ᗡ‘P, by ∗37·01, the description with the smallest scope. -/
abbrev imDD (Ax : RF → Prop) [PrA (A2 a b)] [PrA (A2 b c)] [Cal G Ax (A2 b c)] [PrA (A1 b)] (P : Rl G a b) (Q : Rl G b c) : Kls G (A1 a) := imgK (ty_xIn (ty_dV (mD (Ax := Ax)) Q)) (tyM P)
abbrev imII (Ax : RF → Prop) [PrA (A2 a b)] [PrA (A2 b a)] [PrA (A2 c b)] [PrA (A2 b c)] [Cal G Ax (A2 a b)] [PrA (A1 b)] (P : Rl G a b) (Q : Rl G b c) : Kls G (A1 c) := imgK (ty_xIn (ty_dV (mI (Ax := Ax)) P)) (tyM Q.cnv)
section
variable [Y1 : PrA (Zs b b c)] [F1 : Cal G Ax (Zs b b c)] [Y2 : PrA (Zs a a c)] [F2 : Cal G Ax (Zs a a c)] [w1 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := c))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := c))] [w2 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := c))] [k2 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := c))]
omit P2 Q0 Q1 Q2 E2 E1' E2' Ec M1 M2 W Y2 F2 w2 k2 in
theorem rdDD : RdC Ax (imDD Ax P Q) := rd_img P (K := (mD (Ax := Ax)).K Q) (p := xIn b (uD Ax Q)) (mkF (fc (iD (Ax := Ax) Q).mem f0) (tyI (tyM _) (iD (Ax := Ax) Q).tyx) (by tauto5))
omit Q0 Q2 E1' E2' Ec M1 M2 in
/-- Lines (1) and (2) of **∗37·32**: D‘(P | Q) = P‘‘D‘Q. -/
theorem l37_32 : Pr G Ax (DoD (mD (Ax := Ax)) (P.prod Q) (isK (imDD Ax P Q))) := by
  haveI := rdDD (Ax := Ax) P Q
  have rich := Ea.rich; have cc := Ea.cc; have pb := P0.pa.2.1; have pc := P1.pa.2.1
  have I := iD (Ax := Ax) (P.prod Q); have J := iD (Ax := Ax) Q
  refine I.ofAt _ fun x hx => ?_ -- (2): ∗10·11 . ∗20·43
  have tP : TY G (rpush b rnil) (atx x ∊P) := q_at (tyM P) hx; have tQ := tyM Q
  have l1 : Pr G Ax (DoD (mD (Ax := Ax)) (P.prod Q) (inAt a x) ≡ᶠ .ex c (atx x ∊(P.prod Q))) := p33_13 (Ax := Ax) (P.prod Q) hx -- ∗33·13
  have t2 : TY G (rpush b (rpush c rnil)) (lift1 (atx x ∊P) ⋏ exch ∊Q) := ⟨q_lift tP c, q_swap tQ⟩
  have l2 : Pr G Ax (.ex c (atx x ∊(P.prod Q)) ≡ᶠ .ex c (.ex b (lift1 (atx x ∊P) ⋏ exch ∊Q))) := by -- ∗34·1
    refine ex_iff rich cc pc (ty_xat (P.prod Q) hx) (w := .ex b (lift1 (atx x ∊P) ⋏ exch ∊Q)) ⟨pb, t2⟩ fun z hz => ?_
    have m := p34_1 (Ax := Ax) P Q hx hz
    show Pr G Ax (rat2 x z ∊(P.prod Q) ≡ᶠ .ex b (atx z (lift1 (atx x ∊P)) ⋏ atx z (exch ∊Q)))
    rwa [show atx z (exch ∊Q) = rat z ∊Q from exch_at (a := b) ∊Q z, show atx z (lift1 (atx x ∊P)) = atx x ∊P from (by rw [lift_one tP]; exact fix1 tP (fun _ => rfl) rfl)]
  have l3 := ex11_2 (Ax := Ax) (P0 := Q1) rich cc t2 -- ∗11·23
  have e : exch (lift1 (atx x ∊P) ⋏ exch ∊Q) = (rshift (atx x ∊P) ⋏ ∊Q) := by
    show RF.conj (exch (lift1 _)) (exch (exch _)) = _
    rw [lift_one tP, exch_one tP, exch2]
  rw [e] at l3
  have l4 : Pr G Ax (.ex b (.ex c (rshift (atx x ∊P) ⋏ ∊Q)) ≡ᶠ Im b (xIn b (uD Ax Q)) ∊P x) := by -- ∗11·55 . ∗33·13
    refine ex_iff rich cc pb (u := .ex c (rshift (atx x ∊P) ⋏ ∊Q)) ⟨pc, q_shift tP c, tQ⟩ (ty_Im hx J.tyx (tyM P)) fun y hy => ?_
    have oP := ok2 (tyM P) hx hy
    have m1 : Pr G Ax (rat2 x y ∊P ⋏ .ex c (atx y ∊Q) ≡ᶠ .ex c (rshift (rat2 x y ∊P) ⋏ atx y ∊Q)) := cite10_35 (Ax := Ax) rich cc pc oP (ty_xat Q hy)
    have m2 : Pr G Ax (DoD (mD (Ax := Ax)) Q (inAt b y) ≡ᶠ .ex c (atx y ∊Q)) := p33_13 (Ax := Ax) Q hy
    show Pr G Ax (.ex c (atx y (rshift (atx x ∊P)) ⋏ atx y ∊Q) ≡ᶠ rat y (xIn b (uD Ax Q)) ⋏ rat2 x y ∊P)
    rw [show atx y (rshift (atx x ∊P)) = rshift (rat2 x y ∊P) from under_shift _ _, open_xIn J.ty]
    have g : Pr G Ax (.ex c (rshift (rat2 x y ∊P) ⋏ atx y ∊Q) ≡ᶠ DoD (mD (Ax := Ax)) Q (inAt b y) ⋏ rat2 x y ∊P) := by5 cc [m1, m2]
    exact g
  exact iff_syll cc l1 (iff_syll cc l2 (iff_syll cc l3 (iff_syll cc l4 (iff_comm' cc (imgK_at (Ax := Ax) hx (ty_xIn (ty_dV (mD (Ax := Ax)) Q)) (tyM P)))))) -- (1): ∗37·1
end
section
variable [D0 : Cal G Ax (A2 b a)] [M1' : Img11 G Ax c b] [W' : Prod11 G Ax c b a] [C0 : Conv11 G Ax a b] [C1 : Conv11 G Ax b c] [C2 : Conv11 G Ax a c] [N2 : Cnv11 G Ax a c]
  [Y1 : PrA (Zs b b c)] [F1 : Cal G Ax (Zs b b c)] [Y2 : PrA (Zs a a c)] [F2 : Cal G Ax (Zs a a c)] [w1 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := c))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := c))] [w2 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := c))] [k2 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := c))]
  [Y3 : PrA (Zs b b a)] [F3 : Cal G Ax (Zs b b a)] [Y4 : PrA (Zs c c a)] [F4 : Cal G Ax (Zs c c a)] [w3 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [k3 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [w4 : D11 (mD (G := G) (Ax := Ax) (a := c) (b := a))] [k4 : D1 (mD (G := G) (Ax := Ax) (a := c) (b := a))]
  [Y5 : PrA (Zs b a b)] [F5 : Cal G Ax (Zs b a b)] [Y6 : PrA (Zs c a c)] [F6 : Cal G Ax (Zs c a c)] [w5 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k5 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [w6 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := c))] [k6 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := c))]
omit P2 Q2 E1 E2 E2' Ea M0 M1 M2 W s D0 W' C0 C2 N2 Y1 F1 Y2 F2 w1 k1 w2 k2 Y3 F3 Y4 F4 w3 k3 w4 k4 Y6 F6 w6 k6 in
theorem rdII : RdC Ax (imII Ax P Q) := rd_img Q.cnv (K := (mI (Ax := Ax)).K P) (p := xIn b (uI Ax P)) (mkF (fc (iI (Ax := Ax) P).mem f0) (tyI (tyM _) (iI (Ax := Ax) P).tyx) (by tauto5))
omit E1 M0 M1 M2 Y1 F1 Y2 F2 w1 k1 w2 k2 in
/-- Line (3) of ∗37·32: ᗡ‘(P | Q) = Q̆‘‘ᗡ‘P. -/
theorem l37_32' : Pr G Ax (DoD (mI (Ax := Ax)) (P.prod Q) (isK (imII Ax P Q))) := by
  haveI := rdII (Ax := Ax) P Q; haveI := rdDD (Ax := Ax) Q.cnv P.cnv
  have cc := Ec.cc
  have I := iI (Ax := Ax) (P.prod Q); have J := iD (Ax := Ax) (P.prod Q).cnv; have K := iD (Ax := Ax) (Q.cnv.prod P.cnv)
  have l1 := I.toF2 J (p33_2 (P.prod Q)) -- ∗33·2: ᗡ‘(P | Q) = D‘Cnv‘(P | Q)
  have e : Pr G Ax ((P.prod Q).cnv ≐ Q.cnv.prod P.cnv) := by -- ∗34·2, with ∗31·12 for "Cnv‘(P | Q)"
    have m := iff_mp' cc (p34_2 (Ax := Ax) P Q) (put_43 (ty_cnvV (P.prod Q)) (isCnv (P.prod Q)) (Q.cnv.prod P.cnv))
    have f : Fa G Ax (A2 c a) (∊(P.prod Q).cnv ≡ᶠ ∊(Q.cnv.prod P.cnv)) := mkF (fc (cnvG (Ax := Ax) (P.prod Q)) (fc ⟨tyI (ty_cnvM _) (tyM _), m⟩ f0)) (tyI (tyM _) (tyM _)) (by tauto5)
    exact ofEqF _ _ f
  have l2 := J.toF2 K (.mp e (domEq (mD (Ax := Ax)) (P.prod Q).cnv (Q.cnv.prod P.cnv))) -- D‘Cnv‘(P | Q) = D‘(Q̆ | P̆); uncited: the putting of equals
  have l3 : Fa G Ax (A1 c) (xIn c (uD Ax (Q.cnv.prod P.cnv)) ≡ᶠ ∊(imDD Ax Q.cnv P.cnv)) := K.toF (l37_32 (Ax := Ax) Q.cnv P.cnv) -- (2)
  have l4 : Fa G Ax (A1 c) (∊(imDD Ax Q.cnv P.cnv) ≡ᶠ ∊(imII Ax P Q)) := by -- ∗33·2: D‘P̆ = ᗡ‘P; uncited: the putting of equals
    have m := (iI (Ax := Ax) P).toF2 (iD (Ax := Ax) P.cnv) (p33_2 P)
    have i := (iD (Ax := Ax) P.cnv).tyx; have j := (iI (Ax := Ax) P).tyx; have q := tyM Q.cnv
    have m1 : Fa G Ax (A1 c) (.ex b (xIn b (uD Ax P.cnv) ⋏ ∊Q.cnv) ≡ᶠ .ex b (xIn b (uI Ax P) ⋏ ∊Q.cnv)) := ex281 Ec.rich cc (mkF (fc (all_snd (a := c) Ec.rich m) f0) (tyI ⟨q_more i _, q⟩ ⟨q_more j _, q⟩) (by tauto5))
    have n1 : Fa G Ax (A1 c) (∊(imDD Ax Q.cnv P.cnv) ≡ᶠ .ex b (xIn b (uD Ax P.cnv) ⋏ ∊Q.cnv)) := f20_3 (Ax := Ax) (imDD Ax Q.cnv P.cnv)
    have n2 : Fa G Ax (A1 c) (∊(imII Ax P Q) ≡ᶠ .ex b (xIn b (uI Ax P) ⋏ ∊Q.cnv)) := f20_3 (Ax := Ax) (imII Ax P Q)
    exact mkF (fc n1 (fc n2 (fc m1 f0))) (tyI (tyM _) (tyM _)) (by tauto5)
  exact I.ofF (mkF (fc l1 (fc l2 (fc l3 (fc l4 f0)))) (tyI I.tyx (tyM _)) (by tauto5)) -- (3)
omit M1 M2 in
/-- **∗37·32**: D‘(P | Q) = P‘‘D‘Q . ᗡ‘(P | Q) = Q̆‘‘ᗡ‘P. -/
theorem p37_32 : Pr G Ax (DoD (mD (Ax := Ax)) (P.prod Q) (isK (imDD Ax P Q)) ⋏ DoD (mI (Ax := Ax)) (P.prod Q) (isK (imII Ax P Q))) := s_and Ea.cc (l37_32 P Q) (l37_32' P Q)
omit P2 Q0 Q1 Q2 E2 E1' E2' Ec M1 M2 W D0 M1' W' C0 C1 C2 N2 Y2 F2 w2 k2 Y3 F3 Y4 F4 w3 k3 w4 k4 Y5 F5 Y6 F6 w5 k5 w6 k6 in
/-- P‘‘D‘Q = P‘‘q, q being the class that D‘Q is, by ∗20·57; and Q̆‘‘ᗡ‘P. -/
theorem ddQ : Fa G Ax (A1 a) (∊(P “ (mD (Ax := Ax)).K Q) ≡ᶠ ∊(imDD Ax P Q)) := by
  haveI := rdDD (Ax := Ax) P Q
  have m := (iD (Ax := Ax) Q).mem; have i := (iD (Ax := Ax) Q).tyx; have q := tyM P; have k := tyM ((mD (Ax := Ax)).K Q)
  have m1 : Fa G Ax (A1 a) (.ex b (∊((mD (Ax := Ax)).K Q) ⋏ ∊P) ≡ᶠ .ex b (xIn b (uD Ax Q) ⋏ ∊P)) := ex281 Ea.rich Ea.cc (mkF (fc (all_snd (a := a) Ea.rich m) f0) (tyI ⟨q_more k _, q⟩ ⟨q_more i _, q⟩) (by tauto5))
  have n2 : Fa G Ax (A1 a) (∊(imDD Ax P Q) ≡ᶠ .ex b (xIn b (uD Ax Q) ⋏ ∊P)) := f20_3 (Ax := Ax) (imDD Ax P Q)
  exact mkF (fc (f37_1 P ((mD (Ax := Ax)).K Q)) (fc n2 (fc m1 f0))) (tyI (tyM _) (tyM _)) (by tauto5)
omit P2 Q2 E1 E2 E2' Ea M0 M1 M2 W s D0 W' C0 C2 N2 Y1 F1 Y2 F2 w1 k1 w2 k2 Y3 F3 Y4 F4 w3 k3 w4 k4 Y6 F6 w6 k6 in
theorem iiQ : Fa G Ax (A1 c) (∊(Q.cnv “ (mI (Ax := Ax)).K P) ≡ᶠ ∊(imII Ax P Q)) := by
  haveI := rdII (Ax := Ax) P Q
  have m := (iI (Ax := Ax) P).mem; have i := (iI (Ax := Ax) P).tyx; have q := tyM Q.cnv; have k := tyM ((mI (Ax := Ax)).K P)
  have m1 : Fa G Ax (A1 c) (.ex b (∊((mI (Ax := Ax)).K P) ⋏ ∊Q.cnv) ≡ᶠ .ex b (xIn b (uI Ax P) ⋏ ∊Q.cnv)) := ex281 Ec.rich Ec.cc (mkF (fc (all_snd (a := c) Ec.rich m) f0) (tyI ⟨q_more k _, q⟩ ⟨q_more i _, q⟩) (by tauto5))
  have n2 : Fa G Ax (A1 c) (∊(imII Ax P Q) ≡ᶠ .ex b (xIn b (uI Ax P) ⋏ ∊Q.cnv)) := f20_3 (Ax := Ax) (imII Ax P Q)
  exact mkF (fc (f37_1 Q.cnv ((mI (Ax := Ax)).K P)) (fc n2 (fc m1 f0))) (tyI (tyM _) (tyM _)) (by tauto5)
omit Q2 E1' E2' Ec M1 M2 M1' W' C1 C2 N2 Y3 F3 Y4 F4 w3 k3 w4 k4 Y6 F6 w6 k6 in
/-- **∗37·321** [∗37·32·27]: ᗡ‘P ⊂ D‘Q .⊃. D‘(P | Q) = D‘P. -/
theorem p37_321 [M' : Img11 G Ax b a] [Y0 : PrA (Zs a a b)] [F0 : Cal G Ax (Zs a a b)] [w0 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k0 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] : Pr G Ax (allN (A1 b) (xIn b (uI Ax P) ⊃ᶠ xIn b (uD Ax Q)) ⊃ᶠ IotaEq id (A1 a) (uD Ax (P.prod Q)) (uD Ax P)) := by
  haveI := rdDD (Ax := Ax) P Q
  have I := iD (Ax := Ax) (P.prod Q); have J := iD (Ax := Ax) P; have K := iD (Ax := Ax) Q; have L := iI (Ax := Ax) P
  haveI := K.red
  have l1 : Fa G Ax (A1 a) (xIn a (uD Ax (P.prod Q)) ≡ᶠ ∊(imDD Ax P Q)) := I.toF (l37_32 (Ax := Ax) P Q) -- ∗37·32
  have l2 := s_impT Ea.cc (lnI (fc K.mem f0) (p := xIn b (uI Ax P) ⊃ᶠ xIn b (uD Ax Q)) ⟨L.tyx, K.tyx⟩ (q := xIn b (uI Ax P) ⊃ᶠ ∊((mD (Ax := Ax)).K Q)) ⟨L.tyx, tyM _⟩ (by tauto5)) (p37_27 (Ax := Ax) P ((mD (Ax := Ax)).K Q)) -- ∗37·27, at the description D‘Q by ∗20·57
  exact s_impT Ea.cc l2 (s_impT Ea.cc (s_iff1 Ea.cc (J.eqK (P “ (mD (Ax := Ax)).K Q))) (s_impT Ea.cc (lnI (fc l1 (fc (ddQ P Q) f0)) (tyI J.tyx (tyM _)) (tyI I.tyx J.tyx) (by tauto5)) (s_iff2 Ea.cc (I.eq43 J)))) -- uncited: ∗20·21·22
omit M0 M2 Y2 F2 w2 k2 in
/-- **∗37·322** [∗37·32·271]: D‘Q ⊂ ᗡ‘P .⊃. ᗡ‘(P | Q) = ᗡ‘Q. -/
theorem p37_322 [Y7 : PrA (Zs c b c)] [F7 : Cal G Ax (Zs c b c)] [w7 : D11 (mI (G := G) (Ax := Ax) (a := b) (b := c))] [k7 : D1 (mI (G := G) (Ax := Ax) (a := b) (b := c))]
    [Y8 : PrA (Zs c c b)] [F8 : Cal G Ax (Zs c c b)] [w8 : D11 (mD (G := G) (Ax := Ax) (a := c) (b := b))] [k8 : D1 (mD (G := G) (Ax := Ax) (a := c) (b := b))] [Y9 : PrA (Zs b c b)] [F9 : Cal G Ax (Zs b c b)] [w9 : D11 (mI (G := G) (Ax := Ax) (a := c) (b := b))] [k9 : D1 (mI (G := G) (Ax := Ax) (a := c) (b := b))] :
    Pr G Ax (allN (A1 b) (xIn b (uD Ax Q) ⊃ᶠ xIn b (uI Ax P)) ⊃ᶠ IotaEq id (A1 c) (uI Ax (P.prod Q)) (uI Ax Q)) := by
  haveI := rdII (Ax := Ax) P Q
  have I := iI (Ax := Ax) (P.prod Q); have J := iI (Ax := Ax) Q; have K := iI (Ax := Ax) P; have L := iD (Ax := Ax) Q
  haveI := K.red
  have l1 : Fa G Ax (A1 c) (xIn c (uI Ax (P.prod Q)) ≡ᶠ ∊(imII Ax P Q)) := I.toF (l37_32' (Ax := Ax) P Q) -- ∗37·32
  have l2 := s_impT Ea.cc (lnI (fc K.mem f0) (p := xIn b (uD Ax Q) ⊃ᶠ xIn b (uI Ax P)) ⟨L.tyx, K.tyx⟩ (q := xIn b (uD Ax Q) ⊃ᶠ ∊((mI (Ax := Ax)).K P)) ⟨L.tyx, tyM _⟩ (by tauto5)) (p37_271 (Ax := Ax) Q ((mI (Ax := Ax)).K P)) -- ∗37·271
  exact s_impT Ea.cc l2 (s_impT Ea.cc (s_iff1 Ea.cc (J.eqK (Q.cnv “ (mI (Ax := Ax)).K P))) (s_impT Ea.cc (lnI (fc l1 (fc (iiQ P Q) f0)) (tyI J.tyx (tyM _)) (tyI I.tyx J.tyx) (by tauto5)) (s_iff2 Ea.cc (I.eq43 J))))
omit M2 in
/-- **∗37·323** [∗37·321·322]: ᗡ‘P = D‘Q .⊃. D‘(P | Q) = D‘P . ᗡ‘(P | Q) = ᗡ‘Q. -/
theorem p37_323 [M' : Img11 G Ax b a] [Y0 : PrA (Zs a a b)] [F0 : Cal G Ax (Zs a a b)] [w0 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k0 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))]
    [Y7 : PrA (Zs c b c)] [F7 : Cal G Ax (Zs c b c)] [w7 : D11 (mI (G := G) (Ax := Ax) (a := b) (b := c))] [k7 : D1 (mI (G := G) (Ax := Ax) (a := b) (b := c))]
    [Y8 : PrA (Zs c c b)] [F8 : Cal G Ax (Zs c c b)] [w8 : D11 (mD (G := G) (Ax := Ax) (a := c) (b := b))] [k8 : D1 (mD (G := G) (Ax := Ax) (a := c) (b := b))] [Y9 : PrA (Zs b c b)] [F9 : Cal G Ax (Zs b c b)] [w9 : D11 (mI (G := G) (Ax := Ax) (a := c) (b := b))] [k9 : D1 (mI (G := G) (Ax := Ax) (a := c) (b := b))] :
    Pr G Ax (IotaEq id (A1 b) (uI Ax P) (uD Ax Q) ⊃ᶠ IotaEq id (A1 a) (uD Ax (P.prod Q)) (uD Ax P) ⋏ IotaEq id (A1 c) (uI Ax (P.prod Q)) (uI Ax Q)) := by
  have K := iI (Ax := Ax) P; have L := iD (Ax := Ax) Q
  have h := s_iff1 Ea.cc (K.eq43 L) -- uncited: ∗22·42, with ∗20·43 at the descriptions
  have h1 := s_impT Ea.cc h (lnI f0 (tyI K.tyx L.tyx) (q := xIn b (uI Ax P) ⊃ᶠ xIn b (uD Ax Q)) ⟨K.tyx, L.tyx⟩ (by tauto5))
  have h2 := s_impT Ea.cc h (lnI f0 (tyI K.tyx L.tyx) (q := xIn b (uD Ax Q) ⊃ᶠ xIn b (uI Ax P)) ⟨L.tyx, K.tyx⟩ (by tauto5))
  have m1 := s_impT Ea.cc h1 (p37_321 (Ax := Ax) P Q); have m2 := s_impT Ea.cc h2 (p37_322 (Ax := Ax) P Q)
  exact lin1 Ea.cc m1 fun _ => lin1 Ea.cc m2 fun _ => lin0 (by sig) (by prop)
end

/-! ### (α↑β) | S, R | (α↑β): ∗37·8 to ·82 -/
section
variable [M1' : Img11 G Ax c b] [C1 : Conv11 G Ax b c] [Y0 : Cyl11 G Ax a b] [Y1 : Cyl11 G Ax b c] [Y2 : Cyl11 G Ax a c] (α : Kls G (A1 a)) (β : Kls G (A1 b)) (δ : Kls G (A1 b))
omit Q0 Q2 E1 E2' M0 M1 M2 Y1 in
/-- **∗37·8**: (α↑β) | S = α↑S̆‘‘β. -/
theorem p37_8 : Pr G Ax ((α ⇑ β).prod Q ≐ α ⇑ (Q.cnv “ β)) := eqAt _ _ fun x z hx hz => by -- ∗11·11 . ∗21·43, let go by p. 272
  have rich := Ea.rich; have cc := Ea.cc; have pb := P0.pa.2.1
  have oα := qrat_ok hx (tyM α)
  have l1 := p34_1 (Ax := Ax) (α ⇑ β) Q hx hz -- ∗34·1
  have t3 : TY G (rpush b rnil) (∊β ⋏ rat z ∊Q) := ty_Jm hz (tyM β) (tyM Q)
  have l2 : Pr G Ax (Th b ∊(α ⇑ β) ∊Q x z ≡ᶠ rat x ∊α ⋏ Jm b ∊β ∊Q z) := exPull rich cc pb oα (ty_Th hx hz (tyM (α ⇑ β)) (tyM Q)) t3 fun y hy => by -- ∗35·103, under (∃y); ∗10·35
    have o := ok2 (tyM Q) hy hz; have o1 := qrat_ok hy (tyM β)
    rw [at_Th]
    show Pr G Ax (_ ≡ᶠ rat x ∊α ⋏ rat y ∊β ⋏ rat y (rat z ∊Q))
    rw [open_swap]
    exact by5 cc [p35_103 (Ax := Ax) α β hx hy]
  exact by5 cc [l1, l2, p37_105 (Ax := Ax) Q β hz, p35_103 (Ax := Ax) α (Q.cnv “ β) hx hz] -- ∗37·105 . ∗35·103
omit Q0 Q1 Q2 E0 E1' E2' M1 M2 M1' C1 Y0 in
/-- **∗37·81**: R | (α↑β) = (R‘‘α)↑β. "Proof as in ∗37·8." -/
theorem p37_81 : Pr G Ax (P.prod (δ ⇑ γ) ≐ (P “ δ) ⇑ γ) := eqAt _ _ fun x z hx hz => by
  have rich := Ea.rich; have cc := Ea.cc; have pb := P0.pa.2.1
  have oγ := qrat_ok hz (tyM γ)
  have l1 := p34_1 (Ax := Ax) P (δ ⇑ γ) hx hz
  have l2 : Pr G Ax (Th b ∊P ∊(δ ⇑ γ) x z ≡ᶠ rat z ∊γ ⋏ Im b ∊δ ∊P x) := exPull rich cc pb oγ (ty_Th hx hz (tyM P) (tyM (δ ⇑ γ))) (ty_Im hx (tyM δ) (tyM P)) fun y hy => by
    have o := ok2 (tyM P) hx hy; have o1 := qrat_ok hy (tyM δ)
    rw [at_Th]
    show Pr G Ax (_ ≡ᶠ rat z ∊γ ⋏ rat y ∊δ ⋏ rat2 x y ∊P)
    exact by5 cc [p35_103 (Ax := Ax) δ γ hy hz]
  exact by5 cc [l1, l2, p37_1 (Ax := Ax) P δ hx, p35_103 (Ax := Ax) (P “ δ) γ hx hz]
end
end Dp

/-- **∗37·82** [∗37·8·81]: R | (α↑β) | S = (R‘‘α)↑(S̆‘‘β). -/
theorem p37_82 [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [P3 : PrA (A2 c d)] [P4 : PrA (A2 a d)] [Q3 : PrA (A2 d c)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Pc : PrA (A1 c)] [Pd : PrA (A1 d)] [_E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b c)] [E2 : Cal G Ax (A2 a c)] [_E3 : Cal G Ax (A2 c d)] [E4 : Cal G Ax (A2 a d)] [E3' : Cal G Ax (A2 d c)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Ec : Cal G Ax (A1 c)] [Ed : Cal G Ax (A1 d)]
    [M0 : Img11 G Ax a b] [M1 : Img11 G Ax d c] [C1 : Conv11 G Ax c d] [Y1 : Cyl11 G Ax b c] [Y2 : Cyl11 G Ax a c] [Y3 : Cyl11 G Ax a d] [W : Prod11 G Ax a b c] [W' : Prod11 G Ax a c d] (R : Rl G a b) (S : Rl G c d) (α : Kls G (A1 b)) (β : Kls G (A1 c)) [r : RdC Ax R] [s : RdC Ax S] :
    Pr G Ax (prod3 R (α ⇑ β) S ≐ (R “ α) ⇑ (S.cnv “ β)) := by
  have l1 := p37_81 (Ax := Ax) R β α -- ∗37·81
  have l2 : Pr G Ax (prod3 R (α ⇑ β) S ≐ ((R “ α) ⇑ β).prod S) := .mp l1 (p34_27 (Ax := Ax) (R.prod (α ⇑ β)) ((R “ α) ⇑ β) S) -- uncited: ∗34·27
  exact tr l2 (p37_8 (Ax := Ax) S (R “ α) β) -- ∗37·8; uncited: ∗21·22

/-! ## 4. R² : ∗37·36, ·38, ·39 -/
section Sq
variable [P0 : PrA (A2 a a)] [Pa : PrA (A1 a)] [E0 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [M : Img11 G Ax a a] [W : Prod11 G Ax a a a] (R : Rl G a a) (α : Kls G (A1 a)) [r : RdC Ax R]
/-- **∗37·39** [∗37·33]: R²‘‘α = R‘‘R‘‘α. -/
theorem p37_39 : Pr G Ax (R.sq “ α ≐ R “ R “ α) := p37_33 (Ax := Ax) R R α
/-- **∗37·36** [∗37·32]: D‘R² = R‘‘D‘R . ᗡ‘R² = R̆‘‘ᗡ‘R. -/
theorem p37_36 [Y : PrA (Zs a a a)] [F : Cal G Ax (Zs a a a)] [C : Conv11 G Ax a a] [N : Cnv11 G Ax a a] [w : D11 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [k : D1 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [w' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := a))] [k' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := a))] :
    Pr G Ax (DoD (mD (Ax := Ax)) R.sq (isK (imDD Ax R R)) ⋏ DoD (mI (Ax := Ax)) R.sq (isK (imII Ax R R))) := p37_32 (Ax := Ax) R R
/-- **∗37·38** [∗37·3]: R⃗²‘x = R‘‘R⃗‘x. -/
theorem p37_38 [X : PrA (Xs a a)] [V : PrA (Ys a a a a)] [Fx : Cal G Ax (Xs a a)] [K : Arr11 G Ax a a] [Fv : Cal G Ax (Ys a a a a)] [S : Sg11 (wR (G := G) (Ax := Ax) (a := a) (b := a))] {x : Nat} (hx : G x = some a) :
    Pr G Ax (RrD R.sq x (isK (imgK (ty_inRef R.hat hx) (tyM R)))) :=
  by_iff Ea.cc (by_iff Ea.cc (p37_3 (Ax := Ax) R R hx) (sgY_iff (sgW G Ax a a) (R.prod R) hx _)) (iff_comm' Ea.cc (ref_iff (R.prod R).hat hx _)) -- uncited: ∗32·23
end Sq
end M3

#print axioms M3.sgY_to
#print axioms M3.sgY_iff
#print axioms M3.ref_iff
#print axioms M3.arr_at
#print axioms M3.p37_33
#print axioms M3.rdRef
#print axioms M3.p37_3
#print axioms M3.rdRef'
#print axioms M3.p37_301
#print axioms M3.p37_302
#print axioms M3.imDD
#print axioms M3.imII
#print axioms M3.rdDD
#print axioms M3.l37_32
#print axioms M3.rdII
#print axioms M3.l37_32'
#print axioms M3.p37_32
#print axioms M3.ddQ
#print axioms M3.iiQ
#print axioms M3.p37_321
#print axioms M3.p37_322
#print axioms M3.p37_323
#print axioms M3.p37_8
#print axioms M3.p37_81
#print axioms M3.p37_82
#print axioms M3.p37_39
#print axioms M3.p37_36
#print axioms M3.p37_38
