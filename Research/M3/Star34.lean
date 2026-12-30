import Research.M3.Star34Kit
/-
∗34, the relative product of two relations (pp. 269–277), in printed order within each section.
Experimental, AI-drafted, provisional. Codex's review of 30 December 2026 read this file and the records of ∗34, without running Lean; nothing here is independently verified. No existing file is changed.

`CONCORDANCE.csv` in `handover/star34` has the printed lines one by one. What the print leaves out is marked "uncited".

  `R.prod S`   **∗34·01**: R | S = x̂ẑ{(∃y) . xRy . ySz}      `R.sq`  **∗34·02**: R² = R | R      `R.cu`  **∗34·03**: R³ = R² | R      `prod3 P Q R`  **∗34·22**: P | Q | R = (P | Q) | R
  `prK`        R | S, a factor being a description, as in (Cnv‘R̆) | S      `CnvD (R.prod S) h`   [Cnv‘(R | S)] . h(Cnv‘(R | S)), by ∗30·01 and ∗21·07
  `mid P Q`    ᗡ‘P ∩ D‘Q       `DmI R`  D‘R ∩ ᗡ‘R        `Hs R`   R = R̆ . R² ⋐ R         `eqL R x y`  R⃖‘x = R⃖‘y
  `xPQ2 P Q`   "x = P‘(Q‘z)", what P‘Q‘z is the description of, as a function of x and z     `allDD2 R P Q`  (z) . R‘z = P‘Q‘z

The type of the middle variable. In R | S the variable y is apparent, and R's converse domain and S's domain must be of one type ("only significant when ᗡ‘R and D‘S belong to the same type",
p. 269); x, y and z may be of three different types, and each proposition is stated with as many types as its words allow. R² and R³ need x and y of one type.

Premisses, where a route asks for them: `Prod11` is ∗12·11 at "(∃y) . xRy . ySz", for R and S that have predicative functions; `Conv11`, `Cnv11`, `D11`, `D1`, `Arr11` are as in ∗31 to ∗33;
`RdC Ax R` is ∗12·11 at the letter R; `HSymm` is ∗13·16 and `HSubs`, `Subs2` are ∗13·101 (·4 ·41 ·42 only).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- **∗34·01 ·02 ·03 ·22** as definitions. -/
theorem star34_01 [PrA (A2 a b)] [PrA (A2 b c)] (R : Rl G a b) (S : Rl G b c) : (R.prod S).f = .ex b (lift1 ∊R ⋏ exch ∊S) := rfl
theorem star34_02 [PrA (A2 a a)] (R : Rl G a a) : R.sq = R.prod R ∧ R.cu = R.sq.prod R := ⟨rfl, rfl⟩
theorem star34_22 [PrA (A2 a b)] [PrA (A2 b c)] [PrA (A2 c d)] [PrA (A2 a c)] (P : Rl G a b) (Q : Rl G b c) (R : Rl G c d) : prod3 P Q R = (P.prod Q).prod R := rfl

/-! ## 1. ∗34·1 to ·29 -/

section Eq
variable [P0 : PrA (A2 a b)] [E0 : Cal G Ax (A2 a b)] (K L : Rl G a b)
/-- From xKy .≡. xLy to K = L: **∗11·11** and **∗21·43**. -/
theorem eqAt [RdC Ax K] [RdC Ax L] (k : ∀ x y, G x = some a → G y = some b → Pr G Ax (rat2 x y ∊K ≡ᶠ rat2 x y ∊L)) : Pr G Ax (K ≐ L) :=
  iff_mp' E0.cc (gen2 E0.rich (tyI (tyM K) (tyM L)) k).2 (k20_43 K L)
/-- The same under a hypothesis: **∗11·11·3** and **∗21·43**. -/
theorem eqAtC [RdC Ax K] [RdC Ax L] {C : RF} (oC : OK G C) (k : ∀ x y, G x = some a → G y = some b → Pr G Ax (C ⊃ᶠ (rat2 x y ∊K ≡ᶠ rat2 x y ∊L))) : Pr G Ax (C ⊃ᶠ K ≐ L) :=
  s_impT E0.cc (genC2 E0.rich P0.pa.1 P0.pa.2.1 (u := ∊K ≡ᶠ ∊L) (tyI (tyM K) (tyM L)) oC k) (s_iff2 E0.cc (k20_43 K L))
/-- From xKy .⊃. xLy to K ⋐ L: **∗11·11**, "K ⋐ L" being xKy .⊃ₓ,ᵧ. xLy (∗23·01). -/
theorem leAt (k : ∀ x y, G x = some a → G y = some b → Pr G Ax (rat2 x y ∊K ⊃ᶠ rat2 x y ∊L)) : Pr G Ax (K ⋐ L) := (gen2 (p := ∊K ⊃ᶠ ∊L) E0.rich ⟨tyM K, tyM L⟩ k).2
theorem leAtC {C : RF} (oC : OK G C) (k : ∀ x y, G x = some a → G y = some b → Pr G Ax (C ⊃ᶠ (rat2 x y ∊K ⊃ᶠ rat2 x y ∊L))) : Pr G Ax (C ⊃ᶠ K ⋐ L) :=
  genC2 E0.rich P0.pa.1 P0.pa.2.1 (u := ∊K ⊃ᶠ ∊L) ⟨tyM K, tyM L⟩ oC k
variable {x y : Nat} (hx : G x = some a) (hy : G y = some b)
include hx hy
/-- K = L .⊃: xKy .≡. xLy, by **∗21·43** and ∗11·1. -/
theorem atEq [RdC Ax K] [RdC Ax L] : Pr G Ax (K ≐ L ⊃ᶠ (rat2 x y ∊K ≡ᶠ rat2 x y ∊L)) :=
  s_impT E0.cc (s_iff1 E0.cc (k20_43 K L)) (at_two (a := a) (b := b) (u := ∊K ≡ᶠ ∊L) E0.cc P0.pa.1 P0.pa.2.1 (tyI (tyM K) (tyM L)) hx hy)
/-- K ⋐ L .⊃: xKy .⊃. xLy, by **∗23·1** and ∗11·1. -/
theorem atLe : Pr G Ax (K ⋐ L ⊃ᶠ (rat2 x y ∊K ⊃ᶠ rat2 x y ∊L)) := at_two (a := a) (b := b) (u := ∊K ⊃ᶠ ∊L) E0.cc P0.pa.1 P0.pa.2.1 ⟨tyM K, tyM L⟩ hx hy
/-- **∗23·33**, **∗23·34** at names. -/
theorem cap2 : Pr G Ax (rat2 x y ∊(K ∩ᶜ L) ≡ᶠ rat2 x y ∊K ⋏ rat2 x y ∊L) := Fa.at2 E0.cc (fcap K L) hx hy
theorem cup2 : Pr G Ax (rat2 x y ∊(K ∪ᶜ L) ≡ᶠ rat2 x y ∊K ⋎ rat2 x y ∊L) := Fa.at2 E0.cc (fcup K L) hx hy
end Eq

section One
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [E2 : Cal G Ax (A2 a c)] [W : Prod11 G Ax a b c] (R : Rl G a b) (S : Rl G b c) [r : RdC Ax R] [s : RdC Ax S]
/-- **∗34·1** [∗21·3 . (∗34·01)]: x(R | S)z .≡. (∃y) . xRy . ySz. -/
theorem p34_1 {x z : Nat} (hx : G x = some a) (hz : G z = some c) : Pr G Ax (rat2 x z ∊(R.prod S) ≡ᶠ Th b ∊R ∊S x z) :=
  haveI : RdC Ax (prK (tyM R) (tyM S)) := (inferInstance : RdC Ax (R.prod S))
  prK_at (tyM R) (tyM S) hx hz
end One

section Two
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [Q0 : PrA (A2 b a)] [Q1 : PrA (A2 c b)] [Q2 : PrA (A2 c a)]
  [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b c)] [E2 : Cal G Ax (A2 a c)] [D0 : Cal G Ax (A2 b a)] [D1 : Cal G Ax (A2 c b)] [D2 : Cal G Ax (A2 c a)]
  [W : Prod11 G Ax a b c] (R : Rl G a b) (S : Rl G b c) [r : RdC Ax R] [s : RdC Ax S]
omit E1 in
/-- x{Cnv‘(R | S)}z .≡. x(S̆ | R̆)z, line (1) of ∗34·2. -/
theorem l2 [Cnv11 G Ax a c] [Conv11 G Ax a b] [Conv11 G Ax b c] [Prod11 G Ax c b a] {x z : Nat} (hx : G x = some c) (hz : G z = some a) : Pr G Ax (cnvAt (R.prod S) x z ≡ᶠ rat2 x z ∊(S.cnv.prod R.cnv)) := by
  have l1 := p31_131 (Ax := Ax) (R.prod S) hx hz -- ∗31·131
  have l2 := p34_1 (Ax := Ax) R S hz hx -- ∗34·1
  have l3 : Pr G Ax (Th b ∊R ∊S z x ≡ᶠ Th b ∊S.cnv ∊R.cnv x z) := by -- ∗31·11, under (∃y)
    refine ex_iff E0.rich E0.cc P0.pa.2.1 (ty_Th hz hx (tyM R) (tyM S)) (ty_Th hx hz (tyM S.cnv) (tyM R.cnv)) fun y hy => ?_
    rw [at_Th, at_Th]
    exact lin1 E0.cc (p31_11 (Ax := Ax) R hy hz) fun _ => lin1 E0.cc (p31_11 (Ax := Ax) S hx hy) fun _ => lin0 (by sig) (by prop)
  have l4 := p34_1 (Ax := Ax) S.cnv R.cnv hx hz -- ∗34·1
  exact iff_syll E0.cc l1 (iff_syll E0.cc l2 (iff_syll E0.cc l3 (iff_comm' E0.cc l4)))
omit E1 in
/-- **∗34·2**: Cnv‘(R | S) = S̆ | R̆. -/
theorem p34_2 [Cnv11 G Ax a c] [Conv11 G Ax a b] [Conv11 G Ax b c] [Prod11 G Ax c b a] : Pr G Ax (CnvD (R.prod S) (isRel (A2 c a) (S.cnv.prod R.cnv))) := by
  have k : Fa G Ax (A2 c a) (cnvM (R.prod S) ≡ᶠ ∊(S.cnv.prod R.cnv)) := gen2 E0.rich (tyI (ty_cnvM _) (tyM _)) fun x z hx hz => by
    show Pr G Ax (rat2 x z (cnvM (R.prod S)) ≡ᶠ _)
    rw [show rat2 x z (cnvM (R.prod S)) = cnvAt (R.prod S) x z from open_xDy (ty_cnvV _) x z]
    exact l2 R S hx hz -- (1) . ∗11·11
  exact by_iff E0.cc k.2 (put_43 (ty_cnvV (R.prod S)) (isCnv (R.prod S)) (S.cnv.prod R.cnv)) -- ∗21·43, for the description Cnv‘(R | S): uncited, ∗21·57
omit r in
/-- x(Cnv‘R̆)y .≡. xRy: ∗31·131 and ∗31·11. -/
theorem cc_at [Conv11 G Ax a b] [Cnv11 G Ax b a] {x y : Nat} (hx : G x = some a) (hy : G y = some b) : Pr G Ax (rat2 x y (cnvM R.cnv) ≡ᶠ rat2 x y ∊R) := by
  rw [show rat2 x y (cnvM R.cnv) = cnvAt R.cnv x y from open_xDy (ty_cnvV _) x y]
  exact iff_syll E0.cc (p31_131 (Ax := Ax) R.cnv hx hy) (p31_11 (Ax := Ax) R hy hx)
omit r in
theorem ccF [Conv11 G Ax a b] [Cnv11 G Ax b a] : Fa G Ax (A2 a b) (∊R ≡ᶠ cnvM R.cnv) := gen2 E0.rich (tyI (tyM R) (ty_cnvM _)) fun _ _ hx hy => iff_comm' E0.cc (cc_at (Ax := Ax) R hx hy)
omit Q1 Q2 D1 D2 in
/-- **∗34·202**: R | S = (Cnv‘R̆) | S. -/
theorem p34_202 [Conv11 G Ax a b] [Cnv11 G Ax b a] : Pr G Ax (R.prod S ≐ prK (ty_cnvM R.cnv) (tyM S)) := by
  haveI : RdC Ax (prK (ty_cnvM R.cnv) (tyM S)) := rd_prK (S := S) (ccF (Ax := Ax) R) (⟨tyI (tyM S) (tyM S), lnA f0 (tyI (tyM S) (tyM S)) (by tauto5)⟩)
  refine eqAt _ _ fun x z hx hz => ?_ -- (2) . ∗11·11 . ∗21·43
  have l1 : Pr G Ax (Th b (cnvM R.cnv) ∊S x z ≡ᶠ Th b ∊R ∊S x z) := Th_iff hx hz (ty_cnvM R.cnv) (tyM S) (tyM R) (tyM S) E0.rich E0.cc fun y hy => by -- (1) . ∗10·11·281
    have o := ok2 (tyM S) hy hz
    exact lin1 E0.cc (cc_at (Ax := Ax) R hx hy) fun _ => lin0 (by sig) (by prop) -- ∗31·131 . ∗31·11
  exact iff_syll E0.cc (p34_1 (Ax := Ax) R S hx hz) (iff_comm' E0.cc (iff_syll E0.cc (prK_at (Ax := Ax) (ty_cnvM R.cnv) (tyM S) hx hz) l1)) -- ∗34·1
omit Q0 Q2 D0 D2 in
/-- **∗34·203**: R | S = R | (Cnv‘S̆). "Similar proof." -/
theorem p34_203 [Conv11 G Ax b c] [Cnv11 G Ax c b] : Pr G Ax (R.prod S ≐ prK (tyM R) (ty_cnvM S.cnv)) := by
  haveI : RdC Ax (prK (tyM R) (ty_cnvM S.cnv)) := rd_prK (R := R) (⟨tyI (tyM R) (tyM R), lnA f0 (tyI (tyM R) (tyM R)) (by tauto5)⟩) (ccF (Ax := Ax) S)
  refine eqAt _ _ fun x z hx hz => ?_
  have l1 : Pr G Ax (Th b ∊R (cnvM S.cnv) x z ≡ᶠ Th b ∊R ∊S x z) := Th_iff hx hz (tyM R) (ty_cnvM S.cnv) (tyM R) (tyM S) E0.rich E0.cc fun y hy => by
    have o := ok2 (tyM R) hx hy
    exact lin1 E0.cc (cc_at (Ax := Ax) S hy hz) fun _ => lin0 (by sig) (by prop)
  exact iff_syll E0.cc (p34_1 (Ax := Ax) R S hx hz) (iff_comm' E0.cc (iff_syll E0.cc (prK_at (Ax := Ax) (tyM R) (ty_cnvM S.cnv) hx hz) l1))
end Two

section Assoc
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [P3 : PrA (A2 c d)] [P4 : PrA (A2 b d)] [P5 : PrA (A2 a d)] [E2 : Cal G Ax (A2 a c)] [E4 : Cal G Ax (A2 b d)] [E5 : Cal G Ax (A2 a d)]
  [W1 : Prod11 G Ax a b c] [W2 : Prod11 G Ax a c d] [W3 : Prod11 G Ax b c d] [W4 : Prod11 G Ax a b d] (P : Rl G a b) (Q : Rl G b c) (R : Rl G c d) [r1 : RdC Ax P] [r2 : RdC Ax Q] [r3 : RdC Ax R]
/-- **∗34·21**: (P | Q) | R = P | (Q | R). -/
theorem p34_21 : Pr G Ax ((P.prod Q).prod R ≐ P.prod (Q.prod R)) := by
  have rich := E5.rich; have cc := E5.cc
  refine eqAt _ _ fun x w hx hw => ?_ -- (1) . ∗11·11 . ∗34·1 . ∗21·43
  have tQ : TY G (rpush b rnil) (.ex c (∊Q ⋏ (rat w ∊R))) := ⟨P1.pa.2.1, tyM Q, q_more (ty_yat R hw) _⟩
  have l1 : Pr G Ax (Th c ∊(P.prod Q) ∊R x w ≡ᶠ .ex c (.ex b (lift1 (atx x ∊P) ⋏ exch ∊Q) ⋏ (rat w ∊R))) := by -- ∗34·1 . ∗10·281
    refine ex_iff rich cc P3.pa.1 (ty_Th hx hw (tyM _) (tyM R)) ⟨⟨P0.pa.2.1, q_lift (ty_xat P hx) c, q_swap (tyM Q)⟩, ty_yat R hw⟩ fun z hz => ?_
    rw [at_Th]
    have k := p34_1 (Ax := Ax) P Q hx hz
    have o := ok2 (tyM R) hz hw
    show Pr G Ax (_ ≡ᶠ rat z (.ex b (lift1 (atx x ∊P) ⋏ exch ∊Q)) ⋏ rat z (rat w ∊R))
    rw [show rat z (.ex b (lift1 (atx x ∊P) ⋏ exch ∊Q)) = Th b ∊P ∊Q x z by rw [← open_prodF (tyM Q)]; exact congrArg (rat z) (open_prodL (tyM Q) x).symm, open_swap]
    exact lin1 cc k fun _ => lin0 (by sig) (by prop)
  have l2 := n11_6 (Ax := Ax) rich cc (ty_xat P hx) (tyM Q) (ty_yat R hw) -- ∗11·6
  have l3 : Pr G Ax (.ex b (atx x ∊P ⋏ .ex c (∊Q ⋏ rat w ∊R)) ≡ᶠ Th b ∊P ∊(Q.prod R) x w) := by -- ∗34·1 . ∗10·281
    refine ex_iff rich cc P0.pa.2.1 (u := (atx x ∊P) ⋏ .ex c (∊Q ⋏ (rat w ∊R))) ⟨ty_xat P hx, tQ⟩ (ty_Th hx hw (tyM P) (tyM _)) fun y hy => ?_
    rw [at_Th]
    have k := p34_1 (Ax := Ax) Q R hy hw
    have o := ok2 (tyM P) hx hy
    show Pr G Ax (rat2 x y ∊P ⋏ .ex c (atx y ∊Q ⋏ atx y (rat w ∊R)) ≡ᶠ _)
    rw [show atx y (rat w ∊R) = (rat w ∊R) from fix1 (ty_yat R hw) (fun _ => rfl) rfl]
    show Pr G Ax (rat2 x y ∊P ⋏ Th c ∊Q ∊R y w ≡ᶠ _)
    exact lin1 cc k fun _ => lin0 (by sig) (by prop)
  exact iff_syll cc (p34_1 (Ax := Ax) (P.prod Q) R hx hw) (iff_syll cc l1 (iff_syll cc l2 (iff_syll cc l3 (iff_comm' cc (p34_1 (Ax := Ax) P (Q.prod R) hx hw)))))
end Assoc

section Dist
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b c)] [E2 : Cal G Ax (A2 a c)] [W : Prod11 G Ax a b c] (P P' : Rl G a b) (Q Q' : Rl G b c) [r1 : RdC Ax P] [r2 : RdC Ax P'] [r3 : RdC Ax Q] [r4 : RdC Ax Q']
/-- **∗34·23**: P | (Q ∩̇ R) ⋐ (P | Q) ∩̇ (P | R). -/
theorem p34_23 : Pr G Ax (P.prod (Q ∩ᶜ Q') ⋐ P.prod Q ∩ᶜ P.prod Q') := by
  refine leAt _ _ fun x y hx hy => ?_ -- (1) . ∗11·11
  have t1 := ty_Th hx hy (tyM P) (tyM Q); have t2 := ty_Th hx hy (tyM P) (tyM Q')
  have l1 := p34_1 (Ax := Ax) P (Q ∩ᶜ Q') hx hy -- ∗34·1
  have l2 : Pr G Ax (Th b ∊P ∊(Q ∩ᶜ Q') x y ≡ᶠ .ex b ((atx x ∊P ⋏ rat y ∊Q) ⋏ (atx x ∊P ⋏ rat y ∊Q'))) := by -- ∗23·33
    refine ex_iff E0.rich E0.cc P0.pa.2.1 (ty_Th hx hy (tyM P) (tyM _)) ⟨t1, t2⟩ fun z hz => ?_
    show Pr G Ax (_ ≡ᶠ rat z (atx x ∊P ⋏ rat y ∊Q) ⋏ rat z (atx x ∊P ⋏ rat y ∊Q'))
    rw [at_Th, at_Th, at_Th]
    have o := ok2 (tyM P) hx hz
    exact lin1 E0.cc (cap2 (Ax := Ax) Q Q' hz hy) fun _ => lin0 (by sig) (by prop)
  have l3 := n10_5 (as := A1 b) (Ax := Ax) E0.rich E0.cc Pb.pa t1 t2 -- ∗10·5
  have l3 : Pr G Ax (.ex b ((atx x ∊P ⋏ rat y ∊Q) ⋏ (atx x ∊P ⋏ rat y ∊Q')) ⊃ᶠ Th b ∊P ∊Q x y ⋏ Th b ∊P ∊Q' x y) := l3
  have l4 := p34_1 (Ax := Ax) P Q hx hy; have l4' := p34_1 (Ax := Ax) P Q' hx hy -- ∗34·1
  have l5 := cap2 (Ax := Ax) (P.prod Q) (P.prod Q') hx hy -- ∗23·33
  exact lin1 E0.cc l1 fun _ => lin1 E0.cc l2 fun _ => lin1 E0.cc l3 fun _ => lin1 E0.cc l4 fun _ => lin1 E0.cc l4' fun _ => lin1 E0.cc l5 fun _ => lin0 (by sig) (by prop)
omit E1 in
/-- **∗34·24**: (P ∩̇ Q) | R ⋐ (P | R) ∩̇ (Q | R). "Similar proof." -/
theorem p34_24 : Pr G Ax ((P ∩ᶜ P').prod Q ⋐ P.prod Q ∩ᶜ P'.prod Q) := by
  refine leAt _ _ fun x y hx hy => ?_
  have t1 := ty_Th hx hy (tyM P) (tyM Q); have t2 := ty_Th hx hy (tyM P') (tyM Q)
  have l1 := p34_1 (Ax := Ax) (P ∩ᶜ P') Q hx hy
  have l2 : Pr G Ax (Th b ∊(P ∩ᶜ P') ∊Q x y ≡ᶠ .ex b ((atx x ∊P ⋏ rat y ∊Q) ⋏ (atx x ∊P' ⋏ rat y ∊Q))) := by
    refine ex_iff E0.rich E0.cc P0.pa.2.1 (ty_Th hx hy (tyM _) (tyM Q)) ⟨t1, t2⟩ fun z hz => ?_
    show Pr G Ax (_ ≡ᶠ rat z (atx x ∊P ⋏ rat y ∊Q) ⋏ rat z (atx x ∊P' ⋏ rat y ∊Q))
    rw [at_Th, at_Th, at_Th]
    have o := ok2 (tyM Q) hz hy
    exact lin1 E0.cc (cap2 (Ax := Ax) P P' hx hz) fun _ => lin0 (by sig) (by prop)
  have l3 := n10_5 (as := A1 b) (Ax := Ax) E0.rich E0.cc Pb.pa t1 t2
  have l3 : Pr G Ax (.ex b ((atx x ∊P ⋏ rat y ∊Q) ⋏ (atx x ∊P' ⋏ rat y ∊Q)) ⊃ᶠ Th b ∊P ∊Q x y ⋏ Th b ∊P' ∊Q x y) := l3
  have l4 := p34_1 (Ax := Ax) P Q hx hy; have l4' := p34_1 (Ax := Ax) P' Q hx hy
  have l5 := cap2 (Ax := Ax) (P.prod Q) (P'.prod Q) hx hy
  exact lin1 E0.cc l1 fun _ => lin1 E0.cc l2 fun _ => lin1 E0.cc l3 fun _ => lin1 E0.cc l4 fun _ => lin1 E0.cc l4' fun _ => lin1 E0.cc l5 fun _ => lin0 (by sig) (by prop)
/-- **∗34·25**: P | (Q ⊍ R) = (P | Q) ⊍ (P | R). -/
theorem p34_25 : Pr G Ax (P.prod (Q ∪ᶜ Q') ≐ P.prod Q ∪ᶜ P.prod Q') := by
  refine eqAt _ _ fun x y hx hy => ?_ -- (1) . ∗11·11; ∗21·43 uncited
  have t1 := ty_Th hx hy (tyM P) (tyM Q); have t2 := ty_Th hx hy (tyM P) (tyM Q')
  have l1 := p34_1 (Ax := Ax) P (Q ∪ᶜ Q') hx hy -- ∗34·1
  have l2 : Pr G Ax (Th b ∊P ∊(Q ∪ᶜ Q') x y ≡ᶠ .ex b ((atx x ∊P ⋏ rat y ∊Q) ⋎ (atx x ∊P ⋏ rat y ∊Q'))) := by -- ∗23·34 . ∗10·281; ∗4·4 . ∗10·281
    refine ex_iff E0.rich E0.cc P0.pa.2.1 (ty_Th hx hy (tyM P) (tyM _)) ⟨t1, t2⟩ fun z hz => ?_
    show Pr G Ax (_ ≡ᶠ rat z (atx x ∊P ⋏ rat y ∊Q) ⋎ rat z (atx x ∊P ⋏ rat y ∊Q'))
    rw [at_Th, at_Th, at_Th]
    have o := ok2 (tyM P) hx hz; have o' := ok2 (tyM Q) hz hy; have o'' := ok2 (tyM Q') hz hy
    exact lin1 E0.cc (cup2 (Ax := Ax) Q Q' hz hy) fun _ => lin0 (by sig) (by prop)
  have l3 := n10_42 (as := A1 b) (Ax := Ax) E0.rich E0.cc Pb.pa t1 t2 -- ∗10·42
  have l3 : Pr G Ax (Th b ∊P ∊Q x y ⋎ Th b ∊P ∊Q' x y ≡ᶠ .ex b ((atx x ∊P ⋏ rat y ∊Q) ⋎ (atx x ∊P ⋏ rat y ∊Q'))) := l3
  have l4 := p34_1 (Ax := Ax) P Q hx hy; have l4' := p34_1 (Ax := Ax) P Q' hx hy -- ∗34·1
  have l5 := cup2 (Ax := Ax) (P.prod Q) (P.prod Q') hx hy -- ∗23·34
  exact lin1 E0.cc l1 fun _ => lin1 E0.cc l2 fun _ => lin1 E0.cc l3 fun _ => lin1 E0.cc l4 fun _ => lin1 E0.cc l4' fun _ => lin1 E0.cc l5 fun _ => lin0 (by sig) (by prop)
omit E1 in
/-- **∗34·26**: (P ⊍ Q) | R = (P | R) ⊍ (Q | R). "Similar proof." -/
theorem p34_26 : Pr G Ax ((P ∪ᶜ P').prod Q ≐ P.prod Q ∪ᶜ P'.prod Q) := by
  refine eqAt _ _ fun x y hx hy => ?_
  have t1 := ty_Th hx hy (tyM P) (tyM Q); have t2 := ty_Th hx hy (tyM P') (tyM Q)
  have l1 := p34_1 (Ax := Ax) (P ∪ᶜ P') Q hx hy
  have l2 : Pr G Ax (Th b ∊(P ∪ᶜ P') ∊Q x y ≡ᶠ .ex b ((atx x ∊P ⋏ rat y ∊Q) ⋎ (atx x ∊P' ⋏ rat y ∊Q))) := by
    refine ex_iff E0.rich E0.cc P0.pa.2.1 (ty_Th hx hy (tyM _) (tyM Q)) ⟨t1, t2⟩ fun z hz => ?_
    show Pr G Ax (_ ≡ᶠ rat z (atx x ∊P ⋏ rat y ∊Q) ⋎ rat z (atx x ∊P' ⋏ rat y ∊Q))
    rw [at_Th, at_Th, at_Th]
    have o := ok2 (tyM Q) hz hy; have o' := ok2 (tyM P) hx hz; have o'' := ok2 (tyM P') hx hz
    exact lin1 E0.cc (cup2 (Ax := Ax) P P' hx hz) fun _ => lin0 (by sig) (by prop)
  have l3 := n10_42 (as := A1 b) (Ax := Ax) E0.rich E0.cc Pb.pa t1 t2
  have l3 : Pr G Ax (Th b ∊P ∊Q x y ⋎ Th b ∊P' ∊Q x y ≡ᶠ .ex b ((atx x ∊P ⋏ rat y ∊Q) ⋎ (atx x ∊P' ⋏ rat y ∊Q))) := l3
  have l4 := p34_1 (Ax := Ax) P Q hx hy; have l4' := p34_1 (Ax := Ax) P' Q hx hy
  have l5 := cup2 (Ax := Ax) (P.prod Q) (P'.prod Q) hx hy
  exact lin1 E0.cc l1 fun _ => lin1 E0.cc l2 fun _ => lin1 E0.cc l3 fun _ => lin1 E0.cc l4 fun _ => lin1 E0.cc l4' fun _ => lin1 E0.cc l5 fun _ => lin0 (by sig) (by prop)
omit Pb E1 in
/-- **∗34·27**: R = R′ .⊃. R | P = R′ | P. From line 2 to line 3 PM exchange (y) and (z), uncited (∗11·2); here x, y and z are names, generalized in the other order. -/
theorem p34_27 : Pr G Ax (P ≐ P' ⊃ᶠ P.prod Q ≐ P'.prod Q) := by
  have oC := okE P P'
  refine s_impT E0.cc (genC2 E0.rich P2.pa.1 P2.pa.2.1 (u := (P.prod Q).f ≡ᶠ (P'.prod Q).f) (tyI (P.prod Q).ty (P'.prod Q).ty) oC fun x z hx hz => ?_) (s_iff1 E0.cc (k20_15 (P.prod Q) (P'.prod Q))) -- ∗21·15
  show Pr G Ax (_ ⊃ᶠ (rat2 x z (prodF b ∊P ∊Q) ≡ᶠ rat2 x z (prodF b ∊P' ∊Q)))
  rw [open_prodF (tyM Q), open_prodF (tyM Q)]
  refine Th_iffC hx hz (tyM P) (tyM Q) (tyM P') (tyM Q) E0.rich E0.cc oC fun y hy => ?_ -- ∗10·281
  have o := ok2 (tyM Q) hy hz
  exact lin1 E0.cc (atEq (Ax := Ax) P P' hx hy) fun _ => lin0 (by sig) (by prop) -- ∗21·43, ∗11·401
omit Pb in
/-- **∗34·28**: R = R′ .⊃. P | R = P | R′. "Similar proof": (y) has to come within (x) and (z), uncited (∗11·2) as in the model; `EXCHANGES.csv` has the steps. -/
theorem p34_28 : Pr G Ax (Q ≐ Q' ⊃ᶠ P.prod Q ≐ P.prod Q') := by
  have oC := okE Q Q'
  refine s_impT E0.cc (genC2 E0.rich P2.pa.1 P2.pa.2.1 (u := (P.prod Q).f ≡ᶠ (P.prod Q').f) (tyI (P.prod Q).ty (P.prod Q').ty) oC fun x z hx hz => ?_) (s_iff1 E0.cc (k20_15 (P.prod Q) (P.prod Q')))
  show Pr G Ax (_ ⊃ᶠ (rat2 x z (prodF b ∊P ∊Q) ≡ᶠ rat2 x z (prodF b ∊P ∊Q')))
  rw [open_prodF (tyM Q), open_prodF (tyM Q')]
  refine Th_iffC hx hz (tyM P) (tyM Q) (tyM P) (tyM Q') E0.rich E0.cc oC fun y hy => ?_
  have o := ok2 (tyM P) hx hy
  exact lin1 E0.cc (atEq (Ax := Ax) Q Q' hy hz) fun _ => lin0 (by sig) (by prop)
end Dist
section Mid
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [P3 : PrA (A2 c d)] [P4 : PrA (A2 b d)] [P5 : PrA (A2 a d)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b c)] [E2 : Cal G Ax (A2 a c)] [E4 : Cal G Ax (A2 b d)] [E5 : Cal G Ax (A2 a d)]
  [W1 : Prod11 G Ax a b c] [W2 : Prod11 G Ax a c d] [W3 : Prod11 G Ax b c d] [W4 : Prod11 G Ax a b d] (P : Rl G a b) (R R' : Rl G b c) (Q : Rl G c d) [r1 : RdC Ax P] [r2 : RdC Ax R] [r2' : RdC Ax R'] [r3 : RdC Ax Q]
/-- **∗34·29**: R = R′ .⊃. P | R | Q = P | R′ | Q. By ∗34·22 the products are (P | R) | Q, and ∗34·28 gives P | (R | Q): uncited, ∗34·21. -/
theorem p34_29 : Pr G Ax (R ≐ R' ⊃ᶠ prod3 P R Q ≐ prod3 P R' Q) := by
  have l1 : Pr G Ax (R ≐ R' ⊃ᶠ R.prod Q ≐ R'.prod Q) := p34_27 R R' Q -- ∗34·27
  have l2 : Pr G Ax (R.prod Q ≐ R'.prod Q ⊃ᶠ P.prod (R.prod Q) ≐ P.prod (R'.prod Q)) := p34_28 P (R.prod Q) (R'.prod Q) -- ∗34·28
  have k1 : Pr G Ax (prod3 P R Q ≐ P.prod (R.prod Q)) := p34_21 P R Q -- uncited: ∗34·21
  have k2 : Pr G Ax (prod3 P R' Q ≐ P.prod (R'.prod Q)) := p34_21 P R' Q
  have j1 := eqJoin (Ax := Ax) (prod3 P R Q) (P.prod (R.prod Q)) (P.prod (R'.prod Q))
  have j2 := eqJoin (Ax := Ax) (prod3 P R Q) (P.prod (R'.prod Q)) (prod3 P R' Q)
  have j3 := eqTurn (Ax := Ax) (prod3 P R' Q) (P.prod (R'.prod Q))
  exact kl [l1, l2, k1, k2, j1, j2, j3]
end Mid

/-! ## 2. The arrows, domains and converse domains -/

theorem yat_exch (R : Rl G a b) (x : Nat) : rat x R.cv = atx x ∊R := by
  have k := exch_at (a := b) R.cv x
  rw [show exch R.cv = ∊R from exch2 _] at k; exact k.symm
/-- ∗20·33 (∗21·33) for a class: α = ẑ(φz) .≡: z ∈ α .≡. φz, turned as wanted. -/
theorem k20_33 {as : Args} [P : PrA as] [E : Cal G Ax as] (α β : Kls G as) [r : RdC Ax α] : Pr G Ax (α ≐ β ≡ᶠ allN as (∊α ≡ᶠ β.f)) :=
  p20_33 E.rich E.cc P.pa α.ty β.ty (k20_3 α) r.red (leib_subs E.rich E.cc P.pa α.ty E.mm)
section Null
variable {as : Args} [P : PrA as] [E : Cal G Ax as] (K L : Kls G as) [RdC Ax K] [RdC Ax L]
/-- K = Λ .⊃. L = Λ, if L is contained in K: **∗24·13** and **∗22·44**. -/
theorem nulLe (h : Fa G Ax as (∊L ⊃ᶠ ∊K)) : Pr G Ax (K ≐ 𝚲 ⊃ᶠ L ≐ 𝚲) := by
  have k1 : Pr G Ax (K ⋐ 𝚲 ⊃ᶠ L ⋐ 𝚲) := lnI (fc h f0) (p := ∊K ⊃ᶠ ∊(𝚲 : Kls G as)) (q := ∊L ⊃ᶠ ∊(𝚲 : Kls G as)) ⟨tyM _, tyM _⟩ ⟨tyM _, tyM _⟩ (by tauto5)
  exact s_impT E.cc (s_impT E.cc (s_iff1 E.cc (p24_13 K)) k1) (s_iff2 E.cc (p24_13 L))
/-- K = L .⊃: ∃!K .≡. ∃!L. -/
theorem exEq : Pr G Ax (K ≐ L ⊃ᶠ (∃!ᶜ K ≡ᶠ ∃!ᶜ L)) := by
  have k1 := p24_54 (Ax := Ax) K; have k2 := p24_54 (Ax := Ax) L
  have k3 := cEq1 (Ax := Ax) K L 𝚲
  exact kl [k1, k2, k3]
end Null

section Arrow
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [Q0 : PrA (A2 b a)] [Pb : PrA (A1 b)] [X0 : PrA (Xs b a)] [X1 : PrA (Xs b c)]
  [E1 : Cal G Ax (A2 b c)] [E2 : Cal G Ax (A2 a c)] [Eb : Cal G Ax (A1 b)] [F0 : Cal G Ax (Xs b a)] [F1 : Cal G Ax (Xs b c)] [Conv11 G Ax a b] [Arr11 G Ax b a] [Arr11 G Ax b c]
  [W : Prod11 G Ax a b c] (R : Rl G a b) (S : Rl G b c) [r : RdC Ax R] [s : RdC Ax S]
/-- R⃖‘x ∩ S⃗‘z. -/
abbrev meet {x z : Nat} (hx : G x = some a) (hz : G z = some c) : Kls G (A1 b) := capX (ty_refV R.cnv hx) (ty_refV S.hat hz)
/-- **∗34·11**: x(R | S)z .≡. ∃!(R⃖‘x ∩ S⃗‘z). -/
theorem p34_11 {x z : Nat} (hx : G x = some a) (hz : G z = some c) : Pr G Ax (rat2 x z ∊(R.prod S) ≡ᶠ ∃!ᶜ (meet R S hx hz)) := by
  have I := rIs (Ax := Ax) R.cnv hx; have J := rIs (Ax := Ax) S.hat hz
  have k1 : Fa G Ax (A1 b) (inRef R.cnv x ≡ᶠ rat x R.cv) := q18 R.cnv hx -- ∗32·181
  have k2 : Fa G Ax (A1 b) (inRef S.hat z ≡ᶠ rat z ∊S) := q18 S.hat hz -- ∗32·18
  rw [yat_exch] at k1
  have t := ty_Th hx hz (tyM R) (tyM S)
  have l1 : Pr G Ax (rat2 x z ∊(R.prod S) ≡ᶠ .ex b (inRef R.cnv x ⋏ inRef S.hat z)) := iff_syll Eb.cc (p34_1 (Ax := Ax) R S hx hz)
    (n10_281 (as := A1 b) Eb.rich Eb.cc Pb.pa t (q := inRef R.cnv x ⋏ inRef S.hat z) ⟨I.tyx, J.tyx⟩ (lnA (fc k1 (fc k2 f0)) (tyI t ⟨I.tyx, J.tyx⟩) (by tauto5))) -- ∗34·1 . ∗32·18·181
  have l2 : Pr G Ax (.ex b (inRef R.cnv x ⋏ inRef S.hat z) ≡ᶠ .ex b ∊(meet R S hx hz)) := iff_comm' Eb.cc
    (n10_281 (as := A1 b) Eb.rich Eb.cc Pb.pa (tyM (meet R S hx hz)) (q := inRef R.cnv x ⋏ inRef S.hat z) ⟨I.tyx, J.tyx⟩ (I.cap33 J).2) -- ∗22·33
  have l3 : Pr G Ax (∃!ᶜ (meet R S hx hz) ≡ᶠ .ex b ∊(meet R S hx hz)) := p24_5 (meet R S hx hz) -- ∗24·5
  exact iff_syll Eb.cc l1 (iff_syll Eb.cc l2 (iff_comm' Eb.cc l3))
omit P2 Q0 E1 E2 Eb F0 F1 [Conv11 G Ax a b] [Arr11 G Ax b a] [Arr11 G Ax b c] W r s in
theorem ty_meet : TY G (pushN (A2 a c) rnil) (.ex b (inC (A1 b) (lift1 (inRef2 R.cnv) ⋏ inRef2 S.hat))) :=
  ⟨P1.pa.1, in_typed (as := A1 b) (B := pushN (A2 a c) rnil) Pb.pa ⟨q_lift (ty_xIn2 (ty_refV2 R.cnv)) c, q_more2 (ty_xIn2 (ty_refV2 S.hat)) _⟩⟩
/-- x̂ẑ{∃!(R⃖‘x ∩ S⃗‘z)}. The page has "S⃗‘x"; z is meant, as at ∗34·11. -/
def meetR : Rl G a c := ⟨.ex b (inC (A1 b) (lift1 (inRef2 R.cnv) ⋏ inRef2 S.hat)), ty_meet R S⟩
omit E1 E2 Eb F0 F1 [Conv11 G Ax a b] [Arr11 G Ax b a] [Arr11 G Ax b c] W r s in
omit P2 Q0 in
theorem open_meetR {x z : Nat} (hx : G x = some a) (hz : G z = some c) : rat2 x z (meetR R S).f = ∃!ᶜ (meet R S hx hz) := by
  have t2 : TY G (rpush b (rpush c rnil)) (inRef2 S.hat) := ty_xIn2 (ty_refV2 S.hat)
  show RF.ex b (rapply (undN (lenA (A1 b)) (openA (free z))) (rapply (undN (lenA (A1 b)) (under (openA (free x)))) (inC (A1 b) _))) = RF.ex b (inC (A1 b) _)
  rw [apply_inC, apply_inC]
  show RF.ex b (inC (A1 b) (.conj (atx z (rapply (under (under (openA (free x)))) (lift1 (inRef2 R.cnv)))) (atx z (rapply (under (under (openA (free x)))) (inRef2 S.hat))))) = _
  rw [lift1_under, show atx z (lift1 (atx x (inRef2 R.cnv))) = atx x (inRef2 R.cnv) from open_lift1 _ _, open_inRef2 R.cnv hx, fix2 (a := c) (b := b) t2 (fun _ => rfl) rfl rfl, open_inRef2 S.hat hz]; rfl
/-- **∗34·12** [∗21·33 . ∗34·11]: R | S = x̂ẑ{∃!(R⃖‘x ∩ S⃗‘z)}. -/
theorem p34_12 : Pr G Ax (R.prod S ≐ meetR R S) := by
  refine iff_mp' Eb.cc (gen2 Eb.rich (p := ∊(R.prod S) ≡ᶠ (meetR R S).f) (tyI (tyM _) (meetR R S).ty) fun x z hx hz => ?_).2 (k20_33 (R.prod S) (meetR R S)) -- ∗21·33
  show Pr G Ax (_ ≡ᶠ rat2 x z (meetR R S).f)
  rw [open_meetR R S hx hz]
  exact p34_11 R S hx hz -- ∗34·11
end Arrow

namespace Is
variable [Pa : PrA (A1 a)] [Ea : Cal G Ax (A1 a)] {u w : RF} {q r : Kls G (A1 a)} (I : Is Ax u q) (J : Is Ax w r)
include I J
/-- **∗24·561** at two descriptions. -/
theorem ex561 : Pr G Ax (∃!ᶜ (capX I.ty J.ty) ⊃ᶠ .ex a (xIn a u) ⋏ .ex a (xIn a w)) := by
  have k1 : Pr G Ax (∃!ᶜ (q ∩ᶜ r) ⊃ᶠ ∃!ᶜ q ⋏ ∃!ᶜ r) := p24_561 q r
  have k2 : Pr G Ax (∃!ᶜ (q ∩ᶜ r) ≡ᶠ ∃!ᶜ (capX I.ty J.ty)) := n10_281 (as := A1 a) Ea.rich Ea.cc Pa.pa (tyM _) (tyM _) (I.capq J).2
  have k3 : Pr G Ax (.ex a (xIn a u) ≡ᶠ ∃!ᶜ q) := n10_281 (as := A1 a) Ea.rich Ea.cc Pa.pa I.tyx (tyM q) I.mem.2
  have k4 : Pr G Ax (.ex a (xIn a w) ≡ᶠ ∃!ᶜ r) := n10_281 (as := A1 a) Ea.rich Ea.cc Pa.pa J.tyx (tyM r) J.mem.2
  exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin1 Ea.cc k3 fun _ => lin1 Ea.cc k4 fun _ => lin0 (by sig) (by prop)
/-- **∗22·51** at two descriptions: x ∈ α ∩ β .≡. x ∈ β ∩ α. -/
theorem f51 : Fa G Ax (A1 a) (∊(capX I.ty J.ty) ≡ᶠ ∊(capX J.ty I.ty)) := by
  haveI := I.red; haveI := J.red
  have k : Fa G Ax (A1 a) (∊(q ∩ᶜ r) ≡ᶠ ∊(r ∩ᶜ q)) := ⟨tyI (tyM _) (tyM _), by_iff Ea.cc (k22_51 (Ax := Ax) q r) (k20_43 (q ∩ᶜ r) (r ∩ᶜ q))⟩
  exact mkF (fc k (fc (I.capq J) (fc (J.capq I) f0))) (tyI (tyM _) (tyM _)) (by tauto5)
/-- **∗22·621** at two descriptions: α ⊂ β .≡. α = α ∩ β. -/
theorem c621 : Pr G Ax (allN (A1 a) (xIn a u ⊃ᶠ xIn a w) ≡ᶠ IotaS id (A1 a) u (isK (capX I.ty J.ty))) := by
  haveI := I.red; haveI := J.red; haveI := I.redCap J
  have i := I.tyx; have j := J.tyx
  have l1 : Pr G Ax (q ⋐ r ≡ᶠ q ∩ᶜ r ≐ q) := k22_621 q r
  have l2 : Pr G Ax (allN (A1 a) (xIn a u ⊃ᶠ xIn a w) ≡ᶠ q ⋐ r) := lnE (fc I.mem (fc J.mem f0)) ⟨i, j⟩ (q := ∊q ⊃ᶠ ∊r) ⟨tyM _, tyM _⟩ (by tauto5)
  have l3 := k20_43 (Ax := Ax) (q ∩ᶜ r) q
  have l4 := lnE (Ax := Ax) (fc I.mem (fc (I.capq J) f0)) (p := ∊(q ∩ᶜ r) ≡ᶠ ∊q) (q := xIn a u ≡ᶠ ∊(capX I.ty J.ty)) (tyI (tyM _) (tyM _)) (tyI i (tyM _)) (by tauto5)
  exact iff_syll Ea.cc l2 (iff_syll Ea.cc l1 (iff_syll Ea.cc l3 (iff_syll Ea.cc l4 (iff_comm' Ea.cc (I.eqK (capX I.ty J.ty))))))
end Is

section L24
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Py : PrA (Zs a a b)] [Pz : PrA (Zs b a b)] [E0 : Cal G Ax (A2 a b)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Ey : Cal G Ax (Zs a a b)] [Ez : Cal G Ax (Zs b a b)]
  [w : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))] (R : Rl G a b) [r : RdC Ax R]
omit P1 Pz Eb Ez w' k' in
/-- Line (1) of the proof of **∗33·24**, ∃!D‘R .≡. ∃̇!R, for an R between terms of any two types. ∗33·24 itself is in `Star33` for terms of one type, since it speaks of C‘R. -/
theorem h24_1 : Pr G Ax (.ex a (xIn a (uD Ax R)) ≡ᶠ ∃!ᶜ R) := by
  have l1 : Pr G Ax (.ex a (xIn a (uD Ax R)) ≡ᶠ .ex a (.ex b ∊R)) := n10_281 (as := A1 a) Ea.rich Ea.cc Pa.pa (iD R).tyx (tyE (tyM R)) (f13 R).2
  exact iff_syll Ea.cc l1 (iff_comm' Ea.cc (p25_5 R))
omit Py Ea Ey w k in
/-- The same for ᗡ‘R. -/
theorem h24_2 : Pr G Ax (.ex b (xIn b (uI Ax R)) ≡ᶠ ∃!ᶜ R) := by
  have l1 : Pr G Ax (.ex b (xIn b (uI Ax R)) ≡ᶠ .ex b (.ex a R.cv)) := n10_281 (as := A1 b) Eb.rich Eb.cc Pb.pa (iI R).tyx (tyE R.cnv.ty) (f131 R).2
  have l2 : Pr G Ax (.ex b (.ex a R.cv) ≡ᶠ .ex a (.ex b ∊R)) := iff_comm' Eb.cc (ex11_2 (p := ∊R) Eb.rich Eb.cc (tyM R))
  exact iff_syll Eb.cc (iff_syll Eb.cc l1 l2) (iff_comm' Eb.cc (p25_5 R))
end L24

section Ex3
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [Q0 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Pc : PrA (A1 c)] [Z0 : PrA (Zs b a b)] [Z1 : PrA (Zs b b c)] [Z2 : PrA (Zs a a b)] [Z3 : PrA (Zs c b c)] [Q1 : PrA (A2 c b)]
  [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b c)] [E2 : Cal G Ax (A2 a c)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Ec : Cal G Ax (A1 c)] [F0 : Cal G Ax (Zs b a b)] [F1 : Cal G Ax (Zs b b c)] [F2 : Cal G Ax (Zs a a b)] [F3 : Cal G Ax (Zs c b c)]
  [w1 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k1 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [w2 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := c))] [k2 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := c))]
  [w3 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k3 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w4 : D11 (mI (G := G) (Ax := Ax) (a := b) (b := c))] [k4 : D1 (mI (G := G) (Ax := Ax) (a := b) (b := c))]
  [W : Prod11 G Ax a b c] (P : Rl G a b) (Q : Rl G b c) [r1 : RdC Ax P] [r2 : RdC Ax Q]
/-- ᗡ‘P ∩ D‘Q. -/
abbrev mid (Ax : RF → Prop) [PrA (A2 a b)] [PrA (A2 b a)] [PrA (A2 b c)] [Cal G Ax (A2 a b)] [Cal G Ax (A2 b c)] [PrA (A1 b)] (P : Rl G a b) (Q : Rl G b c) : Kls G (A1 b) := capX (ty_dV (mI (Ax := Ax)) P) (ty_dV (mD (Ax := Ax)) Q)
instance : RdC Ax (mid Ax P Q) := (iI (Ax := Ax) P).redCap (iD (Ax := Ax) Q)
omit Z2 Z3 Q1 Ea Ec F2 F3 w3 k3 w4 k4 in
/-- **∗34·3**: ∃̇!(P | Q) .≡. ∃!(ᗡ‘P ∩ D‘Q). -/
theorem p34_3 : Pr G Ax (∃!ᶜ (P.prod Q) ≡ᶠ ∃!ᶜ (mid Ax P Q)) := by
  have rich := Eb.rich; have cc := Eb.cc
  have pb : Predicative b := P1.pa.1
  have tz := ty_triZ (tyM P) (tyM Q)
  have l1 : Pr G Ax (∃!ᶜ (P.prod Q) ≡ᶠ .ex a (.ex c ∊(P.prod Q))) := p25_5 (P.prod Q) -- ∗25·5
  have l2 : Pr G Ax (.ex a (.ex c ∊(P.prod Q)) ≡ᶠ .ex a (.ex c (prodF b ∊P ∊Q))) := n10_281 (as := A2 a c) rich cc P2.pa (tyM _) (P.prod Q).ty (f20_3 (P.prod Q)).2 -- ∗34·1
  have l3 := n11_24 (Ax := Ax) (tyM P) (tyM Q) rich cc -- ∗11·27 . ∗11·24 . ∗11·27
  have l4 : Pr G Ax (.ex b (.ex a (.ex c (triZ ∊P ∊Q))) ≡ᶠ .ex b ∊(mid Ax P Q)) := by
    refine ex_iff rich cc pb (u := .ex a (.ex c (triZ ∊P ∊Q))) ⟨P0.pa.1, P1.pa.2.1, tz⟩ (tyM (mid Ax P Q)) fun z hz => ?_
    rw [show rat z (.ex a (.ex c (triZ ∊P ∊Q))) = .ex a (.ex c (rshift (rat z ∊P) ⋏ lift1 (atx z ∊Q))) from congrArg (fun r => RF.ex a (.ex c r)) (open_triZ z)]
    have t := ty_xat Q hz
    rw [show lift1 (atx z ∊Q) = atx z ∊Q from fix1 t (fun _ => rfl) rfl]
    have m1 := n11_54 (Ax := Ax) rich cc P0.pa.1 P1.pa.2.1 (ty_yat P hz) t -- ∗11·54
    have m2 := p33_131 (Ax := Ax) P hz; have m3 := p33_13 (Ax := Ax) Q hz -- ∗33·13·131
    have m4 := (iI (Ax := Ax) P).cap_at (iD (Ax := Ax) Q) hz -- ∗22·33
    have m4 : Pr G Ax (rat z ∊(mid Ax P Q) ≡ᶠ DoD (mI (Ax := Ax)) P (inAt b z) ⋏ DoD (mD (Ax := Ax)) Q (inAt b z)) := m4
    have m5 : Pr G Ax (.ex a (.ex c (rshift (rat z ∊P) ⋏ atx z ∊Q)) ≡ᶠ DoD (mI (Ax := Ax)) P (inAt b z) ⋏ DoD (mD (Ax := Ax)) Q (inAt b z)) := by
      have m2 : Pr G Ax (_ ≡ᶠ .ex a (rat z ∊P)) := m2; have m3 : Pr G Ax (_ ≡ᶠ .ex c (atx z ∊Q)) := m3
      have m1 : Pr G Ax (.ex a (.ex c (rshift (rat z ∊P) ⋏ atx z ∊Q)) ≡ᶠ .ex a (rat z ∊P) ⋏ .ex c (atx z ∊Q)) := m1
      exact lin1 cc m1 fun _ => lin1 cc m2 fun _ => lin1 cc m3 fun _ => lin0 (by sig) (by prop)
    exact iff_syll cc m5 (iff_comm' cc m4)
  have l5 : Pr G Ax (∃!ᶜ (mid Ax P Q) ≡ᶠ .ex b ∊(mid Ax P Q)) := p24_5 (mid Ax P Q) -- ∗24·5
  exact iff_syll cc l1 (iff_syll cc l2 (iff_syll cc l3 (iff_syll cc l4 (iff_comm' cc l5))))
omit Z2 Z3 Q1 Ea Ec F2 F3 w3 k3 w4 k4 in
/-- **∗34·301** [∗34·3 . Transp]: ᗡ‘P ∩ D‘Q = Λ .≡. P | Q = Λ̇. Uncited: ∗24·51 and ∗25·51. -/
theorem p34_301 : Pr G Ax (mid Ax P Q ≐ 𝚲 ≡ᶠ P.prod Q ≐ 𝚲) := by
  have k1 := p34_3 (Ax := Ax) P Q; have k2 := p24_51 (Ax := Ax) (mid Ax P Q); have k3 := p25_51 (Ax := Ax) (P.prod Q)
  exact lin1 Eb.cc k1 fun _ => lin1 Eb.cc k2 fun _ => lin1 Eb.cc k3 fun _ => lin0 (by sig) (by prop)
omit Z2 Z3 Q1 Ea Ec F2 F3 w3 k3 w4 k4 in
/-- **∗34·31**: ∃̇!(P | Q) .⊃. ∃̇!P . ∃̇!Q. -/
theorem p34_31 : Pr G Ax (∃!ᶜ (P.prod Q) ⊃ᶠ ∃!ᶜ P ⋏ ∃!ᶜ Q) := by
  have l1 := p34_3 (Ax := Ax) P Q -- ∗34·3
  have l2 : Pr G Ax (∃!ᶜ (mid Ax P Q) ⊃ᶠ .ex b (xIn b (uI Ax P)) ⋏ .ex b (xIn b (uD Ax Q))) := (iI (Ax := Ax) P).ex561 (iD (Ax := Ax) Q) -- ∗24·561
  have l3 := h24_2 (Ax := Ax) P; have l4 := h24_1 (Ax := Ax) Q -- ∗33·24
  exact lin1 Eb.cc l1 fun _ => lin1 Eb.cc l2 fun _ => lin1 Eb.cc l3 fun _ => lin1 Eb.cc l4 fun _ => lin0 (by sig) (by prop)
omit Z2 Z3 Q1 Ea Ec F2 F3 w3 k3 w4 k4 in
/-- **∗34·32** [∗34·31 . Transp . ∗25·51]: P = Λ̇ .∨. Q = Λ̇ :⊃. P | Q = Λ̇. -/
theorem p34_32 : Pr G Ax (P ≐ 𝚲 ⋎ Q ≐ 𝚲 ⊃ᶠ P.prod Q ≐ 𝚲) := by
  have o : OK G (P ≐ 𝚲 ⋎ Q ≐ 𝚲) := ⟨okE P 𝚲, okE Q 𝚲⟩
  have k0 := p34_31 (Ax := Ax) P Q; have k1 := p25_51 (Ax := Ax) P; have k2 := p25_51 (Ax := Ax) Q; have k3 := p25_51 (Ax := Ax) (P.prod Q)
  exact lin1 Eb.cc k0 fun _ => lin1 Eb.cc k1 fun _ => lin1 Eb.cc k2 fun _ => lin1 Eb.cc k3 fun _ => lin0 (by sig) (by prop)
omit Z2 Z3 Q1 Ea Ec F2 F3 w3 k3 w4 k4 in
/-- **∗34·35**: ∃̇!R . ᗡ‘R ⊂ D‘P .⊃. ∃̇!(R | P). -/
theorem p34_35 : Pr G Ax (∃!ᶜ P ⋏ allN (A1 b) (xIn b (uI Ax P) ⊃ᶠ xIn b (uD Ax Q)) ⊃ᶠ ∃!ᶜ (P.prod Q)) := by
  have I := iI (Ax := Ax) P; have J := iD (Ax := Ax) Q
  have l1 := h24_2 (Ax := Ax) P -- (1), ∗33·24
  have l2 : Pr G Ax (allN (A1 b) (xIn b (uI Ax P) ⊃ᶠ xIn b (uD Ax Q)) ≡ᶠ DoD (mI (Ax := Ax)) P (isK (mid Ax P Q))) := I.c621 J -- (2), ∗22·621
  have k1 := I.eqK (mid Ax P Q) -- uncited: ∗20·43 at ᗡ‘R, and what follows
  have k2 : Pr G Ax (allN (A1 b) (xIn b (uI Ax P) ≡ᶠ ∊(mid Ax P Q)) ⊃ᶠ (.ex b (xIn b (uI Ax P)) ⊃ᶠ ∃!ᶜ (mid Ax P Q))) := by
    have i := I.tyx; have j := tyM (mid Ax P Q)
    exact s_impT Eb.cc (lnI f0 (tyI i j) (q := xIn b (uI Ax P) ⊃ᶠ ∊(mid Ax P Q)) ⟨i, j⟩ (by tauto5)) (n10_28 (as := A1 b) Eb.rich Eb.cc Pb.pa i j)
  have l3 := p34_3 (Ax := Ax) P Q -- ∗34·3
  have k1 : Pr G Ax (DoD (mI (Ax := Ax)) P (isK (mid Ax P Q)) ≡ᶠ allN (A1 b) (xIn b (uI Ax P) ≡ᶠ ∊(mid Ax P Q))) := k1
  exact lin1 Eb.cc l1 fun _ => lin1 Eb.cc l2 fun _ => lin1 Eb.cc k1 fun _ => lin1 Eb.cc k2 fun _ => lin1 Eb.cc l3 fun _ => lin0 (by sig) (by prop)
omit Z2 Z3 Q1 Ea Ec F2 F3 w3 k3 w4 k4 in
/-- **∗34·351**: ∃̇!R . D‘R ⊂ ᗡ‘P .⊃. ∃̇!(P | R). "Proof as in ∗34·35." Uncited: ∗20·57 and ∗22·51. -/
theorem p34_351 : Pr G Ax (∃!ᶜ Q ⋏ allN (A1 b) (xIn b (uD Ax Q) ⊃ᶠ xIn b (uI Ax P)) ⊃ᶠ ∃!ᶜ (P.prod Q)) := by
  have I := iI (Ax := Ax) P; have J := iD (Ax := Ax) Q
  haveI := J.redCap I
  let K := capX J.ty I.ty
  have l1 := h24_1 (Ax := Ax) Q
  have l2 : Pr G Ax (allN (A1 b) (xIn b (uD Ax Q) ⊃ᶠ xIn b (uI Ax P)) ≡ᶠ DoD (mD (Ax := Ax)) Q (isK K)) := J.c621 I
  have k1 : Pr G Ax (DoD (mD (Ax := Ax)) Q (isK K) ≡ᶠ allN (A1 b) (xIn b (uD Ax Q) ≡ᶠ ∊K)) := J.eqK K
  have k2 : Pr G Ax (allN (A1 b) (xIn b (uD Ax Q) ≡ᶠ ∊K) ⊃ᶠ (.ex b (xIn b (uD Ax Q)) ⊃ᶠ ∃!ᶜ K)) := by
    have i := J.tyx; have j := tyM K
    exact s_impT Eb.cc (lnI f0 (tyI i j) (q := xIn b (uD Ax Q) ⊃ᶠ ∊K) ⟨i, j⟩ (by tauto5)) (n10_28 (as := A1 b) Eb.rich Eb.cc Pb.pa i j)
  have k3 : Pr G Ax (∃!ᶜ K ≡ᶠ ∃!ᶜ (mid Ax P Q)) := n10_281 (as := A1 b) Eb.rich Eb.cc Pb.pa (tyM K) (tyM _) (J.f51 I).2
  have l3 := p34_3 (Ax := Ax) P Q
  exact lin1 Eb.cc l1 fun _ => lin1 Eb.cc l2 fun _ => lin1 Eb.cc k1 fun _ => lin1 Eb.cc k2 fun _ => lin1 Eb.cc k3 fun _ => lin1 Eb.cc l3 fun _ => lin0 (by sig) (by prop)
end Ex3

section Dom
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [P2 : PrA (A2 a a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Py : PrA (Zs a a b)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [E2 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [Ey : Cal G Ax (Zs a a b)]
  [w : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [C : Conv11 G Ax a b] [W : Prod11 G Ax a b a] (R : Rl G a b) [r : RdC Ax R]
/-- **∗34·33**: x ∈ D‘R .≡. x(R | R̆)x. -/
theorem p34_33 {x : Nat} (hx : G x = some a) : Pr G Ax (DoD (mD (Ax := Ax)) R (inAt a x) ≡ᶠ rat2 x x ∊(R.prod R.cnv)) := by
  have l1 := p33_13 (Ax := Ax) R hx -- ∗33·13
  have l2 : Pr G Ax (.ex b (atx x ∊R) ≡ᶠ Th b ∊R ∊R.cnv x x) := by -- ∗4·24 . ∗31·11
    refine ex_iff Ea.rich Ea.cc P0.pa.2.1 (ty_xat R hx) (ty_Th hx hx (tyM R) (tyM R.cnv)) fun y hy => ?_
    rw [at_Th]
    have m := p31_11 (Ax := Ax) R hy hx
    show Pr G Ax (rat2 x y ∊R ≡ᶠ _)
    exact lin1 Ea.cc m fun _ => lin0 (by sig) (by prop)
  exact iff_syll Ea.cc l1 (iff_syll Ea.cc l2 (iff_comm' Ea.cc (p34_1 (Ax := Ax) R R.cnv hx hx))) -- ∗34·1
end Dom

section Mono
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b c)] [E2 : Cal G Ax (A2 a c)] [W : Prod11 G Ax a b c] (R P : Rl G a b) (S Q : Rl G b c) [r1 : RdC Ax R] [r2 : RdC Ax P] [r3 : RdC Ax S] [r4 : RdC Ax Q]
/-- **∗34·34**: R ⋐ P . S ⋐ Q .⊃. R | S ⋐ P | Q. PM cite ∗10·41, which the lines don't use; ∗10·14 seems meant. Here ∗10·1 at each factor. -/
theorem p34_34 : Pr G Ax (R ⋐ P ⋏ S ⋐ Q ⊃ᶠ R.prod S ⋐ P.prod Q) := by
  have oH : OK G (R ⋐ P ⋏ S ⋐ Q) := ⟨okS R P, okS S Q⟩
  refine leAtC _ _ oH fun x z hx hz => ?_ -- (2) . ∗11·11·3
  have l2 : Pr G Ax (R ⋐ P ⋏ S ⋐ Q ⊃ᶠ (Th b ∊R ∊S x z ⊃ᶠ Th b ∊P ∊Q x z)) := Th_impC hx hz (tyM R) (tyM S) (tyM P) (tyM Q) E0.rich E0.cc oH fun y hy => by -- ∗10·11·21·28
    have m1 := atLe (Ax := Ax) R P hx hy; have m2 := atLe (Ax := Ax) S Q hy hz -- ∗23·1; ∗11·2 . ∗10·1
    exact lin1 E0.cc m1 fun _ => lin1 E0.cc m2 fun _ => lin0 (by sig) (by prop) -- (1), ∗3·47
  exact lin1 E0.cc l2 fun _ => lin1 E0.cc (p34_1 (Ax := Ax) R S hx hz) fun _ => lin1 E0.cc (p34_1 (Ax := Ax) P Q hx hz) fun _ => lin0 (by sig) (by prop) -- ∗34·1
end Mono

/-! ### ∗34·36 to ·38 -/

theorem lift_one {a : RTy} {φ : RF} (h : TY G (rpush a rnil) φ) : (lift1 φ : RF) = φ := fix1 h (fun _ => rfl) rfl
theorem exch_sh {p : RF} (h : TY G (rpush a rnil) p) : exch (rshift p) = p := by rw [← exch_one h, exch2]

section DomP
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Pc : PrA (A1 c)] [Q0 : PrA (A2 b a)] [Q1 : PrA (A2 c b)] [Q2 : PrA (A2 c a)]
  [Z0 : PrA (Zs a a b)] [Z1 : PrA (Zs a a c)] [Z2 : PrA (Zs c b c)] [Z3 : PrA (Zs c a c)]
  [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b c)] [E2 : Cal G Ax (A2 a c)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Ec : Cal G Ax (A1 c)] [F0 : Cal G Ax (Zs a a b)] [F1 : Cal G Ax (Zs a a c)] [F2 : Cal G Ax (Zs c b c)] [F3 : Cal G Ax (Zs c a c)]
  [w1 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w2 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := c))] [k2 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := c))]
  [w3 : D11 (mI (G := G) (Ax := Ax) (a := b) (b := c))] [k3 : D1 (mI (G := G) (Ax := Ax) (a := b) (b := c))] [w4 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := c))] [k4 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := c))]
  [W : Prod11 G Ax a b c] (P : Rl G a b) (Q : Rl G b c) [r1 : RdC Ax P] [r2 : RdC Ax Q]
omit Q0 Q2 Z2 Z3 E1 Eb Ec F2 F3 w3 k3 w4 k4 in
/-- D‘(P | Q) ⊂ D‘P, the first half of ∗34·36. -/
theorem l36_1 : Pr G Ax (allN (A1 a) (xIn a (uD Ax (P.prod Q)) ⊃ᶠ xIn a (uD Ax P))) := by
  have rich := Ea.rich; have cc := Ea.cc
  have I := iD (Ax := Ax) (P.prod Q); have J := iD (Ax := Ax) P
  refine gen0 rich Pa.pa.1 (u := xIn a (uD Ax (P.prod Q)) ⊃ᶠ xIn a (uD Ax P)) fun x hx => ?_ -- (1) . ∗10·11
  show Pr G Ax (rat x (xIn a _) ⊃ᶠ rat x (xIn a _))
  rw [open_xIn I.ty, open_xIn J.ty]
  have tP : TY G (rpush b rnil) (atx x ∊P) := ty_xat P hx; have tQ := tyM Q; have pb := P0.pa.2.1; have pc := P1.pa.2.1
  have l1 : Pr G Ax (DoD (mD (Ax := Ax)) (P.prod Q) (inAt a x) ≡ᶠ .ex c (atx x ∊(P.prod Q))) := p33_13 (Ax := Ax) (P.prod Q) hx -- ∗33·13
  have t2 : TY G (rpush b (rpush c rnil)) (lift1 (atx x ∊P) ⋏ exch ∊Q) := ⟨q_lift tP c, q_swap tQ⟩
  have l2 : Pr G Ax (.ex c (atx x ∊(P.prod Q)) ≡ᶠ .ex c (.ex b (lift1 (atx x ∊P) ⋏ exch ∊Q))) := by -- ∗34·1
    refine ex_iff rich cc pc (ty_xat (P.prod Q) hx) (w := .ex b (lift1 (atx x ∊P) ⋏ exch ∊Q)) ⟨pb, t2⟩ fun z hz => ?_
    have m := p34_1 (Ax := Ax) P Q hx hz
    rwa [← open_prodF tQ, show rat2 x z (prodF b ∊P ∊Q) = rat z (.ex b (lift1 (atx x ∊P) ⋏ exch ∊Q)) from congrArg (rat z) (open_prodL tQ x)] at m
  have l3 := ex11_2 (Ax := Ax) (P0 := Q1) rich cc t2 -- ∗11·23
  have e : exch (lift1 (atx x ∊P) ⋏ exch ∊Q) = (rshift (atx x ∊P) ⋏ ∊Q) := by
    show RF.conj (exch (lift1 _)) (exch (exch _)) = _
    rw [lift_one tP, exch_one tP, exch2]
  rw [e] at l3
  have l4 := n11_55 (Ax := Ax) rich cc tP tQ -- ∗11·55
  have l5 := n10_5 (as := A1 b) (Ax := Ax) rich cc Pb.pa (p := atx x ∊P) (q := .ex c ∊Q) tP (tyE tQ) -- ∗10·5
  have l5 : Pr G Ax (.ex b (atx x ∊P ⋏ .ex c ∊Q) ⊃ᶠ .ex b (atx x ∊P) ⋏ .ex b (.ex c ∊Q)) := l5
  have l6 : Pr G Ax (DoD (mD (Ax := Ax)) P (inAt a x) ≡ᶠ .ex b (atx x ∊P)) := p33_13 (Ax := Ax) P hx -- ∗33·13
  have k := iff_syll cc l1 (iff_syll cc l2 (iff_syll cc l3 l4))
  exact s_impT cc (s_iff1 cc k) (s_impT cc (s_fst cc l5) (s_iff2 cc l6))
omit Z0 Z1 E0 Ea Eb F0 F1 w1 k1 w2 k2 in
/-- ᗡ‘(P | Q) ⊂ ᗡ‘Q, the second half. "Similarly." The page has ᗡ‘P in line (2); ᗡ‘Q is meant, as in the proposition. -/
theorem l36_2 : Pr G Ax (allN (A1 c) (xIn c (uI Ax (P.prod Q)) ⊃ᶠ xIn c (uI Ax Q))) := by
  have rich := Ec.rich; have cc := Ec.cc
  have I := iI (Ax := Ax) (P.prod Q); have J := iI (Ax := Ax) Q
  refine gen0 rich Pc.pa.1 (u := xIn c (uI Ax (P.prod Q)) ⊃ᶠ xIn c (uI Ax Q)) fun z hz => ?_
  show Pr G Ax (rat z (xIn c _) ⊃ᶠ rat z (xIn c _))
  rw [open_xIn I.ty, open_xIn J.ty]
  have tQ : TY G (rpush b rnil) (rat z ∊Q) := ty_yat Q hz; have tP := tyM P; have pb := P0.pa.2.1; have pa := P0.pa.1
  have l1 : Pr G Ax (DoD (mI (Ax := Ax)) (P.prod Q) (inAt c z) ≡ᶠ .ex a (rat z ∊(P.prod Q))) := p33_131 (Ax := Ax) (P.prod Q) hz -- ∗33·131
  have t2 : TY G (rpush b (rpush a rnil)) (∊P ⋏ rat z ∊Q) := ⟨tP, q_more tQ _⟩
  have l2 : Pr G Ax (.ex a (rat z ∊(P.prod Q)) ≡ᶠ .ex a (.ex b (∊P ⋏ rat z ∊Q))) := by -- ∗34·1
    refine ex_iff rich cc pa (ty_yat (P.prod Q) hz) (w := .ex b (∊P ⋏ rat z ∊Q)) ⟨pb, t2⟩ fun x hx => ?_
    have m := p34_1 (Ax := Ax) P Q hx hz
    rw [open_swap]
    show Pr G Ax (_ ≡ᶠ .ex b (atx x ∊P ⋏ atx x (rat z ∊Q)))
    rw [show atx x (rat z ∊Q) = rat z ∊Q from fix1 tQ (fun _ => rfl) rfl]
    exact m
  have l3 := ex11_2 (Ax := Ax) (P0 := P0) rich cc t2 -- ∗11·23
  have e : exch (∊P ⋏ rat z ∊Q) = (exch ∊P ⋏ rshift (rat z ∊Q)) := by
    show RF.conj _ (exch _) = _
    rw [exch_one tQ]
  rw [e] at l3
  have t3 : TY G (rpush a (rpush b rnil)) (exch ∊P) := q_swap tP
  have t4 : TY G (rpush a (rpush b rnil)) (rshift (rat z ∊Q)) := q_shift tQ a
  have l3' : Pr G Ax (.ex b (.ex a (exch ∊P ⋏ rshift (rat z ∊Q))) ≡ᶠ .ex b (.ex a (rshift (rat z ∊Q) ⋏ exch ∊P))) := -- ∗4·3
    ex_iff rich cc pb ⟨pa, t3, t4⟩ ⟨pa, t4, t3⟩ fun y hy => ex_iff rich cc pa (q_at (p := exch ∊P ⋏ rshift (rat z ∊Q)) ⟨t3, t4⟩ hy) (q_at (p := rshift (rat z ∊Q) ⋏ exch ∊P) ⟨t4, t3⟩ hy) fun x hx => by
      have o1 := qrat_ok hx (q_at t3 hy); have o2 := qrat_ok hx (q_at t4 hy)
      show Pr G Ax (rat x (atx y (exch ∊P)) ⋏ rat x (atx y (rshift (rat z ∊Q))) ≡ᶠ rat x (atx y (rshift (rat z ∊Q))) ⋏ rat x (atx y (exch ∊P)))
      exact lin0 (by sig) (by prop)
  have l4 := n11_55 (Ax := Ax) (P := Q0) rich cc tQ t3 -- ∗11·55
  have l5 := n10_5 (as := A1 b) (Ax := Ax) rich cc Pb.pa (p := rat z ∊Q) (q := .ex a (exch ∊P)) tQ (tyE (P0 := Q0) t3) -- ∗10·5
  have l5 : Pr G Ax (.ex b (rat z ∊Q ⋏ .ex a (exch ∊P)) ⊃ᶠ .ex b (rat z ∊Q) ⋏ .ex b (.ex a (exch ∊P))) := l5
  have l6 : Pr G Ax (DoD (mI (Ax := Ax)) Q (inAt c z) ≡ᶠ .ex b (rat z ∊Q)) := p33_131 (Ax := Ax) Q hz -- ∗33·131
  have k := iff_syll cc l1 (iff_syll cc l2 (iff_syll cc l3 (iff_syll cc l3' l4)))
  exact s_impT cc (s_iff1 cc k) (s_impT cc (s_fst cc l5) (s_iff2 cc l6))
omit Eb in
/-- **∗34·36**: D‘(P | Q) ⊂ D‘P . ᗡ‘(P | Q) ⊂ ᗡ‘Q. -/
theorem p34_36 : Pr G Ax (allN (A1 a) (xIn a (uD Ax (P.prod Q)) ⊃ᶠ xIn a (uD Ax P)) ⋏ allN (A1 c) (xIn c (uI Ax (P.prod Q)) ⊃ᶠ xIn c (uI Ax Q))) := s_and Ea.cc (l36_1 P Q) (l36_2 P Q)
end DomP

section Mid3
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [P3 : PrA (A2 c d)] [P4 : PrA (A2 b d)] [P5 : PrA (A2 a d)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Pc : PrA (A1 c)] [Pd : PrA (A1 d)] [Q0 : PrA (A2 b a)] [Q1 : PrA (A2 c b)] [Q2 : PrA (A2 d c)] [Q3 : PrA (A2 d b)]
  [Z0 : PrA (Zs b a b)] [Z1 : PrA (Zs b b c)] [Z2 : PrA (Zs c b c)] [Z3 : PrA (Zs c c d)] [Z4 : PrA (Zs b b d)]
  [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b c)] [E2 : Cal G Ax (A2 a c)] [E3 : Cal G Ax (A2 c d)] [E4 : Cal G Ax (A2 b d)] [E5 : Cal G Ax (A2 a d)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Ec : Cal G Ax (A1 c)] [Ed : Cal G Ax (A1 d)]
  [F0 : Cal G Ax (Zs b a b)] [F1 : Cal G Ax (Zs b b c)] [F2 : Cal G Ax (Zs c b c)] [F3 : Cal G Ax (Zs c c d)] [F4 : Cal G Ax (Zs b b d)]
  [w1 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k1 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [w2 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := c))] [k2 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := c))]
  [w3 : D11 (mI (G := G) (Ax := Ax) (a := b) (b := c))] [k3 : D1 (mI (G := G) (Ax := Ax) (a := b) (b := c))] [w4 : D11 (mD (G := G) (Ax := Ax) (a := c) (b := d))] [k4 : D1 (mD (G := G) (Ax := Ax) (a := c) (b := d))]
  [w5 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := d))] [k5 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := d))]
  [W1 : Prod11 G Ax a b c] [W2 : Prod11 G Ax a c d] [W3 : Prod11 G Ax b c d] [W4 : Prod11 G Ax a b d] (P : Rl G a b) (R : Rl G b c) (Q : Rl G c d) [r1 : RdC Ax P] [r2 : RdC Ax R] [r3 : RdC Ax Q]
omit Q3 Ea Ed in
/-- **∗34·361**: ∃̇!R . D‘R ⊂ ᗡ‘P . ᗡ‘R ⊂ D‘Q .⊃. ∃̇!(P | R | Q). -/
theorem p34_361 : Pr G Ax (∃!ᶜ R ⋏ allN (A1 b) (xIn b (uD Ax R) ⊃ᶠ xIn b (uI Ax P)) ⋏ allN (A1 c) (xIn c (uI Ax R) ⊃ᶠ xIn c (uD Ax Q)) ⊃ᶠ ∃!ᶜ (prod3 P R Q)) := by
  have cc := Eb.cc
  have I := iD (Ax := Ax) R; have J := iI (Ax := Ax) P; have K := iD (Ax := Ax) (R.prod Q)
  have l1 := p34_35 (Ax := Ax) R Q -- (1), ∗34·35
  have m1 : Fa G Ax (A1 b) (xIn b (uD Ax (R.prod Q)) ⊃ᶠ xIn b (uD Ax R)) := ⟨⟨K.tyx, I.tyx⟩, l36_1 R Q⟩ -- ∗34·36
  have l2 : Pr G Ax (allN (A1 b) (xIn b (uD Ax R) ⊃ᶠ xIn b (uI Ax P)) ⊃ᶠ allN (A1 b) (xIn b (uD Ax (R.prod Q)) ⊃ᶠ xIn b (uI Ax P))) := lnI (fc m1 f0) ⟨I.tyx, J.tyx⟩ ⟨K.tyx, J.tyx⟩ (by tauto5) -- (2); uncited: ∗22·44
  have l3 := p34_351 (Ax := Ax) P (R.prod Q) -- ∗34·351
  have k : Pr G Ax (∃!ᶜ (prod3 P R Q) ≡ᶠ ∃!ᶜ (P.prod (R.prod Q))) := .mp (p34_21 (Ax := Ax) P R Q) (exEq (Ax := Ax) (prod3 P R Q) (P.prod (R.prod Q))) -- uncited: ∗34·21
  exact lin1 cc l1 fun _ => lin1 cc l2 fun _ => lin1 cc l3 fun _ => lin1 cc k fun _ => lin0 (by sig) (by prop)
end Mid3

section Fld1
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [P2 : PrA (A2 a a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Z0 : PrA (Zs a a b)] [Z1 : PrA (Zs a a a)] [Z2 : PrA (Zs a b a)]
  [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [E2 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [F0 : Cal G Ax (Zs a a b)] [F1 : Cal G Ax (Zs a a a)] [F2 : Cal G Ax (Zs a b a)]
  [w1 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w2 : D11 (mI (G := G) (Ax := Ax) (a := b) (b := a))] [k2 : D1 (mI (G := G) (Ax := Ax) (a := b) (b := a))]
  [w3 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [k3 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [w4 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := a))] [k4 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := a))]
  [w5 : D11 (mC (G := G) (Ax := Ax) (a := a))] [k5 : D1 (mC (G := G) (Ax := Ax) (a := a))]
  [W : Prod11 G Ax a b a] (P : Rl G a b) (Q : Rl G b a) [r1 : RdC Ax P] [r2 : RdC Ax Q]
omit Eb in
/-- **∗34·37**: C‘(P | Q) ⊂ D‘P ∪ ᗡ‘Q. The page cites ∗33·161, which gives D‘R ⊂ C‘R and not this; ∗33·16 is wanted. -/
theorem p34_37 : Pr G Ax (allN (A1 a) (xIn a (uC Ax (P.prod Q)) ⊃ᶠ ∊(cupX (iD (Ax := Ax) P).ty (iI (Ax := Ax) Q).ty))) := by
  have I := iD (Ax := Ax) (P.prod Q); have J := iI (Ax := Ax) (P.prod Q); have I' := iD (Ax := Ax) P; have J' := iI (Ax := Ax) Q; have M := iC (Ax := Ax) (P.prod Q)
  let q1 := (mD (Ax := Ax)).K (P.prod Q); let q2 := (mI (Ax := Ax)).K (P.prod Q); let q3 := (mD (Ax := Ax)).K P; let q4 := (mI (Ax := Ax)).K Q
  have l1 : Pr G Ax (q1 ⋐ q3) := .mp (l36_1 (Ax := Ax) P Q) (lnI (fc I.mem (fc I'.mem f0)) ⟨I.tyx, I'.tyx⟩ (q := ∊q1 ⊃ᶠ ∊q3) ⟨tyM _, tyM _⟩ (by tauto5)) -- ∗34·36
  have l2 : Pr G Ax (q2 ⋐ q4) := .mp (l36_2 (Ax := Ax) P Q) (lnI (fc J.mem (fc J'.mem f0)) ⟨J.tyx, J'.tyx⟩ (q := ∊q2 ⊃ᶠ ∊q4) ⟨tyM _, tyM _⟩ (by tauto5))
  have l3 : Pr G Ax (q1 ∪ᶜ q2 ⋐ q3 ∪ᶜ q4) := .mp (s_and Ea.cc l1 l2) (p22_72 Ea.rich Ea.cc Pa.pa Ea.three q1.ty q2.ty q3.ty q4.ty (Ea.cup q1 q2) (Ea.cup q3 q4)) -- ∗22·72
  exact .mp l3 (lnI (fc (I.cupq J) (fc (I'.cupq J') (fc (fC16 (P.prod Q)) f0))) (p := ∊(q1 ∪ᶜ q2) ⊃ᶠ ∊(q3 ∪ᶜ q4)) ⟨tyM _, tyM _⟩ ⟨M.tyx, tyM _⟩ (by tauto5)) -- ∗33·16
end Fld1

/-! ## 3. Relations between terms of one type: ∗34·302, ·38, ·5 to ·63, ·73 -/

section Hom0
variable [P0 : PrA (A2 a a)] [E0 : Cal G Ax (A2 a a)] [W : Prod11 G Ax a a a] (R S P Q : Rl G a a) [r : RdC Ax R] [s : RdC Ax S] [r1 : RdC Ax P] [r2 : RdC Ax Q]
/-- **∗34·5** [∗34·1 . (∗34·02)]: xR²y .≡. (∃z) . xRz . zRy. -/
theorem p34_5 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : Pr G Ax (rat2 x y ∊R.sq ≡ᶠ Th a ∊R ∊R x y) := p34_1 R R hx hy
/-- "xRz . zRw . wRy" as a function of z and w. -/
def three51 (R : Rl G a a) (x y : Nat) : RF := (rshift (atx x ∊R) ⋏ ∊R) ⋏ rat y ∊R
/-- **∗34·51**: xR³y .≡. (∃z,w) . xRz . zRw . wRy. -/
theorem p34_51 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : Pr G Ax (rat2 x y ∊R.cu ≡ᶠ .ex a (.ex a (three51 R x y))) := by
  have rich := E0.rich; have cc := E0.cc; have pa := P0.pa.1
  have tx : TY G (rpush a rnil) (atx x ∊R) := ty_xat R hx; have ty : TY G (rpush a rnil) (rat y ∊R) := ty_yat R hy; have tR := tyM R
  have t1 : TY G (pushN (A2 a a) rnil) (lift1 (atx x ∊R) ⋏ exch ∊R) := ⟨q_lift tx a, q_swap tR⟩
  have l1 := p34_1 (Ax := Ax) R.sq R hx hy -- ∗34·1 . (∗34·03)
  have l2 : Pr G Ax (Th a ∊R.sq ∊R x y ≡ᶠ .ex a (rat y ∊R ⋏ .ex a (lift1 (atx x ∊R) ⋏ exch ∊R))) := by -- ∗34·5
    refine ex_iff rich cc pa (ty_Th hx hy (tyM R.sq) tR) (w := rat y ∊R ⋏ .ex a (lift1 (atx x ∊R) ⋏ exch ∊R)) ⟨ty, tyE t1⟩ fun w hw => ?_
    rw [at_Th]
    have m := p34_5 (Ax := Ax) R hx hw
    have o := ok2 tR hw hy
    show Pr G Ax (_ ≡ᶠ rat w (rat y ∊R) ⋏ rat w (.ex a (lift1 (atx x ∊R) ⋏ exch ∊R)))
    rw [show rat w (.ex a (lift1 (atx x ∊R) ⋏ exch ∊R)) = Th a ∊R ∊R x w by rw [← open_prodF tR]; exact congrArg (rat w) (open_prodL tR x).symm, open_swap]
    exact lin1 cc m fun _ => lin0 (by sig) (by prop)
  have l3 := n11_55 (Ax := Ax) rich cc ty t1 -- ∗11·55
  have t2 : TY G (pushN (A2 a a) rnil) (rshift (rat y ∊R) ⋏ (lift1 (atx x ∊R) ⋏ exch ∊R)) := ⟨q_shift ty a, t1⟩
  have l4 := ex11_2 (Ax := Ax) rich cc t2 -- ∗11·2
  have e : exch (rshift (rat y ∊R) ⋏ (lift1 (atx x ∊R) ⋏ exch ∊R)) = (rat y ∊R ⋏ (rshift (atx x ∊R) ⋏ ∊R)) := by
    show RF.conj (exch (rshift (rat y ∊R))) (RF.conj (exch (lift1 (atx x ∊R))) (exch (exch ∊R))) = _
    rw [exch_sh ty, lift_one tx, exch_one tx, exch2]
  rw [e] at l4
  have t3 : TY G (pushN (A2 a a) rnil) (rat y ∊R ⋏ (rshift (atx x ∊R) ⋏ ∊R)) := ⟨q_more ty _, q_shift tx a, tR⟩
  have t4 : TY G (pushN (A2 a a) rnil) (three51 R x y) := ⟨⟨q_shift tx a, tR⟩, q_more ty _⟩
  have l5 : Pr G Ax (.ex a (.ex a (rat y ∊R ⋏ (rshift (atx x ∊R) ⋏ ∊R))) ≡ᶠ .ex a (.ex a (three51 R x y))) := n10_281 (as := A2 a a) rich cc P0.pa t3 t4 (lnA f0 (tyI t3 t4) (by tauto5)) -- ∗4·3
  exact iff_syll cc l1 (iff_syll cc l2 (iff_syll cc (iff_comm' cc l3) (iff_syll cc l4 l5)))
/-- **∗34·52** [∗34·21]: R³ = R | R². -/
theorem p34_52 : Pr G Ax (R.cu ≐ R.prod R.sq) := p34_21 R R R
/-- **∗34·54**: xRx .⊃. xR²x. -/
theorem p34_54 {x : Nat} (hx : G x = some a) : Pr G Ax (rat2 x x ∊R ⊃ᶠ rat2 x x ∊R.sq) := by
  have l1 := Th_I (Ax := Ax) hx hx (tyM R) (tyM R) hx -- ∗10·24
  exact lin1 E0.cc l1 fun _ => lin1 E0.cc (p34_5 (Ax := Ax) R hx hx) fun _ => lin0 (by sig) (by prop) -- ∗4·24, ∗34·5
/-- "xRy . yRz .⊃. xSz" as a function of x, y and z. -/
def three55 (R S : Rl G a a) : RF := rshift ∊R ⋏ ∊R ⊃ᶠ lift1 ∊S
omit P0 E0 W r s in
theorem open_three55 [PrA (A2 a a)] (x : Nat) : rapply (under (under (openA (free x)))) (three55 R S) = (rshift (atx x ∊R) ⋏ ∊R ⊃ᶠ lift1 (atx x ∊S)) := by
  show RF.imp (.conj (rapply _ (rshift ∊R)) (rapply _ ∊R)) (rapply _ (lift1 ∊S)) = _
  rw [under_shift, fix2 (s := under (under (openA (free x)))) (tyM R) (fun _ => rfl) rfl rfl, lift1_under]
omit s in
/-- **∗34·55** [∗34·5 . ∗10·23]: R² ⋐ S .≡: xRy . yRz .⊃ₓ,ᵧ,₂. xSz. Uncited: ∗11·2, for (x,z,y) and (x,y,z). -/
theorem p34_55 : Pr G Ax (R.sq ⋐ S ≡ᶠ .all a (.all a (.all a (three55 R S)))) := by
  have rich := E0.rich; have cc := E0.cc; have pa := P0.pa.1
  have tR := tyM R; have tS := tyM S; have tq := (R.prod R).ty
  have t3 : TY G (rpush a (rpush a (rpush a rnil))) (three55 R S) := ⟨⟨q_shift tR a, q_more2 tR _⟩, q_lift tS a⟩
  have l1 : Pr G Ax (R.sq ⋐ S ≡ᶠ allN (A2 a a) (prodF a ∊R ∊R ⊃ᶠ ∊S)) := lnE (fc (f20_3 (R.prod R)) f0) (p := ∊R.sq ⊃ᶠ ∊S) ⟨tyM R.sq, tS⟩ ⟨tq, tS⟩ (by
    show ∀ v, (∀ p ∈ [(∊R.sq ≡ᶠ prodF a ∊R ∊R)], pv v p) → _; tauto5) -- ∗34·5
  refine iff_syll cc l1 (all_iff rich cc pa (u := .all a (prodF a ∊R ∊R ⊃ᶠ ∊S)) (w := .all a (.all a (three55 R S))) ⟨pa, tq, tS⟩ ⟨pa, pa, t3⟩ fun x hx => ?_)
  have tx : TY G (rpush a rnil) (atx x ∊R) := ty_xat R hx; have ts : TY G (rpush a rnil) (atx x ∊S) := ty_xat S hx
  have t1 : TY G (pushN (A2 a a) rnil) (lift1 (atx x ∊R) ⋏ exch ∊R) := ⟨q_lift tx a, q_swap tR⟩
  show Pr G Ax (.all a (atx x (prodF a ∊R ∊R) ⊃ᶠ atx x ∊S) ≡ᶠ .all a (.all a (rapply (under (under (openA (free x)))) (three55 R S))))
  rw [open_prodL tR, open_three55]
  have k := ex23 (Ax := Ax) rich cc t1 ts -- ∗10·23
  have l2 : Pr G Ax (.all a (.ex a (lift1 (atx x ∊R) ⋏ exch ∊R) ⊃ᶠ atx x ∊S) ≡ᶠ .all a (.all a (lift1 (atx x ∊R) ⋏ exch ∊R ⊃ᶠ rshift (atx x ∊S)))) := iff_comm' cc (all_iff rich cc pa k.1.1.1 k.1.1.2 fun z hz => by
    have i := QTrace.inst (Ax := Ax) hz k.1 pa
    exact .mp k.2 i)
  have l3 := c11_2 (Ax := Ax) (p := lift1 (atx x ∊R) ⋏ exch ∊R ⊃ᶠ rshift (atx x ∊S)) ⟨t1, q_shift ts a⟩ -- ∗11·2
  have e : exch (lift1 (atx x ∊R) ⋏ exch ∊R ⊃ᶠ rshift (atx x ∊S)) = (rshift (atx x ∊R) ⋏ ∊R ⊃ᶠ lift1 (atx x ∊S)) := by
    show RF.imp (.conj (exch (lift1 (atx x ∊R))) (exch (exch ∊R))) (exch (rshift (atx x ∊S))) = _
    rw [exch_sh ts, lift_one tx, exch_one tx, exch2, lift_one ts]
  rw [e] at l3
  exact iff_syll cc l2 l3
omit s in
/-- ∗34·55 at three names: ∗11·1. -/
theorem l55 {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) : Pr G Ax (R.sq ⋐ S ⊃ᶠ (rat2 x y ∊R ⋏ rat2 y z ∊R ⊃ᶠ rat2 x z ∊S)) := by
  have pa := P0.pa.1; have cc := E0.cc
  have tR := tyM R; have tS := tyM S
  have t3 : TY G (rpush a (rpush a (rpush a rnil))) (three55 R S) := ⟨⟨q_shift tR a, q_more2 tR _⟩, q_lift tS a⟩
  have i1 := QTrace.inst (Ax := Ax) hx (u := .all a (.all a (three55 R S))) ⟨pa, pa, t3⟩ pa
  have i1 : Pr G Ax (.all a (.all a (.all a (three55 R S))) ⊃ᶠ .all a (.all a (rapply (under (under (openA (free x)))) (three55 R S)))) := i1
  rw [open_three55] at i1
  have tx : TY G (rpush a rnil) (atx x ∊R) := ty_xat R hx; have ts : TY G (rpush a rnil) (atx x ∊S) := ty_xat S hx
  have i2 := at_two (a := a) (b := a) (Ax := Ax) (u := rshift (atx x ∊R) ⋏ ∊R ⊃ᶠ lift1 (atx x ∊S)) cc pa pa ⟨⟨q_shift tx a, tR⟩, q_lift ts a⟩ hy hz
  have e : rat2 y z (rshift (atx x ∊R) ⋏ ∊R ⊃ᶠ lift1 (atx x ∊S)) = (rat2 x y ∊R ⋏ rat2 y z ∊R ⊃ᶠ rat2 x z ∊S) := by
    show RF.imp (.conj (rat z (atx y (rshift (atx x ∊R)))) _) (rat z (atx y (lift1 (atx x ∊S)))) = _
    rw [show atx y (rshift (atx x ∊R)) = rshift (rat y (atx x ∊R)) from under_shift _ _, ratShift, show atx y (lift1 (atx x ∊S)) = atx x ∊S from open_lift1 _ _]
  rw [e] at i2
  exact s_impT cc (s_iff1 cc (p34_55 R S)) (s_impT cc i1 i2)
end Hom0

section Hom1
variable [P0 : PrA (A2 a a)] [Pa : PrA (A1 a)] [E0 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [W : Prod11 G Ax a a a] (R S : Rl G a a) [r : RdC Ax R] [s : RdC Ax S]
omit Ea in
/-- **∗34·6**: (R ∩̇ S)² ⋐ R² ∩̇ S². In the fourth line the page has "(∃z) . xSz . zSy" for "(∃z) . xRz . zRy"; PM, 1912: "for first S read R". -/
theorem p34_6 : Pr G Ax ((R ∩ᶜ S).sq ⋐ R.sq ∩ᶜ S.sq) := by
  refine leAt _ _ fun x y hx hy => ?_ -- (1) . ∗11·11
  have t1 := ty_Th hx hy (tyM R) (tyM R); have t2 := ty_Th hx hy (tyM S) (tyM S)
  have l1 := p34_5 (Ax := Ax) (R ∩ᶜ S) hx hy -- ∗34·5
  have l2 : Pr G Ax (Th a ∊(R ∩ᶜ S) ∊(R ∩ᶜ S) x y ≡ᶠ .ex a ((atx x ∊R ⋏ rat y ∊R) ⋏ (atx x ∊S ⋏ rat y ∊S))) := by -- ∗23·33 . ∗10·281; ∗4·3 . ∗10·281
    refine ex_iff E0.rich E0.cc P0.pa.1 (ty_Th hx hy (tyM _) (tyM _)) ⟨t1, t2⟩ fun z hz => ?_
    show Pr G Ax (_ ≡ᶠ rat z (atx x ∊R ⋏ rat y ∊R) ⋏ rat z (atx x ∊S ⋏ rat y ∊S))
    rw [at_Th, at_Th, at_Th]
    exact lin1 E0.cc (cap2 (Ax := Ax) R S hx hz) fun _ => lin1 E0.cc (cap2 (Ax := Ax) R S hz hy) fun _ => lin0 (by sig) (by prop)
  have l3 := n10_5 (as := A1 a) (Ax := Ax) E0.rich E0.cc Pa.pa t1 t2 -- ∗10·5
  have l3 : Pr G Ax (.ex a ((atx x ∊R ⋏ rat y ∊R) ⋏ (atx x ∊S ⋏ rat y ∊S)) ⊃ᶠ Th a ∊R ∊R x y ⋏ Th a ∊S ∊S x y) := l3
  have l4 := p34_5 (Ax := Ax) R hx hy; have l4' := p34_5 (Ax := Ax) S hx hy -- ∗34·5
  have l5 := cap2 (Ax := Ax) R.sq S.sq hx hy -- ∗23·33
  exact lin1 E0.cc l1 fun _ => lin1 E0.cc l2 fun _ => lin1 E0.cc l3 fun _ => lin1 E0.cc l4 fun _ => lin1 E0.cc l4' fun _ => lin1 E0.cc l5 fun _ => lin0 (by sig) (by prop)
/-- **∗34·62**: (R ⊍ S)² = R² ⊍ R | S ⊍ S | R ⊍ S². By ∗23·71 the sum is ((R² ⊍ R | S) ⊍ S | R) ⊍ S². Uncited: ∗23·7. -/
theorem p34_62 : Pr G Ax ((R ∪ᶜ S).sq ≐ ((R.sq ∪ᶜ R.prod S) ∪ᶜ S.prod R) ∪ᶜ S.sq) := by
  have l1 : Pr G Ax ((R ∪ᶜ S).sq ≐ R.prod (R ∪ᶜ S) ∪ᶜ S.prod (R ∪ᶜ S)) := p34_26 R S (R ∪ᶜ S) -- ∗34·26
  have m1 : Pr G Ax (R.prod (R ∪ᶜ S) ≐ R.sq ∪ᶜ R.prod S) := p34_25 R R S; have m2 : Pr G Ax (S.prod (R ∪ᶜ S) ≐ S.prod R ∪ᶜ S.sq) := p34_25 S R S -- ∗34·25
  have l2 := k22_73 (Ax := Ax) (R.prod (R ∪ᶜ S)) (S.prod (R ∪ᶜ S)) (R.sq ∪ᶜ R.prod S) (S.prod R ∪ᶜ S.sq) -- uncited: ∗23·73
  have l3 := k22_7 (Ax := Ax) (R.sq ∪ᶜ R.prod S) (S.prod R) S.sq -- uncited: ∗23·7
  have j1 := eqJoin (Ax := Ax) (R ∪ᶜ S).sq (R.prod (R ∪ᶜ S) ∪ᶜ S.prod (R ∪ᶜ S)) ((R.sq ∪ᶜ R.prod S) ∪ᶜ (S.prod R ∪ᶜ S.sq))
  have j2 := eqJoin (Ax := Ax) (R ∪ᶜ S).sq ((R.sq ∪ᶜ R.prod S) ∪ᶜ (S.prod R ∪ᶜ S.sq)) (((R.sq ∪ᶜ R.prod S) ∪ᶜ S.prod R) ∪ᶜ S.sq)
  have j3 := eqTurn (Ax := Ax) (((R.sq ∪ᶜ R.prod S) ∪ᶜ S.prod R) ∪ᶜ S.sq) ((R.sq ∪ᶜ R.prod S) ∪ᶜ (S.prod R ∪ᶜ S.sq))
  exact kl [l1, m1, m2, l2, l3, j1, j2, j3]
end Hom1

section Cnv63
variable [P0 : PrA (A2 a a)] [E0 : Cal G Ax (A2 a a)] [W : Prod11 G Ax a a a] [C : Cnv11 G Ax a a] (R : Rl G a a) [r : RdC Ax R]
/-- (Cnv‘R)² = (Cnv‘R) | (Cnv‘R), the descriptions with the smallest scope. -/
abbrev cnvSq (R : Rl G a a) : Rl G a a := prK (ty_cnvM R) (ty_cnvM R)
omit W in
theorem cnvF : Fa G Ax (A2 a a) (∊R.cnv ≡ᶠ cnvM R) := mkF (fc (f31_11 (Ax := Ax) R) (fc (f31_131 (Ax := Ax) R) f0)) (tyI (tyM _) (ty_cnvM R)) (by tauto5)
/-- **∗34·63**: Cnv‘(R²) = (Cnv‘R)². -/
theorem p34_63 : Pr G Ax (CnvD R.sq (isRel (A2 a a) (cnvSq R))) := by
  haveI : RdC Ax (cnvSq R) := rd_prK (cnvF (Ax := Ax) R) (cnvF (Ax := Ax) R)
  have k : Fa G Ax (A2 a a) (cnvM R.sq ≡ᶠ ∊(cnvSq R)) := gen2 E0.rich (tyI (ty_cnvM _) (tyM _)) fun x y hx hy => by
    show Pr G Ax (rat2 x y (cnvM R.sq) ≡ᶠ _)
    rw [show rat2 x y (cnvM R.sq) = cnvAt R.sq x y from open_xDy (ty_cnvV _) x y]
    have l1 := p31_131 (Ax := Ax) R.sq hx hy -- ∗31·131
    have l2 := p34_5 (Ax := Ax) R hy hx -- ∗34·5
    have l3 : Pr G Ax (Th a ∊R ∊R y x ≡ᶠ Th a ∊R.cnv ∊R.cnv x y) := by -- the printed line, with R̆: ∗31·131 . ∗10·281, and ∗31·11, uncited
      refine ex_iff E0.rich E0.cc P0.pa.1 (ty_Th hy hx (tyM R) (tyM R)) (ty_Th hx hy (tyM R.cnv) (tyM R.cnv)) fun z hz => ?_
      rw [at_Th, at_Th]
      have m1 := p31_131 (Ax := Ax) R hx hz; have m2 := p31_131 (Ax := Ax) R hz hy
      rw [show cnvAt R x z = rat2 x z (cnvM R) from (open_xDy (ty_cnvV _) x z).symm] at m1
      rw [show cnvAt R z y = rat2 z y (cnvM R) from (open_xDy (ty_cnvV _) z y).symm] at m2
      have n1 : Pr G Ax (rat2 x z ∊R.cnv ≡ᶠ rat2 x z (cnvM R)) := Fa.at2 E0.cc (cnvF (Ax := Ax) R) hx hz; have n2 : Pr G Ax (rat2 z y ∊R.cnv ≡ᶠ rat2 z y (cnvM R)) := Fa.at2 E0.cc (cnvF (Ax := Ax) R) hz hy
      exact lin1 E0.cc m1 fun _ => lin1 E0.cc m2 fun _ => lin1 E0.cc n1 fun _ => lin1 E0.cc n2 fun _ => lin0 (by sig) (by prop)
    have l3' : Pr G Ax (Th a ∊R.cnv ∊R.cnv x y ≡ᶠ Th a (cnvM R) (cnvM R) x y) := -- from R̆ to Cnv‘R: ∗31·131, and ∗31·11, uncited
      Th_iff hx hy (tyM R.cnv) (tyM R.cnv) (ty_cnvM R) (ty_cnvM R) E0.rich E0.cc fun z hz => by
        have n1 : Pr G Ax (rat2 x z ∊R.cnv ≡ᶠ rat2 x z (cnvM R)) := Fa.at2 E0.cc (cnvF (Ax := Ax) R) hx hz; have n2 : Pr G Ax (rat2 z y ∊R.cnv ≡ᶠ rat2 z y (cnvM R)) := Fa.at2 E0.cc (cnvF (Ax := Ax) R) hz hy
        exact lin1 E0.cc n1 fun _ => lin1 E0.cc n2 fun _ => lin0 (by sig) (by prop)
    have l4 := prK_at (Ax := Ax) (ty_cnvM R) (ty_cnvM R) hx hy -- ∗34·5, for (Cnv‘R)²
    exact iff_syll E0.cc l1 (iff_syll E0.cc l2 (iff_syll E0.cc l3 (iff_syll E0.cc l3' (iff_comm' E0.cc l4))))
  exact by_iff E0.cc k.2 (put_43 (ty_cnvV R.sq) (isCnv R.sq) (cnvSq R))
end Cnv63

section Hom2
variable [P0 : PrA (A2 a a)] [Pa : PrA (A1 a)] [Pz : PrA (Zs a a a)] [E0 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [Ez : Cal G Ax (Zs a a a)]
  [w1 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [w2 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := a))] [k2 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := a))]
  [w3 : D11 (mC (G := G) (Ax := Ax) (a := a))] [k3 : D1 (mC (G := G) (Ax := Ax) (a := a))] [W : Prod11 G Ax a a a] (R P Q : Rl G a a) [r : RdC Ax R] [r1 : RdC Ax P] [r2 : RdC Ax Q]
/-- **∗34·302**: C‘P ∩ C‘Q = Λ .⊃. P | Q = Λ̇ . Q | P = Λ̇. -/
theorem p34_302 : Pr G Ax (capX (iC (Ax := Ax) P).ty (iC (Ax := Ax) Q).ty ≐ 𝚲 ⊃ᶠ P.prod Q ≐ 𝚲 ⋏ Q.prod P ≐ 𝚲) := by
  haveI := (iC (Ax := Ax) P).redCap (iC Q)
  let K := capX (iC (Ax := Ax) P).ty (iC (Ax := Ax) Q).ty
  have f := (iC (Ax := Ax) P).cap33 (iC Q)
  have g1 : Fa G Ax (A1 a) (∊(mid Ax P Q) ≡ᶠ _) := (iI (Ax := Ax) P).cap33 (iD Q); have g2 : Fa G Ax (A1 a) (∊(mid Ax Q P) ≡ᶠ _) := (iI (Ax := Ax) Q).cap33 (iD P)
  have l1 : Pr G Ax (K ≐ 𝚲 ⊃ᶠ mid Ax P Q ≐ 𝚲) := nulLe K (mid Ax P Q) (mkF (fc f (fc g1 (fc (fC16 P) (fc (f34 P) (fc (fC16 Q) (fc (f34 Q) f0)))))) ⟨tyM _, tyM _⟩ (by tauto5)) -- ∗33·16; uncited: ∗22·49 and ∗24·13
  have l2 : Pr G Ax (K ≐ 𝚲 ⊃ᶠ mid Ax Q P ≐ 𝚲) := nulLe K (mid Ax Q P) (mkF (fc f (fc g2 (fc (fC16 P) (fc (f34 P) (fc (fC16 Q) (fc (f34 Q) f0)))))) ⟨tyM _, tyM _⟩ (by tauto5)) -- and ∗22·51
  have m1 := p34_301 (Ax := Ax) P Q; have m2 := p34_301 (Ax := Ax) Q P -- ∗34·301
  show Pr G Ax (K ≐ 𝚲 ⊃ᶠ _)
  exact lin1 Ea.cc l1 fun _ => lin1 Ea.cc l2 fun _ => lin1 Ea.cc m1 fun _ => lin1 Ea.cc m2 fun _ => lin0 (by sig) (by prop)
/-- **∗34·38** [∗34·37 . ∗33·161 . ∗22·72]: C‘(P | Q) ⊂ C‘P ∪ C‘Q. Uncited: ∗22·44. -/
theorem p34_38 : Pr G Ax (allN (A1 a) (xIn a (uC Ax (P.prod Q)) ⊃ᶠ ∊(cupX (iC (Ax := Ax) P).ty (iC (Ax := Ax) Q).ty))) := by
  have M := iC (Ax := Ax) (P.prod Q); have I := iD (Ax := Ax) P; have J := iI (Ax := Ax) Q; have I' := iC (Ax := Ax) P; have J' := iC (Ax := Ax) Q
  let q1 := (mD (Ax := Ax)).K P; let q2 := (mI (Ax := Ax)).K Q; let q3 := (mC (Ax := Ax)).K P; let q4 := (mC (Ax := Ax)).K Q
  have l1 : Pr G Ax (q1 ⋐ q3) := .mp (by_and1 Ea.cc (p33_161 P)) (lnI (fc I.mem (fc I'.mem f0)) ⟨I.tyx, I'.tyx⟩ (q := ∊q1 ⊃ᶠ ∊q3) ⟨tyM _, tyM _⟩ (by tauto5)) -- ∗33·161
  have l2 : Pr G Ax (q2 ⋐ q4) := .mp (by_and2 Ea.cc (p33_161 Q)) (lnI (fc J.mem (fc J'.mem f0)) ⟨J.tyx, J'.tyx⟩ (q := ∊q2 ⊃ᶠ ∊q4) ⟨tyM _, tyM _⟩ (by tauto5))
  have l3 : Pr G Ax (q1 ∪ᶜ q2 ⋐ q3 ∪ᶜ q4) := .mp (s_and Ea.cc l1 l2) (p22_72 Ea.rich Ea.cc Pa.pa Ea.three q1.ty q2.ty q3.ty q4.ty (Ea.cup q1 q2) (Ea.cup q3 q4)) -- ∗22·72
  have l4 : Pr G Ax (allN (A1 a) (xIn a (uC Ax (P.prod Q)) ⊃ᶠ ∊(cupX I.ty J.ty))) := p34_37 P Q -- ∗34·37
  have l3 : Fa G Ax (A1 a) (∊(q1 ∪ᶜ q2) ⊃ᶠ ∊(q3 ∪ᶜ q4)) := ⟨⟨tyM _, tyM _⟩, l3⟩
  exact .mp l4 (lnI (fc l3 (fc (I.cupq J) (fc (I'.cupq J') f0))) (p := xIn a (uC Ax (P.prod Q)) ⊃ᶠ ∊(cupX I.ty J.ty)) ⟨M.tyx, tyM _⟩ ⟨M.tyx, tyM _⟩ (by tauto5)) -- uncited: ∗22·44
/-- D‘R ∩ ᗡ‘R. -/
abbrev DmI (Ax : RF → Prop) [PrA (A2 a a)] [Cal G Ax (A2 a a)] [PrA (A1 a)] (R : Rl G a a) : Kls G (A1 a) := capX (ty_dV (mD (Ax := Ax)) R) (ty_dV (mI (Ax := Ax)) R)
instance : RdC Ax (DmI Ax R) := (iD (Ax := Ax) R).redCap (iI (Ax := Ax) R)
omit w3 k3 in
/-- **∗34·53** [∗34·3]: ∃̇!R² .≡. ∃!(D‘R ∩ ᗡ‘R). Uncited: ∗20·57 and ∗22·51. -/
theorem p34_53 : Pr G Ax (∃!ᶜ R.sq ≡ᶠ ∃!ᶜ (DmI Ax R)) := iff_syll Ea.cc (p34_3 (Ax := Ax) R R) (n10_281 (as := A1 a) Ea.rich Ea.cc Pa.pa (tyM _) (tyM _) ((iI (Ax := Ax) R).f51 (iD R)).2)
omit w3 k3 in
/-- **∗34·531** [∗34·53 . Transp]: D‘R ∩ ᗡ‘R = Λ .≡. R² = Λ̇. Uncited: ∗24·51 and ∗25·51. -/
theorem p34_531 : Pr G Ax (DmI Ax R ≐ 𝚲 ≡ᶠ R.sq ≐ 𝚲) := by
  have k1 := p34_53 (Ax := Ax) R; have k2 := p24_51 (Ax := Ax) (DmI Ax R); have k3 := p25_51 (Ax := Ax) R.sq
  exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin1 Ea.cc k3 fun _ => lin0 (by sig) (by prop)
/-- **∗34·56** [∗34·36·38]: D‘R² ⊂ D‘R . ᗡ‘R² ⊂ ᗡ‘R . C‘R² ⊂ C‘R. Uncited: ∗22·56. -/
theorem p34_56 : Pr G Ax (allN (A1 a) (xIn a (uD Ax R.sq) ⊃ᶠ xIn a (uD Ax R)) ⋏ allN (A1 a) (xIn a (uI Ax R.sq) ⊃ᶠ xIn a (uI Ax R)) ⋏ allN (A1 a) (xIn a (uC Ax R.sq) ⊃ᶠ xIn a (uC Ax R))) := by
  have k := p34_36 (Ax := Ax) R R -- ∗34·36
  have I := iC (Ax := Ax) R; have M := iC (Ax := Ax) R.sq
  haveI := I.red
  let q := (mC (Ax := Ax)).K R
  have m : Fa G Ax (A1 a) (∊(q ∪ᶜ q) ≡ᶠ ∊q) := ⟨tyI (tyM _) (tyM _), by_iff Ea.cc (p22_56 (Ax := Ax) Ea.rich Ea.cc Pa.pa Ea.three Ea.mm q.ty I.red.red (Ea.cup q q)) (k20_43 (q ∪ᶜ q) q)⟩ -- uncited: ∗22·56
  have l : Pr G Ax (allN (A1 a) (xIn a (uC Ax R.sq) ⊃ᶠ xIn a (uC Ax R))) := .mp (p34_38 (Ax := Ax) R R) (lnI (fc m (fc (I.cupq I) (fc I.mem f0))) (p := xIn a (uC Ax R.sq) ⊃ᶠ ∊(cupX I.ty I.ty)) ⟨M.tyx, tyM _⟩ ⟨M.tyx, I.tyx⟩ (by tauto5)) -- ∗34·38
  exact s_and Ea.cc (by_and1 Ea.cc k) (s_and Ea.cc (by_and2 Ea.cc k) l)
/-- **∗34·73**: C‘P ∩ C‘Q = Λ .⊃. (P ⊍ Q)² = P² ⊍ Q². -/
theorem p34_73 : Pr G Ax (capX (iC (Ax := Ax) P).ty (iC (Ax := Ax) Q).ty ≐ 𝚲 ⊃ᶠ (P ∪ᶜ Q).sq ≐ P.sq ∪ᶜ Q.sq) := by
  have l1 := p34_302 (Ax := Ax) P Q -- ∗34·302
  have a1 := cCup2 (Ax := Ax) (P.prod Q) 𝚲 P.sq; have a2 := p25_24 (Ax := Ax) P.sq -- ∗25·24
  have a3 := eqJoin (Ax := Ax) (P.sq ∪ᶜ P.prod Q) (P.sq ∪ᶜ 𝚲) P.sq
  have b1 := k22_73 (Ax := Ax) (P.sq ∪ᶜ P.prod Q) (Q.prod P) P.sq 𝚲
  have b2 := eqJoin (Ax := Ax) ((P.sq ∪ᶜ P.prod Q) ∪ᶜ Q.prod P) (P.sq ∪ᶜ 𝚲) P.sq
  have c1 := cCup1 (Ax := Ax) ((P.sq ∪ᶜ P.prod Q) ∪ᶜ Q.prod P) P.sq Q.sq
  have l3 := p34_62 (Ax := Ax) P Q -- ∗34·62
  have j := eqJoin (Ax := Ax) (P ∪ᶜ Q).sq (((P.sq ∪ᶜ P.prod Q) ∪ᶜ Q.prod P) ∪ᶜ Q.sq) (P.sq ∪ᶜ Q.sq)
  haveI := (iC (Ax := Ax) P).redCap (iC Q)
  exact kl [l1, a1, a2, a3, b1, b2, c1, l3, j]
end Hom2

/-! ## 4. Symmetrical and transitive relations: ∗34·7 to ·703, ·8 to ·85 -/

/-- P̆ = Cnv‘P, as xP̆y .≡ₓ,ᵧ. x(Cnv‘P)y  [∗31·12]. -/
theorem cnvG [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [Cnv11 G Ax a b] (P : Rl G a b) [RdC Ax P] : Fa G Ax (A2 b a) (∊P.cnv ≡ᶠ cnvM P) := mkF (fc (f31_11 (Ax := Ax) P) (fc (f31_131 (Ax := Ax) P) f0)) (tyI (tyM _) (ty_cnvM P)) (by tauto5)
section Self
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [P2 : PrA (A2 a a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)]
  [Z0 : PrA (Zs a a b)] [Z1 : PrA (Zs a a a)] [Z2 : PrA (Zs a b a)] [Z3 : PrA (Zs b a b)] [Z4 : PrA (Zs b b a)]
  [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [E2 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)]
  [F0 : Cal G Ax (Zs a a b)] [F1 : Cal G Ax (Zs a a a)] [F2 : Cal G Ax (Zs a b a)] [F3 : Cal G Ax (Zs b a b)] [F4 : Cal G Ax (Zs b b a)]
section Seven
variable [C1 : Cnv11 G Ax a b] [C2 : Cnv11 G Ax b a] [C3 : Cnv11 G Ax a a] [W : Prod11 G Ax a b a] (S : Rl G a b) [r : RdC Ax S]
omit Pa Pb Z0 Z1 Z2 Z3 Z4 Ea Eb F0 F1 F2 F3 F4 in
/-- **∗34·7**: Cnv‘(S | S̆) = S | S̆. -/
theorem p34_7 : Pr G Ax (CnvD (S.prod S.cnv) (isRel (A2 a a) (S.prod S.cnv))) := by
  haveI := rd_prK (cnvG (Ax := Ax) S.cnv) (mkF f0 (tyI (tyM S.cnv) (tyM S.cnv)) (by tauto5) : Fa G Ax (A2 b a) (∊S.cnv ≡ᶠ ∊S.cnv))
  let K1 := S.cnv.cnv.prod S.cnv; let K2 := prK (ty_cnvM S.cnv) (tyM S.cnv)
  have l1 : Fa G Ax (A2 a a) (cnvM (S.prod S.cnv) ≡ᶠ ∊K1) := ⟨tyI (ty_cnvM _) (tyM _), iff_mp' E2.cc (p34_2 (Ax := Ax) S S.cnv) (put_43 (ty_cnvV (S.prod S.cnv)) (isCnv (S.prod S.cnv)) K1)⟩ -- ∗34·2
  have l2 : Fa G Ax (A2 a a) (∊(S.prod S.cnv) ≡ᶠ ∊K2) := ⟨tyI (tyM _) (tyM _), by_iff E2.cc (p34_202 (Ax := Ax) S S.cnv) (k20_43 (S.prod S.cnv) K2)⟩ -- ∗34·202
  have l3 : Fa G Ax (A2 a a) (K1.f ≡ᶠ K2.f) := prod_congr E2.rich E2.cc (cnvG (Ax := Ax) S.cnv) (mkF f0 (tyI (tyM S.cnv) (tyM S.cnv)) (by tauto5)) -- uncited: ∗31·12
  have k := mkF (as := A2 a a) (fc l1 (fc l2 (fc l3 (fc (f20_3 (Ax := Ax) K1) (fc (f20_3 (Ax := Ax) K2) f0))))) (q := cnvM (S.prod S.cnv) ≡ᶠ ∊(S.prod S.cnv)) (tyI (ty_cnvM _) (tyM _)) (by tauto5)
  exact by_iff E2.cc k.2 (put_43 (ty_cnvV (S.prod S.cnv)) (isCnv (S.prod S.cnv)) (S.prod S.cnv))
omit Pa Pb Z0 Z1 Z2 Z3 Z4 Ea Eb F0 F1 F2 F3 F4 C3 W in
/-- **∗34·701** [∗34·2·203]: Cnv‘(S̆ | S) = S̆ | S. -/
theorem p34_701 [PrA (A2 b b)] [Cal G Ax (A2 b b)] [Cnv11 G Ax b b] [Prod11 G Ax b a b] : Pr G Ax (CnvD (S.cnv.prod S) (isRel (A2 b b) (S.cnv.prod S))) := by
  haveI := rd_prK (mkF f0 (tyI (tyM S.cnv) (tyM S.cnv)) (by tauto5) : Fa G Ax (A2 b a) (∊S.cnv ≡ᶠ ∊S.cnv)) (cnvG (Ax := Ax) S.cnv)
  let K1 := S.cnv.prod S.cnv.cnv; let K2 := prK (tyM S.cnv) (ty_cnvM S.cnv)
  have l1 : Fa G Ax (A2 b b) (cnvM (S.cnv.prod S) ≡ᶠ ∊K1) := ⟨tyI (ty_cnvM _) (tyM _), iff_mp' E2.cc (p34_2 (Ax := Ax) S.cnv S) (put_43 (ty_cnvV (S.cnv.prod S)) (isCnv (S.cnv.prod S)) K1)⟩
  have l2 : Fa G Ax (A2 b b) (∊(S.cnv.prod S) ≡ᶠ ∊K2) := ⟨tyI (tyM _) (tyM _), by_iff E2.cc (p34_203 (Ax := Ax) S.cnv S) (k20_43 (S.cnv.prod S) K2)⟩
  have l3 : Fa G Ax (A2 b b) (K1.f ≡ᶠ K2.f) := prod_congr E2.rich E2.cc (mkF f0 (tyI (tyM S.cnv) (tyM S.cnv)) (by tauto5)) (cnvG (Ax := Ax) S.cnv)
  have k := mkF (as := A2 b b) (fc l1 (fc l2 (fc l3 (fc (f20_3 (Ax := Ax) K1) (fc (f20_3 (Ax := Ax) K2) f0))))) (q := cnvM (S.cnv.prod S) ≡ᶠ ∊(S.cnv.prod S)) (tyI (ty_cnvM _) (tyM _)) (by tauto5)
  exact by_iff E2.cc k.2 (put_43 (ty_cnvV (S.cnv.prod S)) (isCnv (S.cnv.prod S)) (S.cnv.prod S))
end Seven
variable [w1 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w2 : D11 (mI (G := G) (Ax := Ax) (a := b) (b := a))] [k2 : D1 (mI (G := G) (Ax := Ax) (a := b) (b := a))]
  [w3 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [k3 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [w4 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := a))] [k4 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := a))]
  [w5 : D11 (mC (G := G) (Ax := Ax) (a := a))] [k5 : D1 (mC (G := G) (Ax := Ax) (a := a))]
omit Z3 Z4 Eb F3 F4 in
/-- **∗34·702**: C‘(S | S̆) = D‘S. -/
theorem p34_702 [C1 : Conv11 G Ax a b] [W : Prod11 G Ax a b a] (S : Rl G a b) [r : RdC Ax S] : Pr G Ax (IotaEq id (A1 a) (uC Ax (S.prod S.cnv)) (uD Ax S)) := by
  have rich := Ea.rich; have cc := Ea.cc
  have M := iC (Ax := Ax) (S.prod S.cnv); have I := iD (Ax := Ax) S; have J := iI (Ax := Ax) S.cnv
  have l1 : Fa G Ax (A1 a) (xIn a (uC Ax (S.prod S.cnv)) ⊃ᶠ ∊(cupX I.ty J.ty)) := ⟨⟨M.tyx, tyM _⟩, p34_37 (Ax := Ax) S S.cnv⟩ -- ∗34·37
  have l2 := I.toF2 J (p33_21 (Ax := Ax) S) -- ∗33·21
  have l3 : Fa G Ax (A1 a) (xIn a (uC Ax (S.prod S.cnv)) ⊃ᶠ xIn a (uD Ax S)) := mkF (fc l1 (fc l2 (fc (I.cup34 J) f0))) ⟨M.tyx, I.tyx⟩ (by tauto5) -- (1); uncited: ∗22·56
  have l4 : Fa G Ax (A1 a) (xIn a (uD Ax S) ⊃ᶠ xIn a (uC Ax (S.prod S.cnv))) := ⟨⟨I.tyx, M.tyx⟩, gen0 rich Pa.pa.1 (u := xIn a (uD Ax S) ⊃ᶠ xIn a (uC Ax (S.prod S.cnv))) fun x hx => by -- (2) . ∗10·11
    show Pr G Ax (rat x (xIn a (uD Ax S)) ⊃ᶠ rat x (xIn a (uC Ax (S.prod S.cnv))))
    rw [open_xIn I.ty, open_xIn M.ty]
    change Pr G Ax (DoD (mD (Ax := Ax)) S (inAt a x) ⊃ᶠ DoD (mC (Ax := Ax)) (S.prod S.cnv) (inAt a x))
    have m1 : Pr G Ax (DoD (mD (Ax := Ax)) S (inAt a x) ≡ᶠ .ex b (atx x ∊S)) := p33_13 (Ax := Ax) S hx -- ∗33·13
    have m2 : Pr G Ax (.ex b (atx x ∊S) ≡ᶠ Th b ∊S ∊S.cnv x x) := by -- ∗31·11
      refine ex_iff rich cc P0.pa.2.1 (ty_xat S hx) (ty_Th hx hx (tyM S) (tyM S.cnv)) fun y hy => ?_
      rw [at_Th]
      have m := p31_11 (Ax := Ax) S hy hx
      show Pr G Ax (rat2 x y ∊S ≡ᶠ _)
      exact lin1 cc m fun _ => lin0 (by sig) (by prop)
    have m3 := p34_1 (Ax := Ax) S S.cnv hx hx -- ∗34·1
    have m4 := p33_17 (Ax := Ax) (S.prod S.cnv) hx hx -- ∗33·17
    exact lin1 cc m1 fun _ => lin1 cc m2 fun _ => lin1 cc m3 fun _ => lin1 cc m4 fun _ => lin0 (by sig) (by prop)⟩
  exact M.ofF2 I (mkF (fc l3 (fc l4 f0)) (tyI M.tyx I.tyx) (by tauto5)) -- uncited: ∗22·41
end Self

section Self3
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [P2 : PrA (A2 b b)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)]
  [Z1 : PrA (Zs b b b)] [Z3 : PrA (Zs b a b)] [Z4 : PrA (Zs b b a)]
  [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [E2 : Cal G Ax (A2 b b)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)]
  [F1 : Cal G Ax (Zs b b b)] [F3 : Cal G Ax (Zs b a b)] [F4 : Cal G Ax (Zs b b a)]
  [w1 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [w2 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k2 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))]
  [w3 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := b))] [k3 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := b))] [w4 : D11 (mI (G := G) (Ax := Ax) (a := b) (b := b))] [k4 : D1 (mI (G := G) (Ax := Ax) (a := b) (b := b))]
  [w5 : D11 (mC (G := G) (Ax := Ax) (a := b))] [k5 : D1 (mC (G := G) (Ax := Ax) (a := b))]
/-- **∗34·703**: C‘(S̆ | S) = ᗡ‘S. "Similar proof." -/
theorem p34_703 [C1 : Conv11 G Ax a b] [W : Prod11 G Ax b a b] (S : Rl G a b) [r : RdC Ax S] : Pr G Ax (IotaEq id (A1 b) (uC Ax (S.cnv.prod S)) (uI Ax S)) := by
  have rich := Eb.rich; have cc := Eb.cc
  have M := iC (Ax := Ax) (S.cnv.prod S); have I := iD (Ax := Ax) S.cnv; have J := iI (Ax := Ax) S
  have l1 : Fa G Ax (A1 b) (xIn b (uC Ax (S.cnv.prod S)) ⊃ᶠ ∊(cupX I.ty J.ty)) := ⟨⟨M.tyx, tyM _⟩, p34_37 (Ax := Ax) S.cnv S⟩ -- ∗34·37
  have l2 := J.toF2 I (p33_2 (Ax := Ax) S) -- ∗33·2
  have l3 : Fa G Ax (A1 b) (xIn b (uC Ax (S.cnv.prod S)) ⊃ᶠ xIn b (uI Ax S)) := mkF (fc l1 (fc l2 (fc (I.cup34 J) f0))) ⟨M.tyx, J.tyx⟩ (by tauto5)
  have l4 : Fa G Ax (A1 b) (xIn b (uI Ax S) ⊃ᶠ xIn b (uC Ax (S.cnv.prod S))) := ⟨⟨J.tyx, M.tyx⟩, gen0 rich Pb.pa.1 (u := xIn b (uI Ax S) ⊃ᶠ xIn b (uC Ax (S.cnv.prod S))) fun y hy => by
    show Pr G Ax (rat y (xIn b (uI Ax S)) ⊃ᶠ rat y (xIn b (uC Ax (S.cnv.prod S))))
    rw [open_xIn J.ty, open_xIn M.ty]
    change Pr G Ax (DoD (mI (Ax := Ax)) S (inAt b y) ⊃ᶠ DoD (mC (Ax := Ax)) (S.cnv.prod S) (inAt b y))
    have m1 : Pr G Ax (DoD (mI (Ax := Ax)) S (inAt b y) ≡ᶠ .ex a (rat y ∊S)) := p33_131 (Ax := Ax) S hy -- ∗33·131
    have m2 : Pr G Ax (.ex a (rat y ∊S) ≡ᶠ Th a ∊S.cnv ∊S y y) := by -- ∗31·11
      refine ex_iff rich cc P0.pa.1 (ty_yat S hy) (ty_Th hy hy (tyM S.cnv) (tyM S)) fun x hx => ?_
      rw [at_Th]
      have m := p31_11 (Ax := Ax) S hy hx
      show Pr G Ax (rat x (rat y ∊S) ≡ᶠ _)
      rw [show rat x (rat y ∊S) = rat2 x y ∊S from open_swap _ _ _]
      exact lin1 cc m fun _ => lin0 (by sig) (by prop)
    have m3 := p34_1 (Ax := Ax) S.cnv S hy hy -- ∗34·1
    have m4 := p33_17 (Ax := Ax) (S.cnv.prod S) hy hy -- ∗33·17
    exact lin1 cc m1 fun _ => lin1 cc m2 fun _ => lin1 cc m3 fun _ => lin1 cc m4 fun _ => lin0 (by sig) (by prop)⟩
  exact M.ofF2 J (mkF (fc l3 (fc l4 f0)) (tyI M.tyx J.tyx) (by tauto5))
end Self3

section SymTr
variable [P0 : PrA (A2 a a)] [Pa : PrA (A1 a)] [Px : PrA (Xs a a)] [Z0 : PrA (Zs a a a)] [E0 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a a)] [F0 : Cal G Ax (Zs a a a)]
  [w1 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [w2 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := a))] [k2 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := a))]
  [C : Conv11 G Ax a a] [K' : Arr11 G Ax a a] [W : Prod11 G Ax a a a] (R : Rl G a a) [r : RdC Ax R]
/-- "R = R̆ . R² ⋐ R": R is symmetrical and transitive. -/
def Hs [PrA (A2 a a)] (R : Rl G a a) : RF := R ≐ R.cnv ⋏ R.sq ⋐ R
omit Pa Px Z0 E0 Ea Ex F0 w1 k1 w2 k2 C K' W r in
theorem okHs : OK G (Hs R) := ⟨okE R R.cnv, okS R.sq R⟩
omit Px Ex K' in
/-- **∗34·8**: R = R̆ . R² ⋐ R .⊃. R = R² = R | R̆. "α = β = γ" is "α = β . β = γ". Uncited in (3): ∗21·43. -/
theorem p34_8 : Pr G Ax (Hs R ⊃ᶠ R ≐ R.sq ⋏ R.sq ≐ R.prod R.cnv) := by
  have cc := E0.cc
  have l1 : Pr G Ax (R ≐ R.cnv ⊃ᶠ R.sq ≐ R.prod R.cnv) := p34_28 R R R.cnv -- (1) ∗34·28
  have l5 : Pr G Ax (Hs R ⊃ᶠ R ⋐ R.sq) := leAtC _ _ (okHs R) fun x y hx hy => by -- (4) . ∗11·11·3
    have m1 := p34_33 (Ax := Ax) R hx; have m2 := p33_14 (Ax := Ax) R hx hy -- (2) ∗34·33 . ∗33·14
    have m3 := atEq (Ax := Ax) R.sq (R.prod R.cnv) hx hx -- (3)
    have m4 := atLe (Ax := Ax) R.sq R hx hx -- ∗23·1
    have m5 := Th_I (Ax := Ax) (p := ∊R) (q := ∊R) hx hy (tyM R) (tyM R) hx -- ∗10·24
    have m6 := p34_5 (Ax := Ax) R hx hy -- ∗34·5
    show Pr G Ax (R ≐ R.cnv ⋏ R.sq ⋐ R ⊃ᶠ _)
    exact lin1 cc l1 fun _ => lin1 cc m1 fun _ => lin1 cc m2 fun _ => lin1 cc m3 fun _ => lin1 cc m4 fun _ => lin1 cc m5 fun _ => lin1 cc m6 fun _ => lin0 (by sig) (by prop)
  have l7 := k22_41 (Ax := Ax) R R.sq -- (5) . (6) . ∗23·41
  show Pr G Ax (R ≐ R.cnv ⋏ R.sq ⋐ R ⊃ᶠ _)
  have l5 : Pr G Ax (R ≐ R.cnv ⋏ R.sq ⋐ R ⊃ᶠ R ⋐ R.sq) := l5
  exact lin1 cc l1 fun _ => lin1 cc l5 fun _ => lin1 cc l7 fun _ => lin0 (by sig) (by prop)
omit Px Ex K' in
/-- **∗34·81** [∗34·8 . ∗4·71]: R = R̆ . R² ⋐ R .≡. R = R̆ . R² = R. Uncited: ∗23·41 or ·42, and R = R² turned round. -/
theorem p34_81 : Pr G Ax (Hs R ≡ᶠ R ≐ R.cnv ⋏ R.sq ≐ R) := by
  have l1 := p34_8 (Ax := Ax) R
  have l2 := eqTurn (Ax := Ax) R R.sq; have l3 := k22_41 (Ax := Ax) R.sq R
  have l1 : Pr G Ax (R ≐ R.cnv ⋏ R.sq ⋐ R ⊃ᶠ R ≐ R.sq ⋏ R.sq ≐ R.prod R.cnv) := l1
  show Pr G Ax (R ≐ R.cnv ⋏ R.sq ⋐ R ≡ᶠ _)
  exact lin1 E0.cc l1 fun _ => lin1 E0.cc l2 fun _ => lin1 E0.cc l3 fun _ => lin0 (by sig) (by prop)
omit Px Ex K' in
/-- **∗34·82**: R = R̆ . R² ⋐ R .⊃: x ∈ D‘R .≡. xRx. Uncited in (2): ∗21·43. -/
theorem p34_82 {x : Nat} (hx : G x = some a) : Pr G Ax (Hs R ⊃ᶠ (DoD (mD (Ax := Ax)) R (inAt a x) ≡ᶠ rat2 x x ∊R)) := by
  have l1 := p34_33 (Ax := Ax) R hx -- (1) ∗34·33
  have l2 := p34_8 (Ax := Ax) R -- (2) ∗34·8
  have m1 := atEq (Ax := Ax) R R.sq hx hx; have m2 := atEq (Ax := Ax) R.sq (R.prod R.cnv) hx hx
  exact lin1 E0.cc l1 fun _ => lin1 E0.cc l2 fun _ => lin1 E0.cc m1 fun _ => lin1 E0.cc m2 fun _ => lin0 (by sig) (by prop)
/-- "R⃖‘x = R⃖‘y". -/
abbrev eqL [PrA (A2 a a)] [PrA (A1 a)] (R : Rl G a a) (x y : Nat) : RF := IotaEq id (A1 a) (refV R.cnv x) (refV R.cnv y)
omit Z0 F0 w1 k1 w2 k2 in
/-- **∗34·83**: R = R̆ . R² ⋐ R . xRy .⊃. R⃖‘x = R⃖‘y. Uncited: ∗21·43. ∗32·111 has the class first, as ∗20·57 wants it, and p. 257 lets ∗20·57 go. -/
theorem p34_83 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : Pr G Ax (Hs R ⋏ rat2 x y ∊R ⊃ᶠ eqL R x y) := by
  have cc := E0.cc
  have oH : OK G (Hs R ⋏ rat2 x y ∊R) := ⟨okHs R, ok2 (tyM R) hx hy⟩
  let K := R.cnv.sec x hx; let L := R.cnv.sec y hy
  have I := rIs (Ax := Ax) R.cnv hx; have J := rIs (Ax := Ax) R.cnv hy
  have l1 : Pr G Ax (Hs R ⋏ rat2 x y ∊R ⊃ᶠ allN (A1 a) (K.f ≡ᶠ L.f)) := genC E0.rich Pa.pa.1 oH (u := K.f ≡ᶠ L.f) (tyI K.ty L.ty) fun z hz => by -- ∗10·11·21
    have e : ∀ (w : Nat) (hw : G w = some a), rat z (R.cnv.sec w hw).f = rat2 w z ∊R := fun w hw => by
      have k := cv_at R z w; rw [← k]; exact open_swap _ _ _
    show Pr G Ax (_ ⊃ᶠ (rat z (R.cnv.sec x hx).f ≡ᶠ rat z (R.cnv.sec y hy).f))
    rw [e x hx, e y hy]
    have m1 := atEq (Ax := Ax) R R.cnv hy hx; have m2 := p31_11 (Ax := Ax) R hy hx -- ∗31·11
    have m3 := l55 (Ax := Ax) R R hy hx hz; have m4 := l55 (Ax := Ax) R R hx hy hz -- ∗34·55
    show Pr G Ax ((R ≐ R.cnv ⋏ R.sq ⋐ R) ⋏ _ ⊃ᶠ _)
    exact lin1 cc m1 fun _ => lin1 cc m2 fun _ => lin1 cc m3 fun _ => lin1 cc m4 fun _ => lin0 (by sig) (by prop)
  haveI := Sec1.at_ (Ax := Ax) (P := R.cnv) x hx; haveI := Sec1.at_ (Ax := Ax) (P := R.cnv) y hy
  have l2 := k20_15 (Ax := Ax) K L -- ∗20·15
  have l3 := k20_43 (Ax := Ax) K L
  have l4 : Pr G Ax (allN (A1 a) (∊K ≡ᶠ ∊L) ≡ᶠ allN (A1 a) (inRef R.cnv x ≡ᶠ inRef R.cnv y)) := lnE (fc I.mem (fc J.mem f0)) (tyI (tyM K) (tyM L)) (tyI I.tyx J.tyx) (by tauto5) -- ∗32·111
  have l5 := I.eq43 J
  exact s_impT cc l1 (s_impT cc (s_iff1 cc l2) (s_impT cc (s_iff1 cc l3) (s_impT cc (s_iff1 cc l4) (s_iff2 cc l5))))
omit Z0 F0 w1 k1 w2 k2 W r in
/-- R⃖‘x = R⃖‘y .⊃: xRz .≡. yRz  [∗32·181 . ∗20·31 . ∗10·1]. -/
theorem l84 {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) : Pr G Ax (eqL R x y ⊃ᶠ (rat2 x z ∊R ≡ᶠ rat2 y z ∊R)) := by
  have cc := E0.cc
  have I := rIs (Ax := Ax) R.cnv hx; have J := rIs (Ax := Ax) R.cnv hy
  have l1 := I.eq43 J
  have i := QTrace.inst (Ax := Ax) hz (u := inRef R.cnv x ≡ᶠ inRef R.cnv y) (tyI I.tyx J.tyx) Pa.pa.1
  have i : Pr G Ax (allN (A1 a) (inRef R.cnv x ≡ᶠ inRef R.cnv y) ⊃ᶠ (rat z (inRef R.cnv x) ≡ᶠ rat z (inRef R.cnv y))) := i
  rw [open_xIn I.ty, open_xIn J.ty] at i
  have m1 := p32_181 (Ax := Ax) R hx hz; have m2 := p32_181 (Ax := Ax) R hy hz
  have m1 : Pr G Ax (IotaS id (A1 a) (refV R.cnv x) (inAt a z) ≡ᶠ rat2 x z ∊R) := m1
  have m2 : Pr G Ax (IotaS id (A1 a) (refV R.cnv y) (inAt a z) ≡ᶠ rat2 y z ∊R) := m2
  exact lin1 cc l1 fun _ => lin1 cc i fun _ => lin1 cc m1 fun _ => lin1 cc m2 fun _ => lin0 (by sig) (by prop)
/-- **∗34·84**: R = R̆ . R² ⋐ R . y ∈ D‘R . R⃖‘x = R⃖‘y .⊃. xRy. -/
theorem p34_84 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : Pr G Ax ((Hs R ⋏ DoD (mD (Ax := Ax)) R (inAt a y)) ⋏ eqL R x y ⊃ᶠ rat2 x y ∊R) := by
  have l1 := p34_82 (Ax := Ax) R hy -- (1) ∗34·82
  have l2 := l84 (Ax := Ax) R hx hy hy -- (2)
  exact lin1 E0.cc l1 fun _ => lin1 E0.cc l2 fun _ => lin0 (by sig) (by prop)
/-- **∗34·841**: R = R̆ . R² ⋐ R . x ∈ D‘R . R⃖‘x = R⃖‘y .⊃. xRy. Uncited: ∗20·57, ∗21·43, and R⃖‘x = R⃖‘y turned round (∗20·21). -/
theorem p34_841 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : Pr G Ax ((Hs R ⋏ DoD (mD (Ax := Ax)) R (inAt a x)) ⋏ eqL R x y ⊃ᶠ rat2 x y ∊R) := by
  have I := rIs (Ax := Ax) R.cnv hx; have J := rIs (Ax := Ax) R.cnv hy
  have l1 := p34_84 (Ax := Ax) R hy hx -- ∗34·84, with y, x for x, y
  have t : Pr G Ax (allN (A1 a) (inRef R.cnv x ≡ᶠ inRef R.cnv y) ≡ᶠ allN (A1 a) (inRef R.cnv y ≡ᶠ inRef R.cnv x)) := lnE f0 (tyI I.tyx J.tyx) (tyI J.tyx I.tyx) (by tauto5)
  have t1 := I.eq43 J; have t2 := J.eq43 I
  have m1 := atEq (Ax := Ax) R R.cnv hx hy; have m2 := p31_11 (Ax := Ax) R hx hy -- ∗31·11
  have l1 : Pr G Ax (((R ≐ R.cnv ⋏ R.sq ⋐ R) ⋏ DoD (mD (Ax := Ax)) R (inAt a x)) ⋏ eqL R y x ⊃ᶠ rat2 y x ∊R) := l1
  show Pr G Ax (((R ≐ R.cnv ⋏ R.sq ⋐ R) ⋏ _) ⋏ _ ⊃ᶠ _)
  exact lin1 E0.cc l1 fun _ => lin1 E0.cc t fun _ => lin1 E0.cc t1 fun _ => lin1 E0.cc t2 fun _ => lin1 E0.cc m1 fun _ => lin1 E0.cc m2 fun _ => lin0 (by sig) (by prop)
/-- **∗34·85** [∗34·83·841 . ∗33·14]: R = R̆ . R² ⋐ R .⊃: xRy .≡. x ∈ D‘R . R⃖‘x = R⃖‘y. -/
theorem p34_85 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : Pr G Ax (Hs R ⊃ᶠ (rat2 x y ∊R ≡ᶠ DoD (mD (Ax := Ax)) R (inAt a x) ⋏ eqL R x y)) := by
  exact lin1 E0.cc (p34_83 (Ax := Ax) R hx hy) fun _ => lin1 E0.cc (p34_841 (Ax := Ax) R hx hy) fun _ => lin1 E0.cc (p33_14 (Ax := Ax) R hx hy) fun _ => lin0 (by sig) (by prop)
end SymTr

/-! ## 5. Descriptive functions: ∗34·4 ·41 ·42 -/

/-! Steps of ∗1 to ∗5 for ∗34·4 to ·42. -/
section Prop4
variable (cc : Closed Predicative G Ax) {p q r t u v w p' q' r' : RF}
include cc in
theorem s4_1 (op : OK G p') (oq : OK G q') (i : Pr G Ax (p ⋏ q ⊃ᶠ t)) (m : Pr G Ax (r ≡ᶠ t)) : Pr G Ax ((p ⋏ p') ⋏ (q ⋏ q') ⊃ᶠ r) := lin1 cc i fun _ => lin1 cc m fun _ => lin0 (by sig) (by prop)
include cc in
theorem s4_2 (op : OK G p) (oq : OK G q) (n2 : Pr G Ax (q' ⊃ᶠ (t ⊃ᶠ u))) (n3 : Pr G Ax (p' ⊃ᶠ (r ⊃ᶠ v))) (n4 : Pr G Ax (u ⊃ᶠ (w ⊃ᶠ r))) : Pr G Ax (w ⋏ t ⊃ᶠ ((p ⋏ p') ⋏ (q ⋏ q') ⊃ᶠ v)) :=
  lin1 cc n2 fun _ => lin1 cc n3 fun _ => lin1 cc n4 fun _ => lin0 (by sig) (by prop)
include cc in
theorem s4_3 (l : Pr G Ax (t ⊃ᶠ (p ⊃ᶠ v))) (m : Pr G Ax (r ≡ᶠ t)) : Pr G Ax (p ⊃ᶠ (r ⊃ᶠ v)) := lin1 cc l fun _ => lin1 cc m fun _ => lin0 (by sig) (by prop)
include cc in
theorem s4_4 (k1 : Pr G Ax (p ≡ᶠ p')) (k2 : Pr G Ax (q ≡ᶠ q')) (k3 : Pr G Ax (r ≡ᶠ t ⋏ u)) (l1 : Pr G Ax (p' ⋏ q' ⊃ᶠ t)) (l2 : Pr G Ax (p' ⋏ q' ⊃ᶠ u)) : Pr G Ax (p ⋏ q ⊃ᶠ r) :=
  lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin1 cc k3 fun _ => lin1 cc l1 fun _ => lin1 cc l2 fun _ => lin0 (by sig) (by prop)
include cc in
theorem s4_5 (m1 : Pr G Ax (p ≡ᶠ q)) (m2 : Pr G Ax (q ⊃ᶠ r)) (m3 : Pr G Ax (p ⋏ r ⊃ᶠ t)) : Pr G Ax (q ⊃ᶠ t) := lin1 cc m1 fun _ => lin1 cc m2 fun _ => lin1 cc m3 fun _ => lin0 (by sig) (by prop)
include cc in
theorem s4_6 (k0 : Pr G Ax (p ⊃ᶠ q)) (k1 : Pr G Ax (q ≡ᶠ r)) (k2 : Pr G Ax (r ⊃ᶠ t)) (k3 : Pr G Ax (t ⊃ᶠ u)) (k4 : Pr G Ax (q ⋏ u ⊃ᶠ v)) : Pr G Ax (p ⊃ᶠ v) :=
  lin1 cc k0 fun _ => lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin1 cc k3 fun _ => lin1 cc k4 fun _ => lin0 (by sig) (by prop)
include cc in
theorem s4_7 (l1 : Pr G Ax (p ⊃ᶠ q)) (l2 : Pr G Ax (p ⊃ᶠ r)) (l3 : Pr G Ax (q ⊃ᶠ (r ≡ᶠ t))) : Pr G Ax (p ⊃ᶠ t) := lin1 cc l1 fun _ => lin1 cc l2 fun _ => lin1 cc l3 fun _ => lin0 (by sig) (by prop)
end Prop4

theorem ty_Ez (pa : Predicative a) {φ : RF} (h : TY G (rpush a rnil) φ) : TY G (rpush a rnil) (Ez a φ) := by have t := q_isThe pa h; typ2
section Descr
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [E2 : Cal G Ax (A2 a c)] [W : Prod11 G Ax a b c] (P : Rl G a b) (Q : Rl G b c) [r1 : RdC Ax P] [r2 : RdC Ax Q]
/-- ∗13·101 at x(P | Q)z for x, from ∗13·101 at xPy. -/
theorem prod_subs (sP : Subs2 Ax P) {z : Nat} (hz : G z = some c) : HSubs G Ax a ((P.prod Q).yat z) := fun {x x'} hx hx' => by
  refine qtrace_predicative.mp ?_
  have cc := E2.cc
  have o1 : OK G (ident' a x x') := q_ident P0.pa.1 (.var hx) (.var hx')
  have o2 := ok_Th hx' hz (tyM P) (tyM Q)
  have l : Pr G Ax (Th b ∊P ∊Q x z ⊃ᶠ (ident' a x x' ⊃ᶠ Th b ∊P ∊Q x' z)) := Th_E (Ax := Ax) hx hz (tyM P) (tyM Q) E2.rich ⟨o1, o2⟩ fun y hy => by
    have m : Pr G Ax (ident' a x x' ⊃ᶠ (rat x (P.yat y) ⊃ᶠ rat x' (P.yat y))) := qtrace_predicative.mpr (sP.1 y hy hx hx')
    rw [yat_xy, yat_xy] at m
    have i := Th_I (Ax := Ax) hx' hz (tyM P) (tyM Q) hy
    have o := ok2 (tyM Q) hy hz
    exact lin1 cc m fun _ => lin1 cc i fun _ => lin0 (by sig) (by prop)
  show Pr G Ax (ident' a x x' ⊃ᶠ (rat x ((P.prod Q).yat z) ⊃ᶠ rat x' ((P.prod Q).yat z)))
  rw [yat_xy, yat_xy]
  exact lin1 cc l fun _ => lin1 cc (p34_1 (Ax := Ax) P Q hx hz) fun _ => lin1 cc (p34_1 (Ax := Ax) P Q hx' hz) fun _ => lin0 (by sig) (by prop)
/-- **∗34·4**: b = P‘c . c = Q‘z .⊃. b = (P | Q)‘z, x and y standing for PM's b and c. -/
theorem p34_4 (sa : HSymm G Ax a) (sb : HSymm G Ax b) (sP : Subs2 Ax P) (sQ : ∀ z, G z = some c → HSubs G Ax b (Q.yat z)) {x y z : Nat} (hx : G x = some a) (hy : G y = some b) (hz : G z = some c) :
    Pr G Ax (elim (eqR x P y) ⋏ elim (eqR y Q z) ⊃ᶠ elim (eqR x (P.prod Q) z)) := by
  have cc := E2.cc; have rich := E2.rich; have pa : Predicative a := P0.pa.1; have pb : Predicative b := P1.pa.1
  have k1 : Pr G Ax (elim (eqR x P y) ≡ᶠ rat x (P.yat y) ⋏ onlyN a (P.yat y) x) := p30_31 rich cc P hy sa (sP.1 y hy) hx -- ∗30·31
  have k2 : Pr G Ax (elim (eqR y Q z) ≡ᶠ rat y (Q.yat z) ⋏ onlyN b (Q.yat z) y) := p30_31 rich cc Q hz sb (sQ z hz) hy
  have k3 : Pr G Ax (elim (eqR x (P.prod Q) z) ≡ᶠ rat x ((P.prod Q).yat z) ⋏ onlyN a ((P.prod Q).yat z) x) := p30_31 rich cc (P.prod Q) hz sa (prod_subs P Q sP hz) hx
  have hP := ty_yat P hy; have hQ := ty_yat Q hz; have hR := ty_yat (P.prod Q) hz
  have oO1 : OK G (onlyN a (P.yat y) x) := by typ2
  have oO2 : OK G (onlyN b (Q.yat z) y) := by typ2
  have o1 := qrat_ok hx hP; have o2 := qrat_ok hy hQ
  let H := (rat x (P.yat y) ⋏ onlyN a (P.yat y) x) ⋏ (rat y (Q.yat z) ⋏ onlyN b (Q.yat z) y)
  have oH : OK G H := ⟨⟨o1, oO1⟩, o2, oO2⟩
  have l1 : Pr G Ax (H ⊃ᶠ rat x ((P.prod Q).yat z)) := by -- (1) ∗34·1
    have i := Th_I (Ax := Ax) hx hz (tyM P) (tyM Q) hy
    have m := p34_1 (Ax := Ax) P Q hx hz
    rw [← yat_xy (R := P), ← yat_xy (R := Q)] at i
    rw [← yat_xy] at m
    exact s4_1 cc oO1 oO2 i m
  have l4 : Pr G Ax (H ⊃ᶠ onlyN a ((P.prod Q).yat z) x) := by
    have t : TY G (rpush a rnil) ((P.prod Q).yat z ⊃ᶠ identT a (bound 0) (free x)) := by typ2
    refine genC rich pa oH t fun u hu => ?_ -- (4)
    show Pr G Ax (H ⊃ᶠ (rat u ((P.prod Q).yat z) ⊃ᶠ ident' a u x))
    have oi : OK G (ident' a u x) := q_ident pa (.var hu) (.var hx)
    have l : Pr G Ax (Th b ∊P ∊Q u z ⊃ᶠ (H ⊃ᶠ ident' a u x)) := Th_E (Ax := Ax) hu hz (tyM P) (tyM Q) rich ⟨oH, oi⟩ fun v hv => by -- ∗10·23
      have n2 : Pr G Ax (onlyN b (Q.yat z) y ⊃ᶠ (rat v (Q.yat z) ⊃ᶠ ident' b v y)) := QTrace.inst (Ax := Ax) hv (u := (Q.yat z) ⊃ᶠ identT b (bound 0) (free y)) (by typ2) pb
      have n3 : Pr G Ax (onlyN a (P.yat y) x ⊃ᶠ (rat u (P.yat y) ⊃ᶠ ident' a u x)) := QTrace.inst (Ax := Ax) hu (u := (P.yat y) ⊃ᶠ identT a (bound 0) (free x)) (by typ2) pa -- (3)
      have n4 : Pr G Ax (ident' b v y ⊃ᶠ (rat v (P.xat u) ⊃ᶠ rat y (P.xat u))) := qtrace_predicative.mpr (sP.2 u hu hv hy) -- (2) ∗13·13
      have n4 : Pr G Ax (ident' b v y ⊃ᶠ (rat2 u v ∊P ⊃ᶠ rat2 u y ∊P)) := n4
      rw [yat_xy] at n2 n3
      exact s4_2 cc o1 o2 n2 n3 n4
    have m := p34_1 (Ax := Ax) P Q hu hz -- ∗34·1
    rw [← yat_xy] at m
    exact s4_3 cc l m
  exact s4_4 cc k1 k2 k3 l1 l4
/-- "P‘Q‘z = (P | Q)‘z". -/
abbrev dd41 (P : Rl G a b) (Q : Rl G b c) (z : Nat) : DF := dd a (xPQ P Q z) ((P.prod Q).yat z)
/-- **∗34·41**: E! P‘Q‘z .⊃. P‘Q‘z = (P | Q)‘z. -/
theorem p34_41 (sa : HSymm G Ax a) (sb : HSymm G Ax b) (sP : Subs2 Ax P) (sQ : ∀ z, G z = some c → HSubs G Ax b (Q.yat z)) {z : Nat} (hz : G z = some c) :
    Pr G Ax (elim (EDs2 P Q z) ⊃ᶠ elim (dd41 P Q z)) := by
  have cc := E2.cc; have rich := E2.rich; have pa : Predicative a := P0.pa.1; have pb : Predicative b := P1.pa.1
  have k1 : Pr G Ax (elim (EDs2 P Q z) ≡ᶠ .ex a (elim (fn51 P Q z))) := p30_52 rich cc P Q hz sa sb sP -- ∗30·52
  have hx1 := ty_xPQ P Q hz; have hR := ty_yat (P.prod Q) hz
  have t := q_isThe pa hx1; have t' := q_isThe pa hR
  have oD : OK G (elim (dd41 P Q z)) := ⟨pa, t, pa, q_isThe pa (B := rpush a rnil) (q_lift hR a), q_ident pa (.idx rfl) (.idx rfl)⟩
  have k2 : Pr G Ax (.ex a (elim (fn51 P Q z)) ⊃ᶠ elim (dd41 P Q z)) := by
    refine exE rich pa oD (ty_fn51 P Q hz) fun x hx => ?_
    have m1 : Pr G Ax (elim (Dsc2 P Q z (.base (identT a (free x) (bound 0)))) ≡ᶠ rat x (elim (fn51 P Q z))) := p30_51 rich cc P Q hz sa sb sP hx -- ∗30·51
    have oE : OK G (elim (eqR x (P.prod Q) z)) := ⟨pa, t', q_ident pa (.var hx) (.idx rfl)⟩
    have m2 : Pr G Ax (rat x (elim (fn51 P Q z)) ⊃ᶠ elim (eqR x (P.prod Q) z)) := by -- ∗34·4
      refine exE rich pb oE (u := rapply (under (openA (free x))) (.conj (elim (bEq P)) (elim (cEq Q z)))) (q_at (p := .conj (elim (bEq P)) (elim (cEq Q z))) ⟨ty_bEq P, ty_cEq Q hz⟩ hx) fun y hy => ?_
      rw [fn51_at]
      exact p34_4 (Ax := Ax) P Q sa sb sP sQ hx hy hz
    have m3 : Pr G Ax (elim (eqD a (xPQ P Q z) x) ⋏ elim (eqD a ((P.prod Q).yat z) x) ⊃ᶠ elim (dd41 P Q z)) := p14_145 rich cc pa hx1 sa hR hx -- ∗14·145
    have m1 : Pr G Ax (elim (eqD a (xPQ P Q z) x) ≡ᶠ rat x (elim (fn51 P Q z))) := m1
    have m2 : Pr G Ax (rat x (elim (fn51 P Q z)) ⊃ᶠ elim (eqD a ((P.prod Q).yat z) x)) := m2
    exact s4_5 cc m1 m2 m3
  exact s_impT cc (s_iff1 cc k1) k2
/-- "xP(Q‘z)" as a function of x and z. -/
def xPQ2 (P : Rl G a b) (Q : Rl G b c) : RF := .ex b (isThe b (lift1 Q.cv) ⋏ P.mem)
omit P2 E2 W r1 r2 in
omit P1 in
theorem open_xPQ2 (z : Nat) : atx z (xPQ2 P Q) = xPQ P Q z := by
  have e : rapply (under (under (openA (free z)))) P.mem = P.mem := fix2 (s := under (under (openA (free z)))) (tyM P) (fun _ => rfl) rfl rfl
  show RF.ex b (.conj (.all b (.iff (rapply _ (lift1 (lift1 Q.cv))) _)) (rapply _ P.mem)) = _
  rw [e, lift1_under, lift1_under, open_Rcv]
  rfl
omit P2 E2 W r1 r2 in
theorem ty_xPQ2 : TY G (rpush a (rpush c rnil)) (xPQ2 P Q) := by
  have pb : Predicative b := P1.pa.1
  exact ⟨pb, q_isTheB pb (q_lift (ty_cv Q) a), more2 (tyM P) _⟩
/-- "(z) . R‘z = P‘Q‘z". -/
def allDD2 (R : Rl G a c) (P : Rl G a b) (Q : Rl G b c) : DF := .all c (.scope a (.base R.cv) (.scope a (.base (lift1 (xPQ2 P Q))) (.base (identT a (bound 1) (bound 0)))))
omit P2 E2 W r1 r2 in
omit P1 in
theorem allDD2_at (R : Rl G a c) (z : Nat) : rat z (elim (.scope a (.base R.cv) (.scope a (.base (lift1 (xPQ2 P Q))) (.base (identT a (bound 1) (bound 0)))))) = elim (dd a (R.yat z) (xPQ P Q z)) := by
  rw [← open_xPQ2]; opx; rfl
omit E2 W r1 r2 in
theorem ty_allDD2 (R : Rl G a c) : TY G (rpush c rnil) (elim (.scope a (.base R.cv) (.scope a (.base (lift1 (xPQ2 P Q))) (.base (identT a (bound 1) (bound 0)))))) := by
  have pa : Predicative a := P0.pa.1
  exact ⟨pa, q_isTheB pa (ty_cv R), pa, q_isTheB pa (q_lift (ty_xPQ2 P Q) a), q_ident pa (.idx rfl) (.idx rfl)⟩
/-- **∗34·42**: (z) . R‘z = P‘Q‘z .⊃. R = P | Q. Uncited: ∗14·144, and ∗14·131 before the second use of ∗14·21. -/
theorem p34_42 (R : Rl G a c) [r3 : RdC Ax R] (sa : HSymm G Ax a) (sb : HSymm G Ax b) (sP : Subs2 Ax P) (sQ : ∀ z, G z = some c → HSubs G Ax b (Q.yat z)) (sR : ∀ z, G z = some c → HSubs G Ax a (R.yat z)) :
    Pr G Ax (elim (allDD2 R P Q) ⊃ᶠ R ≐ P.prod Q) := by
  have cc := E2.cc; have rich := E2.rich; have pa : Predicative a := P0.pa.1; have pc : Predicative c := P1.pa.2.1
  have tD := ty_allDD2 P Q R
  have oA : OK G (elim (allDD2 R P Q)) := ⟨pc, tD⟩
  have i : ∀ z, G z = some c → Pr G Ax (elim (allDD2 R P Q) ⊃ᶠ elim (dd a (R.yat z) (xPQ P Q z))) := fun z hz => by
    have i := QTrace.inst (Ax := Ax) hz tD pc; rwa [allDD2_at] at i
  have l1 : Pr G Ax (elim (allDD2 R P Q) ⊃ᶠ elim (allE R)) := genC rich pc oA (ty_allE R) fun z hz => by -- (1) ∗14·21
    have h := ty_yat R hz; have h' := ty_xPQ P Q hz
    have te : TY G (rpush a rnil) (Ez a (xPQ P Q z)) := ty_Ez pa h'
    have k : Pr G Ax (elim (dd a (R.yat z) (xPQ P Q z)) ⊃ᶠ elim (EDs R z)) := route_21 pa h te (rich a (predicative_wf _ pa))
    rw [allE_at]; exact s_impT cc (i z hz) k
  have l2 : Pr G Ax (elim (allDD2 R P Q) ⊃ᶠ elim (allDD R (P.prod Q))) := genC rich pc oA (ty_allDD R (P.prod Q)) fun z hz => by -- (1) . ∗34·41
    have h := ty_yat R hz; have h' := ty_xPQ P Q hz; have h'' := ty_yat (P.prod Q) hz
    have te : TY G (rpush a rnil) (Ez a (R.yat z)) := ty_Ez pa h
    have k1 : Pr G Ax (elim (dd a (R.yat z) (xPQ P Q z)) ≡ᶠ elim (dd a (xPQ P Q z) (R.yat z))) := p14_131 rich cc pa h h' sa -- uncited: ∗14·131
    have k2 : Pr G Ax (elim (dd a (xPQ P Q z) (R.yat z)) ⊃ᶠ elim (EDs2 P Q z)) := route_21 pa h' te (rich a (predicative_wf _ pa)) -- ∗14·21
    have k3 := p34_41 (Ax := Ax) P Q sa sb sP sQ hz -- ∗34·41
    have k4 : Pr G Ax (elim (dd a (R.yat z) (xPQ P Q z)) ⋏ elim (dd41 P Q z) ⊃ᶠ elim (dd a (R.yat z) ((P.prod Q).yat z))) := p14_144 rich cc pa h sa h' h'' -- uncited: ∗14·144
    have k0 := i z hz
    rw [allDD_at]
    show Pr G Ax (_ ⊃ᶠ elim (dd a (R.yat z) ((P.prod Q).yat z)))
    exact s4_6 cc k0 k1 k2 k3 k4
  have l3 : Pr G Ax (elim (allE R) ⊃ᶠ (elim (allDD R (P.prod Q)) ≡ᶠ R ≐ P.prod Q)) := p30_42 (Ax := Ax) R (P.prod Q) sa sR (fun z hz => prod_subs P Q sP hz) -- ∗30·42
  exact s4_7 cc l1 l2 l3
end Descr

end M3

#print axioms M3.star34_01
#print axioms M3.star34_02
#print axioms M3.star34_22
#print axioms M3.eqAt
#print axioms M3.eqAtC
#print axioms M3.leAt
#print axioms M3.leAtC
#print axioms M3.atEq
#print axioms M3.atLe
#print axioms M3.cap2
#print axioms M3.cup2
#print axioms M3.p34_1
#print axioms M3.l2
#print axioms M3.p34_2
#print axioms M3.cc_at
#print axioms M3.ccF
#print axioms M3.p34_202
#print axioms M3.p34_203
#print axioms M3.p34_21
#print axioms M3.p34_23
#print axioms M3.p34_24
#print axioms M3.p34_25
#print axioms M3.p34_26
#print axioms M3.p34_27
#print axioms M3.p34_28
#print axioms M3.p34_29
#print axioms M3.yat_exch
#print axioms M3.k20_33
#print axioms M3.nulLe
#print axioms M3.exEq
#print axioms M3.p34_11
#print axioms M3.ty_meet
#print axioms M3.open_meetR
#print axioms M3.p34_12
#print axioms M3.Is.ex561
#print axioms M3.Is.f51
#print axioms M3.Is.c621
#print axioms M3.h24_1
#print axioms M3.h24_2
#print axioms M3.p34_3
#print axioms M3.p34_301
#print axioms M3.p34_31
#print axioms M3.p34_32
#print axioms M3.p34_35
#print axioms M3.p34_351
#print axioms M3.p34_33
#print axioms M3.p34_34
#print axioms M3.lift_one
#print axioms M3.exch_sh
#print axioms M3.l36_1
#print axioms M3.l36_2
#print axioms M3.p34_36
#print axioms M3.p34_361
#print axioms M3.p34_37
#print axioms M3.p34_5
#print axioms M3.p34_51
#print axioms M3.p34_52
#print axioms M3.p34_54
#print axioms M3.open_three55
#print axioms M3.p34_55
#print axioms M3.l55
#print axioms M3.p34_6
#print axioms M3.p34_62
#print axioms M3.cnvF
#print axioms M3.p34_63
#print axioms M3.p34_302
#print axioms M3.p34_38
#print axioms M3.p34_53
#print axioms M3.p34_531
#print axioms M3.p34_56
#print axioms M3.p34_73
#print axioms M3.cnvG
#print axioms M3.p34_7
#print axioms M3.p34_701
#print axioms M3.p34_702
#print axioms M3.p34_703
#print axioms M3.okHs
#print axioms M3.p34_8
#print axioms M3.p34_81
#print axioms M3.p34_82
#print axioms M3.p34_83
#print axioms M3.l84
#print axioms M3.p34_84
#print axioms M3.p34_841
#print axioms M3.p34_85
#print axioms M3.s4_1
#print axioms M3.s4_2
#print axioms M3.s4_3
#print axioms M3.s4_4
#print axioms M3.s4_5
#print axioms M3.s4_6
#print axioms M3.s4_7
#print axioms M3.ty_Ez
#print axioms M3.prod_subs
#print axioms M3.p34_4
#print axioms M3.p34_41
#print axioms M3.open_xPQ2
#print axioms M3.ty_xPQ2
#print axioms M3.allDD2_at
#print axioms M3.ty_allDD2
#print axioms M3.p34_42
