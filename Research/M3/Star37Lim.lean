import Research.M3.Star37Prod
/-
∗37, plural descriptive functions (pp. 293–310): R‘‘β and limited domains, and when R‘‘β exists, ∗37·4 to ·462 and ·501 to ·52.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- **∗10·281** as an implication, over a class of terms. -/
theorem n10_281i {as : Args} [P : PrA as] [E : Cal G Ax as] {p q : RF} (hp : TY G (pushN as rnil) p) (hq : TY G (pushN as rnil) q) : Pr G Ax (allN as (p ≡ᶠ q) ⊃ᶠ (exN as p ≡ᶠ exN as q)) := by
  have o1 := exN_typed (G := G) P.pa hp; have o2 := exN_typed (G := G) P.pa hq
  have k1 := s_impT E.cc (lnI (Ax := Ax) f0 (tyI hp hq) (q := p ⊃ᶠ q) ⟨hp, hq⟩ (by tauto5)) (n10_28 (Ax := Ax) E.rich E.cc P.pa hp hq)
  have k2 := s_impT E.cc (lnI (Ax := Ax) f0 (tyI hp hq) (q := q ⊃ᶠ p) ⟨hq, hp⟩ (by tauto5)) (n10_28 (Ax := Ax) E.rich E.cc P.pa hq hp)
  exact by5 E.cc [k1, k2]
section Lm
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [M : Img11 G Ax a b] [M' : Img11 G Ax b a] [C : Conv11 G Ax a b] [N : Cyl11 G Ax a b] [Y0 : PrA (Zs a a b)] [Z0 : PrA (Zs b a b)] [F0 : Cal G Ax (Zs a a b)] [H0 : Cal G Ax (Zs b a b)]
  [w0 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k0 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w0' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k0' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))] (R : Rl G a b) (α γ : Kls G (A1 a)) (β δ : Kls G (A1 b)) [r : RdC Ax R]

/-! ### ∗37·4 to ·421 -/
omit M Y0 F0 w0 k0 r in
/-- **∗37·4**: ᗡ‘(α↿R) = R̆‘‘α. -/
theorem p37_4 : Pr G Ax (DoD (mI (Ax := Ax)) (α ↿ R) (isK (R.cnv “ α))) := (iI (Ax := Ax) (α ↿ R)).ofAt _ fun y hy => by -- ∗10·11 . ∗20·43, uncited
  have l2 : Pr G Ax (.ex a ((α ↿ R).yat y) ≡ᶠ Jm a ∊α ∊R y) := ex_iff Ea.rich Ea.cc P0.pa.1 (ty_yat (α ↿ R) hy) (ty_Jm hy (tyM α) (tyM R)) fun x hx => by -- ∗35·1, under (∃x)
    show Pr G Ax (rat x (rat y ∊(α ↿ R)) ≡ᶠ rat x ∊α ⋏ rat x (rat y ∊R))
    rw [open_swap, open_swap]; exact p35_1 (Ax := Ax) α R hx hy
  exact iff_syll Ea.cc (p33_131 (Ax := Ax) (α ↿ R) hy) (iff_syll Ea.cc l2 (iff_comm' Ea.cc (p37_105 (Ax := Ax) R α hy))) -- ∗33·131 . ∗37·105
omit P1 E1 M' C Z0 H0 w0' k0' in
/-- **∗37·401**: D‘(R↾β) = R‘‘β. "Similar proof." -/
theorem p37_401 : Pr G Ax (DoD (mD (Ax := Ax)) (R ↾ β) (isK (R “ β))) := (iD (Ax := Ax) (R ↾ β)).ofAt _ fun x hx => by
  have l2 : Pr G Ax (.ex b ((R ↾ β).xat x) ≡ᶠ Im b ∊β ∊R x) := ex_iff Ea.rich Ea.cc P0.pa.2.1 (ty_xat (R ↾ β) hx) (ty_Im hx (tyM β) (tyM R)) fun y hy => by
    have o := ok2 (tyM R) hx hy; have o1 := qrat_ok hy (tyM β)
    show Pr G Ax (rat2 x y ∊(R ↾ β) ≡ᶠ rat y ∊β ⋏ rat2 x y ∊R)
    exact by5 Ea.cc [p35_101 (Ax := Ax) R β hx hy]
  exact iff_syll Ea.cc (p33_13 (Ax := Ax) (R ↾ β) hx) (iff_syll Ea.cc l2 (iff_comm' Ea.cc (p37_1 (Ax := Ax) R β hx)))
omit P1 E1 M' C Z0 H0 w0' k0' in
/-- Line (1) of ∗37·402. -/
theorem l37_402 : Pr G Ax (DoD (mD (Ax := Ax)) (bim α R β) (isK (α ∩ᶜ R “ β))) := (iD (Ax := Ax) (bim α R β)).ofAt _ fun x hx => by
  have oα := qrat_ok hx (tyM α)
  have l2 : Pr G Ax (.ex b ((bim α R β).xat x) ≡ᶠ rat x ∊α ⋏ Im b ∊β ∊R x) := exPull Ea.rich Ea.cc P0.pa.2.1 oα (ty_xat (bim α R β) hx) (ty_Im hx (tyM β) (tyM R)) fun y hy => by -- ∗35·102, under (∃y); ∗10·35
    have o := ok2 (tyM R) hx hy; have o1 := qrat_ok hy (tyM β)
    show Pr G Ax (rat2 x y ∊(bim α R β) ≡ᶠ rat x ∊α ⋏ rat y ∊β ⋏ rat2 x y ∊R)
    exact by5 Ea.cc [p35_102 (Ax := Ax) α R β hx hy]
  have l3 : Pr G Ax (DoD (mD (Ax := Ax)) (bim α R β) (inAt a x) ≡ᶠ rat x ∊(α ∩ᶜ R “ β)) := by5 Ea.cc [p33_13 (Ax := Ax) (bim α R β) hx, l2, p37_1 (Ax := Ax) R β hx, cap1 (Ax := Ax) hx α (R “ β)] -- ∗33·13 . ∗37·1 . ∗22·33
  exact l3
omit M Y0 F0 w0 k0 r in
/-- Line (2) of ∗37·402. "Similarly." -/
theorem l37_402' : Pr G Ax (DoD (mI (Ax := Ax)) (bim α R β) (isK (β ∩ᶜ R.cnv “ α))) := (iI (Ax := Ax) (bim α R β)).ofAt _ fun y hy => by
  have oβ := qrat_ok hy (tyM β)
  have l2 : Pr G Ax (.ex a ((bim α R β).yat y) ≡ᶠ rat y ∊β ⋏ Jm a ∊α ∊R y) := exPull Ea.rich Ea.cc P0.pa.1 oβ (ty_yat (bim α R β) hy) (ty_Jm hy (tyM α) (tyM R)) fun x hx => by
    have o := ok2 (tyM R) hx hy; have o1 := qrat_ok hx (tyM α)
    show Pr G Ax (rat x (rat y ∊(bim α R β)) ≡ᶠ rat y ∊β ⋏ rat x ∊α ⋏ rat x (rat y ∊R))
    rw [open_swap, open_swap]
    exact by5 Ea.cc [p35_102 (Ax := Ax) α R β hx hy]
  have l3 : Pr G Ax (DoD (mI (Ax := Ax)) (bim α R β) (inAt b y) ≡ᶠ rat y ∊(β ∩ᶜ R.cnv “ α)) := by5 Ea.cc [p33_131 (Ax := Ax) (bim α R β) hy, l2, p37_105 (Ax := Ax) R α hy, cap1 (Ax := Ax) hy β (R.cnv “ α)]
  exact l3
/-- **∗37·402**: D‘(α↿R↾β) = α ∩ R‘‘β . ᗡ‘(α↿R↾β) = β ∩ R̆‘‘α. -/
theorem p37_402 : Pr G Ax (DoD (mD (Ax := Ax)) (bim α R β) (isK (α ∩ᶜ R “ β)) ⋏ DoD (mI (Ax := Ax)) (bim α R β) (isK (β ∩ᶜ R.cnv “ α))) := s_and Ea.cc (l37_402 R α β) (l37_402' R α β) -- (1) . (2)
/-- **∗37·411**: (α↿R)‘‘β = D‘(α↿R↾β) = α ∩ R‘‘β. -/
theorem p37_411 : Pr G Ax (DoD (mD (Ax := Ax)) (bim α R β) (kIs ((α ↿ R) “ β)) ⋏ DoD (mD (Ax := Ax)) (bim α R β) (isK (α ∩ᶜ R “ β))) := by
  have I := iD (Ax := Ax) (bim α R β); have J := iD (Ax := Ax) ((α ↿ R) ↾ β)
  have l1 : Fa G Ax (A1 a) (xIn a (uD Ax ((α ↿ R) ↾ β)) ≡ᶠ ∊((α ↿ R) “ β)) := J.toF (p37_401 (Ax := Ax) (α ↿ R) β) -- ∗37·401
  have l2 : Fa G Ax (A1 a) (xIn a (uD Ax (bim α R β)) ≡ᶠ xIn a (uD Ax ((α ↿ R) ↾ β))) := I.toF2 J (.mp (by_and1 Ea.cc (p35_21 (Ax := Ax) α R β)) (domEq (mD (Ax := Ax)) (bim α R β) ((α ↿ R) ↾ β))) -- ∗35·21; uncited: the putting of equals
  have l3 : Pr G Ax (DoD (mD (Ax := Ax)) (bim α R β) (isK ((α ↿ R) “ β))) := I.ofF (mkF (fc l1 (fc l2 f0)) (tyI I.tyx (tyM _)) (by tauto5)) -- (1); uncited: ∗20·21·22
  exact s_and Ea.cc (iff_mp' Ea.cc l3 (I.turn _)) (by_and1 Ea.cc (p37_402 (Ax := Ax) R α β)) -- ∗37·402
/-- (α↿R)‘‘β = α ∩ R‘‘β, from the two equations of ∗37·411 by ∗20·21·22. -/
theorem l37_411 : Pr G Ax ((α ↿ R) “ β ≐ α ∩ᶜ R “ β) := by
  have I := iD (Ax := Ax) (bim α R β); have h := p37_411 (Ax := Ax) R α β
  have l1 := I.toF (by_iff Ea.cc (by_and1 Ea.cc h) (I.turn _)); have l2 := I.toF (by_and2 Ea.cc h)
  exact ofEqF1 _ _ (mkF (fc l1 (fc l2 f0)) (tyI (tyM _) (tyM _)) (by tauto5))
omit P1 E1 M' C Z0 H0 w0' k0' in
/-- **∗37·412**: (R↾α)‘‘β = R‘‘(α ∩ β). -/
theorem p37_412 : Pr G Ax ((R ↾ δ) “ β ≐ R “ (δ ∩ᶜ β)) := by
  have I := iD (Ax := Ax) ((R ↾ δ) ↾ β); have J := iD (Ax := Ax) (R ↾ (δ ∩ᶜ β))
  have l1 : Fa G Ax (A1 a) (xIn a (uD Ax ((R ↾ δ) ↾ β)) ≡ᶠ ∊((R ↾ δ) “ β)) := I.toF (p37_401 (Ax := Ax) (R ↾ δ) β) -- ∗37·401
  have l2 : Fa G Ax (A1 a) (xIn a (uD Ax ((R ↾ δ) ↾ β)) ≡ᶠ xIn a (uD Ax (R ↾ (δ ∩ᶜ β)))) := I.toF2 J (.mp (p35_31 (Ax := Ax) R δ β) (domEq (mD (Ax := Ax)) ((R ↾ δ) ↾ β) (R ↾ (δ ∩ᶜ β)))) -- ∗35·31; uncited: the putting of equals
  have l3 : Fa G Ax (A1 a) (xIn a (uD Ax (R ↾ (δ ∩ᶜ β))) ≡ᶠ ∊(R “ (δ ∩ᶜ β))) := J.toF (p37_401 (Ax := Ax) R (δ ∩ᶜ β)) -- ∗37·401
  exact ofEqF1 _ _ (mkF (fc l1 (fc l2 (fc l3 f0))) (tyI (tyM _) (tyM _)) (by tauto5)) -- uncited: ∗20·21·22
/-- **∗37·42** [∗37·411 . ∗22·621]: R‘‘β ⊂ α .⊃. (α↿R)‘‘β = R‘‘β. -/
theorem p37_42 : Pr G Ax (R “ β ⋐ α ⊃ᶠ (α ↿ R) “ β ≐ R “ β) := by
  have l1 := l37_411 (Ax := Ax) R α β
  have l2 : Pr G Ax (α ∩ᶜ R “ β ≐ R “ β ∩ᶜ α) := k22_51 (Ax := Ax) α (R “ β) -- uncited: ∗22·51
  exact by5 Ea.cc [l1, l2, k22_621 (Ax := Ax) (R “ β) α, eqTurn (Ax := Ax) (R “ β ∩ᶜ α) (R “ β), eqJoin (Ax := Ax) ((α ↿ R) “ β) (α ∩ᶜ R “ β) (R “ β ∩ᶜ α), eqJoin (Ax := Ax) ((α ↿ R) “ β) (R “ β ∩ᶜ α) (R “ β)]
omit P1 E1 M' C Z0 H0 w0' k0' in
/-- **∗37·421** [∗37·412 . ∗22·621]: β ⊂ α .⊃. (R↾α)‘‘β = R‘‘β. -/
theorem p37_421 [RdC Ax β] : Pr G Ax (β ⋐ δ ⊃ᶠ (R ↾ δ) “ β ≐ R “ β) := by
  have l1 := p37_412 (Ax := Ax) R β δ
  have l2 : Pr G Ax (δ ∩ᶜ β ≐ β ∩ᶜ δ) := k22_51 (Ax := Ax) δ β -- uncited: ∗22·51
  have l3 := imgKls (Ax := Ax) R (δ ∩ᶜ β) β -- uncited
  exact by5 Ea.cc [l1, l2, l3, k22_621 (Ax := Ax) β δ, eqTurn (Ax := Ax) (β ∩ᶜ δ) β, eqJoin (Ax := Ax) (δ ∩ᶜ β) (β ∩ᶜ δ) β, eqJoin (Ax := Ax) ((R ↾ δ) “ β) (R “ (δ ∩ᶜ β)) (R “ β)]
/-! ### ∃!R‘‘β: ∗37·43 to ·451 -/
omit E1 M' C in
/-- **∗37·43**: β ⊂ ᗡ‘R .⊃: ∃!R‘‘β .≡. ∃!β. -/
theorem p37_43 [RdC Ax β] : Pr G Ax (allN (A1 b) (∊β ⊃ᶠ xIn b (uI Ax R)) ⊃ᶠ (∃!ᶜ (R “ β) ≡ᶠ ∃!ᶜ β)) := by
  have rich := Ea.rich; have cc := Ea.cc
  have I := iD (Ax := Ax) (R ↾ β); have J := iI (Ax := Ax) (R ↾ β)
  have l1 : Pr G Ax (.ex a (xIn a (uD Ax (R ↾ β))) ≡ᶠ ∃!ᶜ (R “ β)) := n10_281 (as := A1 a) rich cc Pa.pa I.tyx (tyM _) (I.toF (p37_401 (Ax := Ax) R β)).2 -- ∗37·401; uncited: ∗10·281
  have l2 := p35_65 (Ax := Ax) R β -- ∗35·65
  have l3 : Pr G Ax (DoD (mI (Ax := Ax)) (R ↾ β) (isK β) ⊃ᶠ (.ex b (xIn b (uI Ax (R ↾ β))) ≡ᶠ ∃!ᶜ β)) := s_impT cc (s_iff1 cc (J.eqK β)) (n10_281i (as := A1 b) J.tyx (tyM β))
  exact by5 cc [l1, l2, l3, h24_1 (Ax := Ax) (R ↾ β), h24_2 (Ax := Ax) (R ↾ β)] -- (1) . ∗33·24
omit M in
/-- **∗37·431**: α ⊂ D‘R .⊃: ∃!R̆‘‘α .≡. ∃!α. "Proof as in ∗37·43." -/
theorem p37_431 [RdC Ax α] : Pr G Ax (allN (A1 a) (∊α ⊃ᶠ xIn a (uD Ax R)) ⊃ᶠ (∃!ᶜ (R.cnv “ α) ≡ᶠ ∃!ᶜ α)) := by
  have rich := Ea.rich; have cc := Ea.cc
  have I := iD (Ax := Ax) (α ↿ R); have J := iI (Ax := Ax) (α ↿ R)
  have l1 : Pr G Ax (.ex b (xIn b (uI Ax (α ↿ R))) ≡ᶠ ∃!ᶜ (R.cnv “ α)) := n10_281 (as := A1 b) rich cc Pb.pa J.tyx (tyM _) (J.toF (p37_4 (Ax := Ax) R α)).2
  have l2 := p35_62 (Ax := Ax) α R
  have l3 : Pr G Ax (DoD (mD (Ax := Ax)) (α ↿ R) (isK α) ⊃ᶠ (.ex a (xIn a (uD Ax (α ↿ R))) ≡ᶠ ∃!ᶜ α)) := s_impT cc (s_iff1 cc (I.eqK α)) (n10_281i (as := A1 a) I.tyx (tyM α))
  exact by5 cc [l1, l2, l3, h24_1 (Ax := Ax) (α ↿ R), h24_2 (Ax := Ax) (α ↿ R)]
omit E1 M' C in
/-- **∗37·44** [∗37·43 . ∗24·11]: ᗡ‘R = V .⊃: ∃!R‘‘β .≡. ∃!β. -/
theorem p37_44 [RdC Ax β] : Pr G Ax (DoD (mI (Ax := Ax)) R (isK (𝐕 : Kls G (A1 b))) ⊃ᶠ (∃!ᶜ (R “ β) ≡ᶠ ∃!ᶜ β)) := by
  have J := iI (Ax := Ax) R
  have h : Fa G Ax (A1 b) (∊β ⊃ᶠ ∊(𝐕 : Kls G (A1 b))) := ⟨⟨tyM β, tyM _⟩, p24_11_3 β⟩ -- ∗24·11
  have l1 := s_impT Ea.cc (s_iff1 Ea.cc (J.eqK 𝐕)) (lnI (fc h f0) (tyI J.tyx (tyM (𝐕 : Kls G (A1 b)))) (q := ∊β ⊃ᶠ xIn b (uI Ax R)) ⟨tyM β, J.tyx⟩ (by tauto5)) -- uncited: ∗20·43 at a description, or ∗13·12
  exact s_impT Ea.cc l1 (p37_43 (Ax := Ax) R β)
omit M in
/-- **∗37·441**: D‘R = V .⊃: ∃!R̆‘‘α .≡. ∃!α. "Proof as in ∗37·44." -/
theorem p37_441 [RdC Ax α] : Pr G Ax (DoD (mD (Ax := Ax)) R (isK (𝐕 : Kls G (A1 a))) ⊃ᶠ (∃!ᶜ (R.cnv “ α) ≡ᶠ ∃!ᶜ α)) := by
  have J := iD (Ax := Ax) R
  have h : Fa G Ax (A1 a) (∊α ⊃ᶠ ∊(𝐕 : Kls G (A1 a))) := ⟨⟨tyM α, tyM _⟩, p24_11_3 α⟩
  have l1 := s_impT Ea.cc (s_iff1 Ea.cc (J.eqK 𝐕)) (lnI (fc h f0) (tyI J.tyx (tyM (𝐕 : Kls G (A1 a)))) (q := ∊α ⊃ᶠ xIn a (uD Ax R)) ⟨tyM α, J.tyx⟩ (by tauto5))
  exact s_impT Ea.cc l1 (p37_431 (Ax := Ax) R α)
omit E1 M' C in
/-- **∗37·45** [∗33·431 . ∗37·43]: (y) . E!R‘y .⊃: ∃!R‘‘β .≡. ∃!β. -/
theorem p37_45 [RdC Ax β] : Pr G Ax (elim (allE R) ⊃ᶠ (∃!ᶜ (R “ β) ≡ᶠ ∃!ᶜ β)) := s_impT Ea.cc (l431 (Ax := Ax) R β) (p37_43 (Ax := Ax) R β)
end Lm
section Lm1
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [M : Img11 G Ax a b] [M' : Img11 G Ax b a] [C : Conv11 G Ax a b] [C' : Conv11 G Ax b a] [N : Cyl11 G Ax b a]
  [Y1 : PrA (Zs b b a)] [F1 : Cal G Ax (Zs b b a)] [Y2 : PrA (Zs a b a)] [F2 : Cal G Ax (Zs a b a)] [w1 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [w2 : D11 (mI (G := G) (Ax := Ax) (a := b) (b := a))] [k2 : D1 (mI (G := G) (Ax := Ax) (a := b) (b := a))]
  (R : Rl G a b) (α : Kls G (A1 a)) (β : Kls G (A1 b)) [r : RdC Ax R]
omit E0 M C' r in
/-- **∗37·451**: (x) . E!R̆‘x .⊃: ∃!R̆‘‘α .≡. ∃!α. "Proof as in ∗37·45", with R̆ for R. -/
theorem p37_451 [RdC Ax α] : Pr G Ax (elim (allE R.cnv) ⊃ᶠ (∃!ᶜ (R.cnv “ α) ≡ᶠ ∃!ᶜ α)) := p37_45 (Ax := Ax) R.cnv α
section
variable [X : PrA (Xs b a)] [Fx : Cal G Ax (Xs b a)] [K : Arr11 G Ax b a] {x : Nat} (hx : G x = some a)
omit E0 E1 M' C' N Y1 F1 Y2 F2 w1 k1 w2 k2 in
/-- **∗37·46** [∗37·1 . ∗32·181]: x ∈ R‘‘α .≡. ∃!α ∩ R⃖‘x. -/
theorem p37_46 : Pr G Ax (rat x ∊(R “ β) ≡ᶠ ∃!ᶜ (capDs β (ty_refV R.cnv hx))) := by
  have I := rIs (Ax := Ax) R.cnv hx
  have l2 : Pr G Ax (Im b ∊β ∊R x ≡ᶠ .ex b ∊(capDs β (ty_refV R.cnv hx))) := ex_iff Ea.rich Ea.cc P0.pa.2.1 (ty_Im hx (tyM β) (tyM R)) (tyM _) fun y hy => by -- ∗32·181 . ∗22·33, under (∃y)
    have o := ok2 (tyM R) hx hy; have o1 := qrat_ok hy (tyM β)
    have m : Pr G Ax (RlD R x (inAt b y) ≡ᶠ rat2 x y ∊R) := p32_181 (Ax := Ax) R hx hy
    have n : Pr G Ax (rat y ∊(capDs β (ty_refV R.cnv hx)) ≡ᶠ rat y ∊β ⋏ RlD R x (inAt b y)) := I.capDs_at β hy
    show Pr G Ax (rat y ∊β ⋏ rat2 x y ∊R ≡ᶠ rat y ∊(capDs β (ty_refV R.cnv hx)))
    exact by5 Ea.cc [m, n]
  exact iff_syll Ea.cc (p37_1 (Ax := Ax) R β hx) l2
omit E0 E1 M' C' N Y1 F1 Y2 F2 w1 k1 w2 k2 in
/-- **∗37·461** [∗37·46 . ∗24·311]: x ∼∈ R‘‘α .≡. α ∩ R⃖‘x = Λ .≡. R⃖‘x ⊂ −α. -/
theorem p37_461 : Pr G Ax ((∼ᶠ(rat x ∊(R “ β)) ≡ᶠ capDs β (ty_refV R.cnv hx) ≐ 𝚲) ⋏ (capDs β (ty_refV R.cnv hx) ≐ 𝚲 ≡ᶠ allN (A1 b) (inRef R.cnv x ⊃ᶠ ∊(−ᶜβ)))) := by
  have I := rIs (Ax := Ax) R.cnv hx
  haveI := I.redR β; haveI := I.red
  let q := R.cnv.sec x hx
  have l1 := p24_51 (Ax := Ax) (capDs β (ty_refV R.cnv hx)) -- uncited: ∗24·51
  have l2 := p24_311 (Ax := Ax) q β -- ∗24·311
  have l3 : Pr G Ax (allN (A1 b) (inRef R.cnv x ⊃ᶠ ∊(−ᶜβ)) ≡ᶠ q ⋐ −ᶜβ) := lnE (fc I.mem f0) (p := inRef R.cnv x ⊃ᶠ ∊(−ᶜβ)) ⟨I.tyx, tyM _⟩ (q := ∊q ⊃ᶠ ∊(−ᶜβ)) ⟨tyM q, tyM _⟩ (by tauto5)
  have l4 : Pr G Ax (q ∩ᶜ β ≐ capDs β (ty_refV R.cnv hx)) := ofEqF1 _ _ (mkF (fc I.mem (fc (fcap q β) (fc (I.capDs33 β) f0))) (tyI (tyM _) (tyM _)) (by tauto5)) -- uncited: ∗22·51
  have l5 := cEq1 (Ax := Ax) (q ∩ᶜ β) (capDs β (ty_refV R.cnv hx)) 𝚲
  exact by5 Ea.cc [p37_46 (Ax := Ax) R β hx, l1, l2, l3, l4, l5]
end
end Lm1

section Lm2
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [M' : Img11 G Ax b a] [C : Conv11 G Ax a b] [C' : Conv11 G Ax b a]
  [X : PrA (Xs a b)] [Fx : Cal G Ax (Xs a b)] [Py : PrA (Ys a b a b)] [Pw : PrA (Ys a b b a)] [Ey : Cal G Ax (Ys a b a b)] [Ew : Cal G Ax (Ys a b b a)] [K : Arr11 G Ax a b] [S1 : Sg11 (sgW G Ax a b)] [S2 : Sg11 (gsW G Ax b a)] (R : Rl G a b) (α : Kls G (A1 a)) [r : RdC Ax R] {y : Nat} (hy : G y = some b)
/-- **∗37·462** [∗37·461 . ∗32·241]: x ∼∈ R̆‘‘α .≡. α ∩ R⃗‘x = Λ .≡. R⃗‘x ⊂ −α. -/
theorem p37_462 : Pr G Ax ((∼ᶠ(rat y ∊(R.cnv “ α)) ≡ᶠ capDs α (ty_refV R.hat hy) ≐ 𝚲) ⋏ (capDs α (ty_refV R.hat hy) ≐ 𝚲 ≡ᶠ allN (A1 a) (inRef R.hat y ⊃ᶠ ∊(−ᶜα)))) := by
  have I := rIs (Ax := Ax) R.cnv.cnv hy; have J := rIs (Ax := Ax) R.hat hy
  haveI := I.redR α; haveI := J.redR α; haveI := I.red; haveI := J.red
  have l1 := p37_461 (Ax := Ax) R.cnv α hy -- ∗37·461, R̆/R
  have l2 : Pr G Ax (eqRef (sect R.cnv.cnv) (sect R.hat)) := by_iff Ea.cc (p32_241 (Ax := Ax) R) -- ∗32·241
    (putS_two Lso (ty_sgV (gsW G Ax b a) R.cnv) (ty_sgV (sgW G Ax a b) R) (sect R.cnv.cnv).ty (sect R.hat).ty (RdC.red (Ax := Ax) (α := sect R.cnv.cnv)) (RdC.red (Ax := Ax) (α := sect R.hat)) (g23_all (gsW G Ax b a) R.cnv) (g23_all (sgW G Ax a b) R)) -- uncited: ∗32·23·231
  have l3 : Pr G Ax (R.cnv.cnv.sec y hy ≐ R.hat.sec y hy) := .mp l2 (arr_at R.cnv.cnv R.hat hy) -- uncited: the putting of equals
  have f : Fa G Ax (A1 a) (∊(R.cnv.cnv.sec y hy) ≡ᶠ ∊(R.hat.sec y hy)) := ⟨tyI (tyM _) (tyM _), by_iff Ea.cc l3 (k20_43 _ _)⟩
  have f1 : Fa G Ax (A1 a) (inRef R.cnv.cnv y ≡ᶠ inRef R.hat y) := mkF (fc I.mem (fc J.mem (fc f f0))) (tyI I.tyx J.tyx) (by tauto5)
  have l4 : Pr G Ax (capDs α (ty_refV R.cnv.cnv hy) ≐ capDs α (ty_refV R.hat hy)) := ofEqF1 _ _ (mkF (fc f1 (fc (I.capDs33 α) (fc (J.capDs33 α) f0))) (tyI (tyM _) (tyM _)) (by tauto5))
  have l5 := cEq1 (Ax := Ax) (capDs α (ty_refV R.cnv.cnv hy)) (capDs α (ty_refV R.hat hy)) 𝚲
  have l6 : Pr G Ax (allN (A1 a) (inRef R.cnv.cnv y ⊃ᶠ ∊(−ᶜα)) ≡ᶠ allN (A1 a) (inRef R.hat y ⊃ᶠ ∊(−ᶜα))) := lnE (fc f1 f0) (p := inRef R.cnv.cnv y ⊃ᶠ ∊(−ᶜα)) ⟨I.tyx, tyM _⟩ (q := inRef R.hat y ⊃ᶠ ∊(−ᶜα)) ⟨J.tyx, tyM _⟩ (by tauto5)
  exact by5 Ea.cc [l1, l4, l5, l6]
end Lm2
/-! ### With a limited field: ∗37·41, ·413 -/
section Lf
variable [P0 : PrA (A2 a a)] [Pa : PrA (A1 a)] [E0 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [M : Img11 G Ax a a] [C : Conv11 G Ax a a] [N : Cyl11 G Ax a a] [Y : PrA (Zs a a a)] [F : Cal G Ax (Zs a a a)] [w : D11 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [k : D1 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [w' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := a))] [k' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := a))] (R : Rl G a a) (α β : Kls G (A1 a)) [r : RdC Ax R]
/-- **∗37·41** [∗37·402 . ∗36·11]: D‘(R⥏α) = α ∩ R‘‘α . ᗡ‘(R⥏α) = α ∩ R̆‘‘α. -/
theorem p37_41 : Pr G Ax (DoD (mD (Ax := Ax)) (R ⪽ α) (isK (α ∩ᶜ R “ α)) ⋏ DoD (mI (Ax := Ax)) (R ⪽ α) (isK (α ∩ᶜ R.cnv “ α))) := p37_402 (Ax := Ax) R α α
/-- **∗37·413**: (R⥏α)‘‘β = α ∩ R‘‘(α ∩ β). -/
theorem p37_413 : Pr G Ax ((R ⪽ α) “ β ≐ α ∩ᶜ R “ (α ∩ᶜ β)) := by
  have l0 := p35_21 (Ax := Ax) α R α -- ∗35·21
  have l0' : Pr G Ax (R ⪽ α ≐ α ↿ (R ↾ α)) := tr (by_and1 Ea.cc l0) (by_and2 Ea.cc l0) -- by (∗36·01)
  have l1 := QTrace.mp l0' (p37_13 (Ax := Ax) (R ⪽ α) (α ↿ (R ↾ α)) β) -- uncited: ∗37·13
  have l2 := l37_411 (Ax := Ax) (R ↾ α) α β -- ∗37·411
  have l3 := p37_412 (Ax := Ax) R β α -- ∗37·412
  have l4 : Pr G Ax (α ∩ᶜ (R ↾ α) “ β ≐ α ∩ᶜ R “ (α ∩ᶜ β)) := klAt _ _ fun x hx => by -- uncited: ∗22·481
    exact by5 Ea.cc [l3, atEq1 (Ax := Ax) ((R ↾ α) “ β) (R “ (α ∩ᶜ β)) hx, cap1 (Ax := Ax) hx α ((R ↾ α) “ β), cap1 (Ax := Ax) hx α (R “ (α ∩ᶜ β))]
  exact tr l1 (tr l2 l4)
end Lf

/-! ### R̆‘‘R‘‘β and E!R‘x: ∗37·501 to ·52, ·106 -/
section Bk
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [M : Img11 G Ax a b] [M' : Img11 G Ax b a] [C : Conv11 G Ax a b] [Y0 : PrA (Zs a a b)] [Z0 : PrA (Zs b a b)] [F0 : Cal G Ax (Zs a a b)] [H0 : Cal G Ax (Zs b a b)]
  [w0 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k0 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w0' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k0' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))] (R : Rl G a b) (α : Kls G (A1 a)) (β : Kls G (A1 b)) [r : RdC Ax R]
omit Y0 F0 w0 k0 in
/-- **∗37·501**: β ∩ ᗡ‘R ⊂ R̆‘‘R‘‘β. -/
theorem p37_501 : Pr G Ax (aI Ax β R ⋐ R.cnv “ R “ β) := subAt _ _ fun y hy => by -- ∗10·11, uncited
  have oβ := qrat_ok hy (tyM β)
  have oJ : OK G (Jm a ∊(R “ β) ∊R y) := ⟨P0.pa.1, ty_Jm hy (tyM (R “ β)) (tyM R)⟩
  have l1 : Pr G Ax (.ex a (R.yat y) ⊃ᶠ (rat y ∊β ⊃ᶠ Jm a ∊(R “ β) ∊R y)) := exE Ea.rich P0.pa.1 ⟨oβ, oJ⟩ (ty_yat R hy) fun x hx => by -- ∗10·28
    have e := Im_I (Ax := Ax) hx (tyM β) (tyM R) hy -- ∗10·24
    have i := QTrace.exI (Ax := Ax) hx (ty_Jm hy (tyM (R “ β)) (tyM R)) P0.pa.1
    have i : Pr G Ax (rat x ∊(R “ β) ⋏ rat x (rat y ∊R) ⊃ᶠ Jm a ∊(R “ β) ∊R y) := i
    show Pr G Ax (rat x (rat y ∊R) ⊃ᶠ _)
    rw [open_swap] at i ⊢
    exact by5 Ea.cc [e, i, p37_1 (Ax := Ax) R β hx] -- ∗37·1 . Exp . ∗4·7
  exact by5 Ea.cc [l1, p33_131 (Ax := Ax) R hy, p37_105 (Ax := Ax) R (R “ β) hy, aAt (iI (Ax := Ax) R) β hy] -- ∗33·131 . ∗37·105 . Imp . ∗22·33
omit Z0 H0 w0' k0' in
/-- **∗37·502**: α ∩ D‘R ⊂ R‘‘R̆‘‘α. "Similar proof." -/
theorem p37_502 : Pr G Ax (aD Ax α R ⋐ R “ R.cnv “ α) := subAt _ _ fun x hx => by
  have oα := qrat_ok hx (tyM α)
  have oJ : OK G (Im b ∊(R.cnv “ α) ∊R x) := ok_Im hx (tyM (R.cnv “ α)) (tyM R)
  have l1 : Pr G Ax (.ex b (R.xat x) ⊃ᶠ (rat x ∊α ⊃ᶠ Im b ∊(R.cnv “ α) ∊R x)) := exE Ea.rich P0.pa.2.1 ⟨oα, oJ⟩ (ty_xat R hx) fun y hy => by
    have i := QTrace.exI (Ax := Ax) hx (ty_Jm hy (tyM α) (tyM R)) P0.pa.1
    have i : Pr G Ax (rat x ∊α ⋏ rat x (rat y ∊R) ⊃ᶠ Jm a ∊α ∊R y) := i
    rw [open_swap] at i
    have e := Im_I (Ax := Ax) hx (tyM (R.cnv “ α)) (tyM R) hy
    show Pr G Ax (rat2 x y ∊R ⊃ᶠ _)
    exact by5 Ea.cc [e, i, p37_105 (Ax := Ax) R α hy]
  exact by5 Ea.cc [l1, p33_13 (Ax := Ax) R hx, p37_1 (Ax := Ax) R (R.cnv “ α) hx, aAt (iD (Ax := Ax) R) α hx]
omit Y0 F0 w0 k0 in
/-- **∗37·51**: β ⊂ ᗡ‘R .≡. β ⊂ R̆‘‘R‘‘β. -/
theorem p37_51 [RdC Ax β] [Y1 : PrA (Zs b b a)] [F1 : Cal G Ax (Zs b b a)] [w1 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := a))] :
    Pr G Ax (allN (A1 b) (∊β ⊃ᶠ xIn b (uI Ax R)) ≡ᶠ β ⋐ R.cnv “ R “ β) := by
  have J := iI (Ax := Ax) R; have cc := Ea.cc
  have oC : OK G (allN (A1 b) (∊β ⊃ᶠ xIn b (uI Ax R))) := allN_q Pb.pa (p := .imp _ _) ⟨tyM β, J.tyx⟩
  have l1 : Pr G Ax (allN (A1 b) (∊β ⊃ᶠ xIn b (uI Ax R)) ⊃ᶠ β ⋐ R.cnv “ R “ β) := subAtC _ _ oC fun y hy => -- (1): ∗37·501 . ∗22·621
    by5 cc [J.at621' β hy, p37_501 (Ax := Ax) R β, le1 (Ax := Ax) hy (aI Ax β R) (R.cnv “ R “ β)]
  have h : Fa G Ax (A1 b) (∊(R.cnv “ R “ β) ⊃ᶠ xIn b (uI Ax R)) := ⟨⟨tyM _, J.tyx⟩, p37_16 (Ax := Ax) R (R “ β)⟩ -- ∗37·16
  have l2 : Pr G Ax (β ⋐ R.cnv “ R “ β ⊃ᶠ allN (A1 b) (∊β ⊃ᶠ xIn b (uI Ax R))) := lnI (fc h f0) (p := ∊β ⊃ᶠ ∊(R.cnv “ R “ β)) ⟨tyM β, tyM _⟩ (q := ∊β ⊃ᶠ xIn b (uI Ax R)) ⟨tyM β, J.tyx⟩ (by tauto5) -- (2); uncited: ∗22·44
  exact iff_intro cc l1 l2 -- (1) . (2)
omit Z0 H0 w0' k0' in
/-- **∗37·52**: α ⊂ D‘R .≡. α ⊂ R‘‘R̆‘‘α. "Similar proof." -/
theorem p37_52 [RdC Ax α] : Pr G Ax (allN (A1 a) (∊α ⊃ᶠ xIn a (uD Ax R)) ≡ᶠ α ⋐ R “ R.cnv “ α) := by
  have J := iD (Ax := Ax) R; have cc := Ea.cc
  have oC : OK G (allN (A1 a) (∊α ⊃ᶠ xIn a (uD Ax R))) := allN_q Pa.pa (p := .imp _ _) ⟨tyM α, J.tyx⟩
  have l1 : Pr G Ax (allN (A1 a) (∊α ⊃ᶠ xIn a (uD Ax R)) ⊃ᶠ α ⋐ R “ R.cnv “ α) := subAtC _ _ oC fun x hx =>
    by5 cc [J.at621' α hx, p37_502 (Ax := Ax) R α, le1 (Ax := Ax) hx (aD Ax α R) (R “ R.cnv “ α)]
  have h : Fa G Ax (A1 a) (∊(R “ R.cnv “ α) ⊃ᶠ xIn a (uD Ax R)) := ⟨⟨tyM _, J.tyx⟩, p37_15 (Ax := Ax) R (R.cnv “ α)⟩
  have l2 : Pr G Ax (α ⋐ R “ R.cnv “ α ⊃ᶠ allN (A1 a) (∊α ⊃ᶠ xIn a (uD Ax R))) := lnI (fc h f0) (p := ∊α ⊃ᶠ ∊(R “ R.cnv “ α)) ⟨tyM α, tyM _⟩ (q := ∊α ⊃ᶠ xIn a (uD Ax R)) ⟨tyM α, J.tyx⟩ (by tauto5)
  exact iff_intro cc l1 l2
omit E0 M Y0 Z0 F0 H0 w0 k0 w0' k0' r in
/-- **∗37·106**: E!R‘x .⊃: x ∈ R̆‘‘β .≡. R‘x ∈ β. Here with α and y. -/
theorem p37_106 (sa : HSymm G Ax a) {y : Nat} (hy : G y = some b) (sR : HSubs G Ax a (R.yat y)) : Pr G Ax (elim (.imp (EDs R y) (.iff (.base (rat y ∊(R.cnv “ α))) (Dsc R y (.base ∊α))))) := by
  have rich := Ea.rich; have cc := Ea.cc; have pa := P0.pa.1
  have tq := q_isThe pa (ty_yat R hy)
  have oE : OK G (elim (EDs R y)) := by simp only [elim, EDs]; typ2
  have l2 := p14_205 (Ax := Ax) rich cc pa (ty_yat R hy) sa (tyM α) -- ∗14·205
  have l1 : ∀ x, G x = some a → Pr G Ax (elim (EDs R y) ⊃ᶠ (elim (eqR x R y) ≡ᶠ rat x (R.yat y))) := fun x hx => p30_4 (Ax := Ax) rich cc R sa hy sR hx -- ∗30·4
  let u : RF := .ex a (.conj (isThe a (lift1 (R.yat y))) (identT a (bound 1) (bound 0)))
  have tu : TY G (rpush a rnil) u := ⟨pa, q_isTheB pa (q_lift (ty_yat R hy) a), q_ident pa (.idx rfl) (.idx rfl)⟩
  have e : ∀ x, rat x u = elim (eqR x R y) := fun x => by simp only [eqR, u]; opx; rfl
  have l3 : Pr G Ax (elim (EDs R y) ⊃ᶠ (Jm a ∊α ∊R y ≡ᶠ .ex a (u ⋏ ∊α))) := ex_iffC rich cc pa oE (ty_Jm hy (tyM α) (tyM R)) ⟨tu, tyM α⟩ fun x hx => by -- under (∃y): T3
    have k := l1 x hx; have o := qrat_ok hx (tyM α)
    show Pr G Ax (elim (EDs R y) ⊃ᶠ (rat x ∊α ⋏ rat x (R.yat y) ≡ᶠ rat x u ⋏ rat x ∊α))
    rw [e]
    exact lin1 cc k fun ok => lin0 (by sig) (by prop)
  have l2 : Pr G Ax (elim (Dsc R y (.base ∊α)) ≡ᶠ .ex a (u ⋏ ∊α)) := l2
  have l4 := p37_105 (Ax := Ax) R α hy -- ∗37·105
  show Pr G Ax (elim (EDs R y) ⊃ᶠ (rat y ∊(R.cnv “ α) ≡ᶠ elim (Dsc R y (.base ∊α))))
  generalize elim (EDs R y) = E at l3 ⊢; generalize elim (Dsc R y (.base ∊α)) = D at l2 ⊢; generalize RF.ex a (u ⋏ ∊α) = V at l2 l3
  exact lin1 cc l2 fun _ => lin1 cc l3 fun _ => lin1 cc l4 fun _ => lin0 (by sig) (by prop)
end Bk
end M3

#print axioms M3.n10_281i
#print axioms M3.p37_4
#print axioms M3.p37_401
#print axioms M3.l37_402
#print axioms M3.l37_402'
#print axioms M3.p37_402
#print axioms M3.p37_411
#print axioms M3.l37_411
#print axioms M3.p37_412
#print axioms M3.p37_42
#print axioms M3.p37_421
#print axioms M3.p37_43
#print axioms M3.p37_431
#print axioms M3.p37_44
#print axioms M3.p37_441
#print axioms M3.p37_45
#print axioms M3.p37_451
#print axioms M3.p37_46
#print axioms M3.p37_461
#print axioms M3.p37_462
#print axioms M3.p37_41
#print axioms M3.p37_413
#print axioms M3.p37_501
#print axioms M3.p37_502
#print axioms M3.p37_51
#print axioms M3.p37_52
#print axioms M3.p37_106
