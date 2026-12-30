import Research.M3.Star35
/-
∗36, relations with limited fields (pp. 291–292), in printed order but for the sections.
Experimental, AI-drafted, provisional, not independently verified. Codex's review: `handover/star36/ROUTES.md` §9. No earlier Lean file was changed for it.

`CONCORDANCE.csv` in `handover/star36` has the printed lines one by one. What the print leaves out is marked "uncited".

  `P ⪽ α`   **∗36·01**: P⥏α, in PM a sign of its own, = α↿P↾α     `fldC Ax P`   P⥏C‘P, the description with the smallest scope
  `aC Ax α P`   α ∩ C‘P     `Ca Ax P α`   C‘P ∩ α, by ∗22·02

P is a relation between terms of one type, since α limits both its arguments; so all of ∗36 is about one type.
"x, y ∈ α" is "x ∈ α . y ∈ α". P⥏α is by definition the relation α↿P↾α: what PM quote from ∗35 is about the same formula, and "∗36·11, which, as it is used in each case, is not referred to again" (p. 291) is marked "(∗36·11)".

Premisses, where a route asks for them, are those of ∗35.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- **∗36·01**: P⥏α = α↿P↾α. -/
def Kls.fld [PrA (A2 a a)] [PrA (A1 a)] (P : Rl G a a) (α : Kls G (A1 a)) : Rl G a a := bim α P α
scoped infixl:71 " ⪽ " => Kls.fld
theorem star36_01 [PrA (A2 a a)] [PrA (A1 a)] (P : Rl G a a) (α : Kls G (A1 a)) : P ⪽ α = bim α P α := rfl
/-- α ∩ C‘P and C‘P ∩ α, by ∗22·02. -/
abbrev aC (Ax : RF → Prop) [PrA (A2 a a)] [Cal G Ax (A2 a a)] [PrA (A1 a)] (α : Kls G (A1 a)) (P : Rl G a a) : Kls G (A1 a) := capDs α (ty_dV (mC (Ax := Ax)) P)
abbrev Ca (Ax : RF → Prop) [PrA (A2 a a)] [Cal G Ax (A2 a a)] [PrA (A1 a)] (P : Rl G a a) (α : Kls G (A1 a)) : Kls G (A1 a) := dsCap (ty_dV (mC (Ax := Ax)) P) α
/-- P⥏C‘P, by ∗36·01 and ∗35·03, C‘P having the smallest scope. -/
abbrev fldC (Ax : RF → Prop) [PrA (A2 a a)] [Cal G Ax (A2 a a)] [PrA (A1 a)] (P : Rl G a a) : Rl G a a := bimK (ty_xIn (ty_dV (mC (Ax := Ax)) P)) (tyM P) (ty_xIn (ty_dV (mC (Ax := Ax)) P))

/-! ## 1. ∗36·11 to ·24, ·27 to ·29, ·34, ·35 -/

section Pt
variable [P0 : PrA (A2 a a)] [Pa : PrA (A1 a)] [E0 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [C0 : Cyl11 G Ax a a] (α β : Kls G (A1 a)) (P Q : Rl G a a)
instance : RdC Ax (P ⪽ α) := (inferInstance : RdC Ax (bim α P α))
/-- **∗36·11** [(∗36·01)]: P⥏α = α↿P↾α. By the definition both sides are one relation; that it is equal to itself is ∗21·2, uncited. -/
theorem p36_11 : Pr G Ax (P ⪽ α ≐ bim α P α) := k20_2 (bim α P α)
/-- **∗36·13** [∗36·11 . ∗35·102]: x(P⥏α)y .≡. x, y ∈ α . xPy. -/
theorem p36_13 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : Pr G Ax (rat2 x y ∊(P ⪽ α) ≡ᶠ (rat x ∊α ⋏ rat y ∊α) ⋏ rat2 x y ∊P) := by
  have l1 : Pr G Ax (rat2 x y ∊(P ⪽ α) ≡ᶠ (rat x ∊α ⋏ rat2 x y ∊P) ⋏ rat y ∊α) := p35_102 α P α hx hy -- ∗36·11, by definition . ∗35·102
  exact by5 E0.cc [l1]

/-- ∗36·13 for every x and y. -/
theorem f36_13 : Fa G Ax (A2 a a) (∊(P ⪽ α) ≡ᶠ (rshift ∊α ⋏ ∊P) ⋏ ∊α) := f35_102 α P α

/-! ### Equals within P⥏α. PM have no proposition for it, here or in ∗35, and cite nothing where they need it. -/
/-- P = Q .⊃. P⥏α = Q⥏α. -/
theorem fldRel [RdC Ax P] [RdC Ax Q] : Pr G Ax (P ≐ Q ⊃ᶠ P ⪽ α ≐ Q ⪽ α) := eqAtC _ _ (okE P Q) fun x y hx hy => by5 E0.cc [atEq (Ax := Ax) P Q hx hy, p36_13 (Ax := Ax) α P hx hy, p36_13 (Ax := Ax) α Q hx hy]
omit P0 E0 C0 in
/-- α = β at a name. -/
theorem atEq1 [RdC Ax α] [RdC Ax β] {x : Nat} (hx : G x = some a) : Pr G Ax (α ≐ β ⊃ᶠ (rat x ∊α ≡ᶠ rat x ∊β)) :=
  s_impT Ea.cc (s_iff1 Ea.cc (k20_43 α β)) (QTrace.inst (Ax := Ax) hx (u := ∊α ≡ᶠ ∊β) (tyI (as := A1 a) (tyM α) (tyM β)) Pa.pa.1)
/-- α = β .⊃. P⥏α = P⥏β. -/
theorem fldKls [RdC Ax α] [RdC Ax β] : Pr G Ax (α ≐ β ⊃ᶠ P ⪽ α ≐ P ⪽ β) := eqAtC _ _ (okE α β) fun x y hx hy => by5 E0.cc [atEq1 (Ax := Ax) α β hx, atEq1 (Ax := Ax) α β hy, p36_13 (Ax := Ax) α P hx hy, p36_13 (Ax := Ax) β P hx hy]
/-- P = Q .⊃. α↿P = α↿Q and P↾α = Q↾α; α = β .⊃. α↿P↾γ = β↿P↾γ. -/
theorem limRel [RdC Ax P] [RdC Ax Q] : Pr G Ax (P ≐ Q ⊃ᶠ α ↿ P ≐ α ↿ Q) := eqAtC _ _ (okE P Q) fun x y hx hy => by5 E0.cc [atEq (Ax := Ax) P Q hx hy, p35_1 (Ax := Ax) α P hx hy, p35_1 (Ax := Ax) α Q hx hy]
theorem rimRel [RdC Ax P] [RdC Ax Q] : Pr G Ax (P ≐ Q ⊃ᶠ P ↾ α ≐ Q ↾ α) := eqAtC _ _ (okE P Q) fun x y hx hy => by5 E0.cc [atEq (Ax := Ax) P Q hx hy, p35_101 (Ax := Ax) P α hx hy, p35_101 (Ax := Ax) Q α hx hy]
theorem bimKls (γ : Kls G (A1 a)) [RdC Ax α] [RdC Ax β] : Pr G Ax (α ≐ β ⊃ᶠ bim α P γ ≐ bim β P γ) := eqAtC _ _ (okE α β) fun x y hx hy => by5 E0.cc [atEq1 (Ax := Ax) α β hx, p35_102 (Ax := Ax) α P γ hx hy, p35_102 (Ax := Ax) β P γ hx hy]
omit Pa Ea C0 in
/-- K = L . L = M .⊃. K = M, detached: ∗21·22, uncited wherever it is used. -/
theorem join22 {K L M : Rl G a a} [RdC Ax K] [RdC Ax L] [RdC Ax M] (h : Pr G Ax (K ≐ L)) (k : Pr G Ax (L ≐ M)) : Pr G Ax (K ≐ M) := by5 E0.cc [h, k, eqJoin (Ax := Ax) K L M]
omit Pa Ea C0 in
/-- ∗21·21, detached. -/
theorem turn21 {K L : Rl G a a} [RdC Ax K] [RdC Ax L] (h : Pr G Ax (K ≐ L)) : Pr G Ax (L ≐ K) := by5 E0.cc [h, eqTurn (Ax := Ax) K L]

/-- **∗36·2** [∗35·15]: P⥏α ∩̇ Q⥏β = (P ∩̇ Q)⥏(α ∩ β). -/
theorem p36_2 : Pr G Ax ((P ⪽ α) ∩ᶜ (Q ⪽ β) ≐ (P ∩ᶜ Q) ⪽ (α ∩ᶜ β)) := p35_15 α β P Q α β -- (∗36·11)
/-- **∗36·201** [∗36·2]: P⥏α ∩̇ P⥏β = P⥏(α ∩ β). -/
theorem p36_201 [RdC Ax P] : Pr G Ax ((P ⪽ α) ∩ᶜ (P ⪽ β) ≐ P ⪽ (α ∩ᶜ β)) := by
  have l1 := p36_2 (Ax := Ax) α β P P -- ∗36·2
  have l2 : Pr G Ax (P ∩ᶜ P ≐ P) := k22_5 P -- uncited: ∗23·5
  exact join22 l1 (.mp l2 (fldRel (α ∩ᶜ β) (P ∩ᶜ P) P)) -- uncited: ∗21·22, and equals within P⥏α
/-- **∗36·202** [∗36·2]: P⥏α ∩̇ Q⥏α = (P ∩̇ Q)⥏α. -/
theorem p36_202 [RdC Ax α] : Pr G Ax ((P ⪽ α) ∩ᶜ (Q ⪽ α) ≐ (P ∩ᶜ Q) ⪽ α) := by
  have l1 := p36_2 (Ax := Ax) α α P Q -- ∗36·2
  have l2 : Pr G Ax (α ∩ᶜ α ≐ α) := k22_5 α -- uncited: ∗22·5
  exact join22 l1 (.mp l2 (fldKls (α ∩ᶜ α) α (P ∩ᶜ Q))) -- uncited: ∗21·22, and equals within P⥏α
/-- **∗36·203** [∗35·18]: P⥏α ∩̇ Q = (P ∩̇ Q)⥏α. -/
theorem p36_203 : Pr G Ax ((P ⪽ α) ∩ᶜ Q ≐ (P ∩ᶜ Q) ⪽ α) := by_and1 E0.cc (p35_18 (Ax := Ax) α P Q α) -- (∗36·11)
/-- **∗36·21** [∗35·33·34]: (P⥏α)⥏β = P⥏(α ∩ β). -/
theorem p36_21 : Pr G Ax ((P ⪽ α) ⪽ β ≐ P ⪽ (α ∩ᶜ β)) := by
  have l0 : Pr G Ax ((P ⪽ α) ⪽ β ≐ β ↿ ((P ⪽ α) ↾ β)) := l21_2 β (P ⪽ α) β -- uncited: ∗35·21
  have l1 : Pr G Ax ((P ⪽ α) ↾ β ≐ bim α P (α ∩ᶜ β)) := p35_33 α P α β -- ∗35·33
  have l2 : Pr G Ax (β ↿ bim α P (α ∩ᶜ β) ≐ bim (β ∩ᶜ α) P (α ∩ᶜ β)) := p35_34 β α P (α ∩ᶜ β) -- ∗35·34
  have l3 : Pr G Ax (bim (β ∩ᶜ α) P (α ∩ᶜ β) ≐ P ⪽ (α ∩ᶜ β)) := .mp (k22_51 β α) (bimKls (β ∩ᶜ α) (α ∩ᶜ β) P (α ∩ᶜ β)) -- uncited: ∗22·51
  exact join22 l0 (join22 (.mp l1 (limRel β _ _)) (join22 l2 l3)) -- uncited: ∗21·22, and equals within β↿R and α↿P↾γ
/-- **∗36·23** [∗35·422]: (P ⊍ Q)⥏α = P⥏α ⊍ Q⥏α. -/
theorem p36_23 : Pr G Ax ((P ∪ᶜ Q) ⪽ α ≐ (P ⪽ α) ∪ᶜ (Q ⪽ α)) := p35_422 α P Q α -- (∗36·11)
/-- **∗36·24** [∗35·432]: α ⊂ β .⊃. P⥏α ⋐ P⥏β. -/
theorem p36_24 : Pr G Ax (α ⋐ β ⊃ᶠ P ⪽ α ⋐ P ⪽ β) := by
  have l1 : Pr G Ax (α ⋐ β ⋏ α ⋐ β ⊃ᶠ P ⪽ α ⋐ P ⪽ β) := p35_432 α β P α β -- ∗35·432 (∗36·11)
  exact by5 E0.cc [l1]
/-- **∗36·241** [∗35·462]: P ⋐ Q .⊃. P⥏α ⋐ Q⥏α. -/
theorem p36_241 : Pr G Ax (P ⋐ Q ⊃ᶠ P ⪽ α ⋐ Q ⪽ α) := p35_462 α P Q α -- (∗36·11)
/-- **∗36·28** [∗35·76]: P⥏V = P, the last equation of ∗35·76. -/
theorem p36_28 [RdC Ax P] : Pr G Ax (P ⪽ 𝐕 ≐ P) := by_and2 E0.cc (by_and2 E0.cc (p35_76 (Ax := Ax) P)) -- (∗36·11)
/-- **∗36·29** [∗35·822]: P⥏α = P ∩̇ α↑α. -/
theorem p36_29 : Pr G Ax (P ⪽ α ≐ P ∩ᶜ (α ⇑ α)) := p35_822 α P α -- (∗36·11)
/-- **∗36·34** [∗35·53]: Cnv‘(P⥏α) = (P̆)⥏α. -/
theorem p36_34 [Cnv11 G Ax a a] [Conv11 G Ax a a] : Pr G Ax (CnvD (P ⪽ α) (isRel (A2 a a) (P.cnv ⪽ α))) := p35_53 α α P -- (∗36·11)

section Prod
variable [W : Prod11 G Ax a a a]
/-- **∗36·22**: (P⥏α) | (Q⥏α) ⋐ (P | Q)⥏α. -/
theorem p36_22 [RdC Ax P] [RdC Ax Q] : Pr G Ax ((P ⪽ α).prod (Q ⪽ α) ⋐ (P.prod Q) ⪽ α) := leAt _ _ fun x z hx hz => by -- ∗11·11
  have cc := E0.cc; have pa := Pa.pa.1; have tα := tyM α
  let t : RF := atx x ∊P ⋏ rat z ∊Q
  have oC : OK G (rat x ∊α ⋏ rat z ∊α) := ⟨qrat_ok hx tα, qrat_ok hz tα⟩
  have ht : TY G (rpush a rnil) t := ty_Th hx hz (tyM P) (tyM Q)
  have hφ : TY G (rpush a rnil) (rshift (rat x ∊α ⋏ rat z ∊α) ⋏ t) := ⟨q_shift oC a, ht⟩
  have l1 : Pr G Ax (Th a ∊(P ⪽ α) ∊(Q ⪽ α) x z ≡ᶠ .ex a ((rshift (rat x ∊α ⋏ rat z ∊α) ⋏ t) ⋏ ∊α)) := ex_iff E0.rich cc pa (ty_Th hx hz (tyM _) (tyM _)) (w := (rshift (rat x ∊α ⋏ rat z ∊α) ⋏ t) ⋏ ∊α) ⟨hφ, tα⟩ fun y hy => by -- ∗36·13, under (∃y)
    rw [at_Th]
    show Pr G Ax (_ ≡ᶠ (rat y (rshift (rat x ∊α ⋏ rat z ∊α)) ⋏ rat y t) ⋏ rat y ∊α)
    rw [ratShift, at_Th]
    exact by5 cc [p36_13 (Ax := Ax) α P hx hy, p36_13 (Ax := Ax) α Q hy hz]
  have l2 : Pr G Ax (.ex a ((rshift (rat x ∊α ⋏ rat z ∊α) ⋏ t) ⋏ ∊α) ⊃ᶠ .ex a (rshift (rat x ∊α ⋏ rat z ∊α) ⋏ t) ⋏ .ex a ∊α) := n10_5 (as := A1 a) E0.rich cc Pa.pa (p := rshift (rat x ∊α ⋏ rat z ∊α) ⋏ t) (q := ∊α) hφ tα -- ∗10·5
  have l3 : Pr G Ax ((rat x ∊α ⋏ rat z ∊α) ⋏ Th a ∊P ∊Q x z ≡ᶠ .ex a (rshift (rat x ∊α ⋏ rat z ∊α) ⋏ t)) := cite10_35 (Ax := Ax) E0.rich cc pa oC ht -- ∗10·35
  exact by5 cc [p34_1 (Ax := Ax) (P ⪽ α) (Q ⪽ α) hx hz, l1, l2, l3, p34_1 (Ax := Ax) P Q hx hz, p36_13 (Ax := Ax) α (P.prod Q) hx hz] -- ∗34·1; (1) . ∗10·35 . ∗34·1
/-- **∗36·35** [∗36·22]: (P⥏α)² ⋐ (P²)⥏α. -/
theorem p36_35 [RdC Ax P] : Pr G Ax ((P ⪽ α).sq ⋐ P.sq ⪽ α) := p36_22 α P P -- (∗34·02)
end Prod
end Pt

/-! ## 2. Where fields come in: ∗36·25 to ·27, ·3 to ·33, ·4 -/

section Fd
variable [P0 : PrA (A2 a a)] [Pa : PrA (A1 a)] [E0 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [Z0 : PrA (Zs a a a)] [F0 : Cal G Ax (Zs a a a)] [C0 : Cyl11 G Ax a a]
  [w1 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [w2 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := a))] [k2 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := a))]
  [w3 : D11 (mC (G := G) (Ax := Ax) (a := a))] [k3 : D1 (mC (G := G) (Ax := Ax) (a := a))]
  (α β : Kls G (A1 a)) (P Q : Rl G a a)
/-- **∗36·25**: C‘P ⊂ α .≡. P⥏α = P. -/
theorem p36_25 [RdC Ax P] : Pr G Ax (allN (A1 a) (xIn a (uC Ax P) ⊃ᶠ ∊α) ≡ᶠ P ⪽ α ≐ P) := by
  have tα := tyM α; have tP := tyM P; have t : TY G (pushN (A2 a a) rnil) (∊P ⊃ᶠ rshift ∊α ⋏ ∊α) := ⟨tP, q_shift tα a, q_more tα _⟩
  have l1 : Pr G Ax (P ⪽ α ≐ P ≡ᶠ allN (A2 a a) (∊P ⊃ᶠ rshift ∊α ⋏ ∊α)) := -- ∗36·13 . ∗4·7
    iff_syll E0.cc (k20_43 (P ⪽ α) P) (lnE (fc (f36_13 α P) f0) (p := ∊(P ⪽ α) ≡ᶠ ∊P) (tyI (tyM _) tP) t (by tauto5)) -- uncited: ∗21·43
  exact iff_syll E0.cc (p33_352 (Ax := Ax) P α) (iff_comm' E0.cc l1) -- ∗33·352
omit P0 E0 Z0 F0 C0 w1 k1 w2 k2 w3 k3 in
/-- ᗡ‘P ∩ α = Λ, or D‘P ∩ α = Λ, if C‘P ∩ α = Λ. PM pass this over. -/
theorem nulC {u v : RF} {q r : Kls G (A1 a)} (I : Is Ax u q) (J : Is Ax v r) (h : Pr G Ax (allN (A1 a) (xIn a u ⊃ᶠ xIn a v))) : Pr G Ax (dsCap J.ty α ≐ 𝚲 ⊃ᶠ dsCap I.ty α ≐ 𝚲) := by
  haveI := I.redR' α; haveI := J.redR' α
  have l1 : Pr G Ax (dsCap I.ty α ⋐ dsCap J.ty α) := .mp h (lnI (fc (I.dsCap33 α) (fc (J.dsCap33 α) f0)) (p := xIn a u ⊃ᶠ xIn a v) ⟨I.tyx, J.tyx⟩ (q := ∊(dsCap I.ty α) ⊃ᶠ ∊(dsCap J.ty α)) ⟨tyM _, tyM _⟩ (by tauto5)) -- uncited: ∗22·48, with ∗20·57
  exact by5 Ea.cc [l1, k22_55 (Ax := Ax) (dsCap J.ty α) 𝚲 (dsCap I.ty α), p24_13 (Ax := Ax) (dsCap I.ty α)] -- uncited: ∗22·55, ∗24·13
/-- **∗36·26** [∗35·473·474]: C‘P ∩ α = Λ .⊃. P | (Q⥏α) = Λ̇ . (Q⥏α) | P = Λ̇. -/
theorem p36_26 [Prod11 G Ax a a a] [RdC Ax P] : Pr G Ax (Ca Ax P α ≐ 𝚲 ⊃ᶠ P.prod (Q ⪽ α) ≐ 𝚲 ⋏ (Q ⪽ α).prod P ≐ 𝚲) := by
  have m := p33_161 (Ax := Ax) P -- uncited: ∗33·161
  have n1 := nulC α (iI (Ax := Ax) P) (iC (Ax := Ax) P) (by_and2 Ea.cc m)
  have n2 := nulC α (iD (Ax := Ax) P) (iC (Ax := Ax) P) (by_and1 Ea.cc m)
  have l1 : Pr G Ax (Ia Ax P α ≐ 𝚲 ⊃ᶠ P.prod (Q ⪽ α) ≐ 𝚲) := p35_473 α α P Q -- ∗35·473 (∗36·11)
  have l2 : Pr G Ax (Da Ax P α ≐ 𝚲 ⊃ᶠ (Q ⪽ α).prod P ≐ 𝚲) := p35_474 α α Q P -- ∗35·474 (∗36·11)
  exact by5 E0.cc [n1, n2, l1, l2]
omit w3 k3 in
/-- **∗36·27** [∗35·75]: P⥏Λ = Λ̇, the last equation of ∗35·75. -/
theorem p36_27 [RdC Ax P] : Pr G Ax (P ⪽ 𝚲 ≐ 𝚲) := by_and2 E0.cc (by_and2 E0.cc (by_and2 E0.cc (p35_75 (Ax := Ax) 𝚲 P 𝚲))) -- (∗36·11)
/-- **∗36·3**: P⥏α = P⥏(α ∩ C‘P). -/
theorem p36_3 [RdC Ax P] : Pr G Ax (P ⪽ α ≐ P ⪽ aC Ax α P) := eqAt _ _ fun x y hx hy => by -- uncited: ∗11·11 . ∗21·43
  have o1 := (iC (Ax := Ax) P).okAt hx; have o2 := (iC (Ax := Ax) P).okAt hy; have o3 := qrat_ok hx (tyM α); have o4 := qrat_ok hy (tyM α)
  have l1 : Pr G Ax (rat2 x y ∊P ≡ᶠ (DoD (mC (Ax := Ax)) P (inAt a x) ⋏ DoD (mC (Ax := Ax)) P (inAt a y)) ⋏ rat2 x y ∊P) := by5 E0.cc [p33_17 (Ax := Ax) P hx hy] -- ∗33·17 . ∗4·71
  have l2 : Pr G Ax ((rat x ∊α ⋏ rat y ∊α) ⋏ rat2 x y ∊P ≡ᶠ (rat x ∊α ⋏ rat y ∊α) ⋏ ((DoD (mC (Ax := Ax)) P (inAt a x) ⋏ DoD (mC (Ax := Ax)) P (inAt a y)) ⋏ rat2 x y ∊P)) := by5 E0.cc [l1] -- Fact
  have l3 : Pr G Ax ((rat x ∊α ⋏ rat y ∊α) ⋏ rat2 x y ∊P ≡ᶠ (rat x ∊(aC Ax α P) ⋏ rat y ∊(aC Ax α P)) ⋏ rat2 x y ∊P) := by5 E0.cc [l2, aAt (iC (Ax := Ax) P) α hx, aAt (iC (Ax := Ax) P) α hy] -- ∗22·33
  have l4 : Pr G Ax ((rat x ∊α ⋏ rat y ∊α) ⋏ rat2 x y ∊P ≡ᶠ rat2 x y ∊(P ⪽ aC Ax α P)) := by5 E0.cc [l3, p36_13 (Ax := Ax) (aC Ax α P) P hx hy] -- ∗36·13: (1)
  exact by5 E0.cc [l4, p36_13 (Ax := Ax) α P hx hy] -- (1) . ∗36·13
/-- **∗36·31** [∗36·3·27]: α ∩ C‘P = Λ .⊃. P⥏α = Λ̇. -/
theorem p36_31 [RdC Ax P] : Pr G Ax (aC Ax α P ≐ 𝚲 ⊃ᶠ P ⪽ α ≐ 𝚲) := by
  haveI := (iC (Ax := Ax) P).redR α
  exact by5 E0.cc [p36_3 (Ax := Ax) α P, p36_27 (Ax := Ax) P, fldKls (Ax := Ax) (aC Ax α P) 𝚲 P, eqJoin (Ax := Ax) (P ⪽ α) (P ⪽ aC Ax α P) (P ⪽ 𝚲), eqJoin (Ax := Ax) (P ⪽ α) (P ⪽ 𝚲) 𝚲] -- ∗36·3·27; uncited: ∗21·22, and equals within P⥏α
/-- **∗36·32** [∗36·3]: α ∩ C‘P = β ∩ C‘P .⊃. P⥏α = P⥏β. -/
theorem p36_32 [RdC Ax P] : Pr G Ax (aC Ax α P ≐ aC Ax β P ⊃ᶠ P ⪽ α ≐ P ⪽ β) := by
  haveI := (iC (Ax := Ax) P).redR α; haveI := (iC (Ax := Ax) P).redR β
  exact by5 E0.cc [p36_3 (Ax := Ax) α P, turn21 (p36_3 (Ax := Ax) β P), fldKls (Ax := Ax) (aC Ax α P) (aC Ax β P) P, eqJoin (Ax := Ax) (P ⪽ α) (P ⪽ aC Ax α P) (P ⪽ aC Ax β P), eqJoin (Ax := Ax) (P ⪽ α) (P ⪽ aC Ax β P) (P ⪽ β)] -- ∗36·3 twice; uncited: ∗21·21·22, and equals within P⥏α
omit w1 k1 w2 k2 in
/-- ∗12·11 at P⥏C‘P, by ∗20·57. -/
theorem rdFldC [RdC Ax P] : RdC Ax (fldC Ax P) := by
  have I := iC (Ax := Ax) P
  have m : Fa G Ax (A1 a) (∊((mC (Ax := Ax)).K P) ≡ᶠ xIn a (uC Ax P)) := mkF (fc I.mem f0) (tyI (tyM _) I.tyx) (by tauto5)
  exact rd_bim m P m
/-- **∗36·33** [∗36·25]: P⥏C‘P = P. -/
theorem p36_33 [RdC Ax P] : Pr G Ax (fldC Ax P ≐ P) := by
  haveI := rdFldC (Ax := Ax) P
  let K : Kls G (A1 a) := (mC (Ax := Ax)).K P
  have I := iC (Ax := Ax) P
  have l1 : Pr G Ax (allN (A1 a) (xIn a (uC Ax P) ⊃ᶠ ∊K) ≡ᶠ P ⪽ K ≐ P) := p36_25 K P -- ∗36·25, at the class that C‘P is
  have l2 : Pr G Ax (K ⋐ K) := k22_42 K -- uncited: ∗22·42
  have l3 : Pr G Ax (allN (A1 a) (xIn a (uC Ax P) ⊃ᶠ ∊K)) := .mp l2 (lnI (fc I.mem f0) (p := ∊K ⊃ᶠ ∊K) ⟨tyM K, tyM K⟩ ⟨I.tyx, tyM K⟩ (by tauto5)) -- uncited: ∗20·57
  have l4 : Pr G Ax (fldC Ax P ≐ P ⪽ K) := eqAt _ _ fun x y hx hy => by -- uncited: ∗20·57, at the other two places
    have m1 : Pr G Ax (rat x (xIn a (uC Ax P)) ≡ᶠ rat x ∊K) := I.mem.at1 hx
    have m2 : Pr G Ax (rat y (xIn a (uC Ax P)) ≡ᶠ rat y ∊K) := I.mem.at1 hy
    exact by5 E0.cc [bimK_at (Ax := Ax) I.tyx (tyM P) I.tyx hx hy, m1, m2, p36_13 (Ax := Ax) K P hx hy]
  exact join22 l4 (by5 E0.cc [l1, l3])
omit w3 k3 in
/-- **∗36·4**: α ∩ D‘R = Λ .∨. α ∩ ᗡ‘R = Λ :⊃. (R ⊍ S)⥏α = S⥏α. -/
theorem p36_4 (R S : Rl G a a) [RdC Ax R] : Pr G Ax (aD Ax α R ≐ 𝚲 ⋎ aI Ax α R ≐ 𝚲 ⊃ᶠ (R ∪ᶜ S) ⪽ α ≐ S ⪽ α) := by
  have t : ∀ T : Rl G a a, Pr G Ax (T ⪽ α ≐ (α ↿ T) ↾ α) := fun T => by_and1 E0.cc (p35_21 α T α) -- ∗35·21
  have t' : ∀ T : Rl G a a, Pr G Ax (T ⪽ α ≐ α ↿ (T ↾ α)) := fun T => join22 (t T) (by_and2 E0.cc (p35_21 α T α))
  have m1 : Pr G Ax (aD Ax α R ≐ 𝚲 ⊃ᶠ α ↿ (R ∪ᶜ S) ≐ α ↿ S) := p35_643 α R S -- ∗35·643
  have l1 : Pr G Ax (aD Ax α R ≐ 𝚲 ⊃ᶠ (R ∪ᶜ S) ⪽ α ≐ S ⪽ α) := -- (1): ∗35·21; uncited: ∗21·21·22, and equals within R↾α
    by5 E0.cc [m1, rimRel (Ax := Ax) α (α ↿ (R ∪ᶜ S)) (α ↿ S), t (R ∪ᶜ S), turn21 (t S), eqJoin (Ax := Ax) ((R ∪ᶜ S) ⪽ α) ((α ↿ (R ∪ᶜ S)) ↾ α) ((α ↿ S) ↾ α), eqJoin (Ax := Ax) ((R ∪ᶜ S) ⪽ α) ((α ↿ S) ↾ α) (S ⪽ α)]
  have m2 : Pr G Ax (aI Ax α R ≐ 𝚲 ⊃ᶠ (R ∪ᶜ S) ↾ α ≐ S ↾ α) := p35_644 R S α -- "Similarly": ∗35·644
  have l2 : Pr G Ax (aI Ax α R ≐ 𝚲 ⊃ᶠ (R ∪ᶜ S) ⪽ α ≐ S ⪽ α) := -- (2)
    by5 E0.cc [m2, limRel (Ax := Ax) α ((R ∪ᶜ S) ↾ α) (S ↾ α), t' (R ∪ᶜ S), turn21 (t' S), eqJoin (Ax := Ax) ((R ∪ᶜ S) ⪽ α) (α ↿ ((R ∪ᶜ S) ↾ α)) (α ↿ (S ↾ α)), eqJoin (Ax := Ax) ((R ∪ᶜ S) ⪽ α) (α ↿ (S ↾ α)) (S ⪽ α)]
  have o : OK G (aD Ax α R ≐ 𝚲 ⋎ aI Ax α R ≐ 𝚲) := ⟨okE (aD Ax α R) 𝚲, okE (aI Ax α R) 𝚲⟩
  exact by5 E0.cc [l1, l2] -- (1) . (2)
end Fd
end M3

#print axioms M3.star36_01
#print axioms M3.p36_11
#print axioms M3.p36_13
#print axioms M3.f36_13
#print axioms M3.fldRel
#print axioms M3.atEq1
#print axioms M3.fldKls
#print axioms M3.limRel
#print axioms M3.rimRel
#print axioms M3.bimKls
#print axioms M3.join22
#print axioms M3.turn21
#print axioms M3.p36_2
#print axioms M3.p36_201
#print axioms M3.p36_202
#print axioms M3.p36_203
#print axioms M3.p36_21
#print axioms M3.p36_23
#print axioms M3.p36_24
#print axioms M3.p36_241
#print axioms M3.p36_28
#print axioms M3.p36_29
#print axioms M3.p36_34
#print axioms M3.p36_22
#print axioms M3.p36_35
#print axioms M3.p36_25
#print axioms M3.nulC
#print axioms M3.p36_26
#print axioms M3.p36_27
#print axioms M3.p36_3
#print axioms M3.p36_31
#print axioms M3.p36_32
#print axioms M3.rdFldC
#print axioms M3.p36_33
#print axioms M3.p36_4
