import Research.M3.Star37Kit
/-
∗37, plural descriptive functions (pp. 293–310): the propositions about terms.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- **∗37·01** as a definition. -/
theorem star37_01 [PrA (A2 a b)] [PrA (A1 b)] (R : Rl G a b) (β : Kls G (A1 b)) : (R “ β).f = .ex b (∊β ⋏ ∊R) := rfl

/-! ## 1. ∗37·1, ·105, ·13, ·15 to ·222 -/

section Pt
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [M : Img11 G Ax a b] (P Q R : Rl G a b) (α β : Kls G (A1 b)) (γ : Kls G (A1 a)) [p : RdC Ax P] [q : RdC Ax Q] [r : RdC Ax R]
section
variable {x : Nat} (hx : G x = some a)
include hx
omit E0 Eb in
/-- **∗37·1** [∗20·3 . (∗37·01)]: x ∈ R‘‘β .≡. (∃y) . y ∈ β . xRy. -/
theorem p37_1 : Pr G Ax (rat x ∊(R “ β) ≡ᶠ Im b ∊β ∊R x) :=
  haveI : RdC Ax (imgK (tyM β) (tyM R)) := (inferInstance : RdC Ax (R “ β))
  imgK_at hx (tyM β) (tyM R)
end
omit E0 Eb in
/-- ∗37·1 for every x. -/
theorem f37_1 : Fa G Ax (A1 a) (∊(R “ β) ≡ᶠ .ex b (∊β ⋏ ∊R)) := f20_3 (R “ β)
omit Eb in
/-- **∗37·13**: P = Q .⊃. P‘‘β = Q‘‘β. -/
theorem p37_13 : Pr G Ax (P ≐ Q ⊃ᶠ P “ β ≐ Q “ β) := klAtC _ _ (okE P Q) fun x hx => by -- ∗10·11·21 . ∗20·43, uncited
  have l1 : ∀ y, G y = some b → Pr G Ax (P ≐ Q ⊃ᶠ (rat y ∊β ⋏ rat2 x y ∊P ≡ᶠ rat y ∊β ⋏ rat2 x y ∊Q)) := fun y hy => by -- ∗21·43 . Fact
    have o : OK G (rat y ∊β) := qrat_ok hy (tyM β)
    exact by5 Ea.cc [atEq (Ax := Ax) P Q hx hy]
  have l2 : Pr G Ax (P ≐ Q ⊃ᶠ (Im b ∊β ∊P x ≡ᶠ Im b ∊β ∊Q x)) := Im_iffC hx (tyM β) (tyM P) Ea.rich Ea.cc (tyM β) (tyM Q) (okE P Q) l1 -- ∗10·281
  exact by5 Ea.cc [l2, p37_1 (Ax := Ax) P β hx, p37_1 (Ax := Ax) Q β hx] -- ∗37·1
omit E0 Eb in
/-- **∗37·2**: α ⊂ β .⊃. P‘‘α ⊂ P‘‘β. -/
theorem p37_2 : Pr G Ax (α ⋐ β ⊃ᶠ P “ α ⋐ P “ β) := subAtC _ _ (okS α β) fun x hx => by -- ∗10·11·21, uncited
  have l1 : ∀ y, G y = some b → Pr G Ax (α ⋐ β ⊃ᶠ (rat y ∊α ⋏ rat2 x y ∊P ⊃ᶠ rat y ∊β ⋏ rat2 x y ∊P)) := fun y hy => by -- ∗22·1 . ∗10·31
    have o := ok2 (tyM P) hx hy
    exact by5 Ea.cc [le1 (Ax := Ax) hy α β]
  have l2 := Im_impC hx (tyM α) (tyM P) Ea.rich Ea.cc (tyM β) (tyM P) (okS α β) l1 -- ∗10·28
  exact by5 Ea.cc [l2, p37_1 (Ax := Ax) P α hx, p37_1 (Ax := Ax) P β hx] -- ∗37·1
omit Eb in
/-- **∗37·201**: P ⪽̇ Q .⊃. P‘‘α ⊂ Q‘‘α. "Similar proof." -/
theorem p37_201 : Pr G Ax (P ⋐ Q ⊃ᶠ P “ α ⋐ Q “ α) := subAtC _ _ (okS P Q) fun x hx => by
  have l1 : ∀ y, G y = some b → Pr G Ax (P ⋐ Q ⊃ᶠ (rat y ∊α ⋏ rat2 x y ∊P ⊃ᶠ rat y ∊α ⋏ rat2 x y ∊Q)) := fun y hy => by
    have o : OK G (rat y ∊α) := qrat_ok hy (tyM α)
    exact by5 Ea.cc [atLe (Ax := Ax) P Q hx hy]
  have l2 := Im_impC hx (tyM α) (tyM P) Ea.rich Ea.cc (tyM α) (tyM Q) (okS P Q) l1
  exact by5 Ea.cc [l2, p37_1 (Ax := Ax) P α hx, p37_1 (Ax := Ax) Q α hx]
omit Eb in
/-- **∗37·202** [∗37·2·201]: α ⊂ β . P ⪽̇ Q .⊃. P‘‘α ⊂ Q‘‘β. -/
theorem p37_202 : Pr G Ax (α ⋐ β ⋏ P ⋐ Q ⊃ᶠ P “ α ⋐ Q “ β) :=
  by5 Ea.cc [p37_2 (Ax := Ax) P α β, p37_201 (Ax := Ax) P Q β, k22_44 (Ax := Ax) (P “ α) (P “ β) (Q “ β)] -- uncited: ∗22·44
omit E0 in
/-- **∗37·21**: P‘‘(α ∩ β) ⊂ P‘‘α ∩ P‘‘β. -/
theorem p37_21 : Pr G Ax (P “ (α ∩ᶜ β) ⋐ P “ α ∩ᶜ P “ β) := subAt _ _ fun x hx => by -- ∗10·11, uncited
  have tα := tyM α; have tβ := tyM β
  have l1 := p37_1 (Ax := Ax) P (α ∩ᶜ β) hx -- ∗37·1
  have l2 : Pr G Ax (Im b ∊(α ∩ᶜ β) ∊P x ⊃ᶠ Im b ∊α ∊P x ⋏ Im b ∊β ∊P x) := by -- ∗22·33 . ∗10·5
    have o1 := ok_Im hx tα (tyM P); have o2 := ok_Im hx tβ (tyM P)
    exact Im_E hx (tyM _) (tyM P) Ea.rich ⟨o1, o2⟩ fun y hy => by5 Ea.cc [cap1 (Ax := Ax) hy α β, Im_I (Ax := Ax) hx tα (tyM P) hy, Im_I (Ax := Ax) hx tβ (tyM P) hy]
  exact by5 Ea.cc [l1, l2, p37_1 (Ax := Ax) P α hx, p37_1 (Ax := Ax) P β hx, cap1 (Ax := Ax) hx (P “ α) (P “ β)] -- ∗37·1 . ∗22·33
omit Eb in
/-- **∗37·15**: R‘‘α ⊂ D‘R. -/
theorem p37_15 [Y0 : PrA (Zs a a b)] [F0 : Cal G Ax (Zs a a b)] [w0 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k0 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] : Pr G Ax (allN (A1 a) (∊(R “ α) ⊃ᶠ xIn a (uD Ax R))) := inX _ (iD (Ax := Ax) R).ty fun x hx => by
  have o : OK G (.ex b (R.xat x)) := ⟨P0.pa.2.1, ty_xat R hx⟩
  have l2 : Pr G Ax (Im b ∊α ∊R x ⊃ᶠ .ex b (R.xat x)) := Im_E hx (tyM α) (tyM R) Ea.rich o fun y hy => by
    have o1 : OK G (rat y ∊α) := qrat_ok hy (tyM α)
    have e : Pr G Ax (rat2 x y ∊R ⊃ᶠ .ex b (R.xat x)) := .exI hy (ty_xat R hx) P0.pa.2.1
    exact by5 Ea.cc [e]
  have l3 : Pr G Ax (rat x ∊(R “ α) ⊃ᶠ DoD (mD (Ax := Ax)) R (inAt a x)) := by5 Ea.cc [p37_1 (Ax := Ax) R α hx, l2, p33_13 (Ax := Ax) R hx]
  exact l3
omit Eb in
/-- **∗37·211**: (P ∩̇ Q)‘‘α ⊂ P‘‘α ∩ Q‘‘α. "Similar proof." -/
theorem p37_211 : Pr G Ax ((P ∩ᶜ Q) “ α ⋐ P “ α ∩ᶜ Q “ α) := subAt _ _ fun x hx => by
  have tα := tyM α
  have l2 : Pr G Ax (Im b ∊α ∊(P ∩ᶜ Q) x ⊃ᶠ Im b ∊α ∊P x ⋏ Im b ∊α ∊Q x) := by
    have o1 := ok_Im hx tα (tyM P); have o2 := ok_Im hx tα (tyM Q)
    exact Im_E hx tα (tyM _) Ea.rich ⟨o1, o2⟩ fun y hy => by5 Ea.cc [cap2 (Ax := Ax) P Q hx hy, Im_I (Ax := Ax) hx tα (tyM P) hy, Im_I (Ax := Ax) hx tα (tyM Q) hy]
  exact by5 Ea.cc [p37_1 (Ax := Ax) (P ∩ᶜ Q) α hx, l2, p37_1 (Ax := Ax) P α hx, p37_1 (Ax := Ax) Q α hx, cap1 (Ax := Ax) hx (P “ α) (Q “ α)]
/-- **∗37·212** [∗37·21·211]: (P ∩̇ Q)‘‘(α ∩ β) ⊂ P‘‘α ∩ P‘‘β ∩ Q‘‘α ∩ Q‘‘β. -/
theorem p37_212 : Pr G Ax ((P ∩ᶜ Q) “ (α ∩ᶜ β) ⋐ ((P “ α ∩ᶜ P “ β) ∩ᶜ Q “ α) ∩ᶜ Q “ β) := by
  have l1 := p37_211 (Ax := Ax) P Q (α ∩ᶜ β) -- ∗37·211
  have l2 := k22_49 (Ax := Ax) (P “ (α ∩ᶜ β)) (P “ α ∩ᶜ P “ β) (Q “ (α ∩ᶜ β)) (Q “ α ∩ᶜ Q “ β) -- uncited: ∗22·49
  have l3 := k22_44 (Ax := Ax) ((P ∩ᶜ Q) “ (α ∩ᶜ β)) (P “ (α ∩ᶜ β) ∩ᶜ Q “ (α ∩ᶜ β)) ((P “ α ∩ᶜ P “ β) ∩ᶜ (Q “ α ∩ᶜ Q “ β)) -- uncited: ∗22·44
  have l4 := k22_52 (Ax := Ax) (P “ α ∩ᶜ P “ β) (Q “ α) (Q “ β) -- uncited: ∗22·52
  have l5 := k22_55 (Ax := Ax) (((P “ α ∩ᶜ P “ β) ∩ᶜ Q “ α) ∩ᶜ Q “ β) ((P “ α ∩ᶜ P “ β) ∩ᶜ (Q “ α ∩ᶜ Q “ β)) ((P ∩ᶜ Q) “ (α ∩ᶜ β)) -- uncited: ∗22·55
  exact by5 Ea.cc [l1, p37_21 (Ax := Ax) P α β, p37_21 (Ax := Ax) Q α β, l2, l3, l4, l5] -- ∗37·21
omit E0 in
/-- **∗37·22**: P‘‘(α ∪ β) = P‘‘α ∪ P‘‘β. -/
theorem p37_22 : Pr G Ax (P “ (α ∪ᶜ β) ≐ P “ α ∪ᶜ P “ β) := klAt _ _ fun x hx => by -- ∗10·11 . ∗20·43, uncited
  have tα := tyM α; have tβ := tyM β; have tP := q_at (tyM P) hx
  have l1 := p37_1 (Ax := Ax) P (α ∪ᶜ β) hx -- ∗37·1
  have l2 : Pr G Ax (Im b ∊(α ∪ᶜ β) ∊P x ≡ᶠ .ex b ((∊α ⋏ atx x ∊P) ⋎ (∊β ⋏ atx x ∊P))) := ex_iff Ea.rich Ea.cc P0.pa.2.1 (ty_Im hx (tyM _) (tyM P)) (w := (∊α ⋏ atx x ∊P) ⋎ (∊β ⋏ atx x ∊P)) ⟨⟨tα, tP⟩, tβ, tP⟩ fun y hy => by -- ∗22·34 . ∗4·4
    have o := ok2 (tyM P) hx hy
    show Pr G Ax (rat y ∊(α ∪ᶜ β) ⋏ rat2 x y ∊P ≡ᶠ (rat y ∊α ⋏ rat2 x y ∊P) ⋎ (rat y ∊β ⋏ rat2 x y ∊P))
    have o1 : OK G (rat y ∊α) := qrat_ok hy tα; have o2 : OK G (rat y ∊β) := qrat_ok hy tβ
    exact by5 Ea.cc [cup1 (Ax := Ax) hy α β]
  have l3 : Pr G Ax (Im b ∊α ∊P x ⋎ Im b ∊β ∊P x ≡ᶠ .ex b ((∊α ⋏ atx x ∊P) ⋎ (∊β ⋏ atx x ∊P))) := n10_42 (as := A1 b) Ea.rich Ea.cc Pb.pa (ty_Im hx tα (tyM P)) (ty_Im hx tβ (tyM P)) -- ∗10·42
  exact by5 Ea.cc [l1, l2, l3, p37_1 (Ax := Ax) P α hx, p37_1 (Ax := Ax) P β hx, cup1 (Ax := Ax) hx (P “ α) (P “ β)] -- ∗37·1 . ∗22·34
omit Eb in
/-- **∗37·221**: (P ⊍ Q)‘‘α = P‘‘α ∪ Q‘‘α. "Similar proof." -/
theorem p37_221 : Pr G Ax ((P ∪ᶜ Q) “ α ≐ P “ α ∪ᶜ Q “ α) := klAt _ _ fun x hx => by
  have tα := tyM α; have tP := q_at (tyM P) hx; have tQ := q_at (tyM Q) hx
  have l1 := p37_1 (Ax := Ax) (P ∪ᶜ Q) α hx
  have l2 : Pr G Ax (Im b ∊α ∊(P ∪ᶜ Q) x ≡ᶠ .ex b ((∊α ⋏ atx x ∊P) ⋎ (∊α ⋏ atx x ∊Q))) := ex_iff Ea.rich Ea.cc P0.pa.2.1 (ty_Im hx tα (tyM _)) (w := (∊α ⋏ atx x ∊P) ⋎ (∊α ⋏ atx x ∊Q)) ⟨⟨tα, tP⟩, tα, tQ⟩ fun y hy => by
    have o : OK G (rat y ∊α) := qrat_ok hy tα
    show Pr G Ax (rat y ∊α ⋏ rat2 x y ∊(P ∪ᶜ Q) ≡ᶠ (rat y ∊α ⋏ rat2 x y ∊P) ⋎ (rat y ∊α ⋏ rat2 x y ∊Q))
    have o1 := ok2 (tyM P) hx hy; have o2 := ok2 (tyM Q) hx hy
    exact by5 Ea.cc [cup2 (Ax := Ax) P Q hx hy]
  have l3 : Pr G Ax (Im b ∊α ∊P x ⋎ Im b ∊α ∊Q x ≡ᶠ .ex b ((∊α ⋏ atx x ∊P) ⋎ (∊α ⋏ atx x ∊Q))) := n10_42 (as := A1 b) Ea.rich Ea.cc Pb.pa (ty_Im hx tα (tyM P)) (ty_Im hx tα (tyM Q))
  exact by5 Ea.cc [l1, l2, l3, p37_1 (Ax := Ax) P α hx, p37_1 (Ax := Ax) Q α hx, cup1 (Ax := Ax) hx (P “ α) (Q “ α)]
/-- **∗37·222** [∗37·22·221]: (P ⊍ Q)‘‘(α ∪ β) = P‘‘α ∪ P‘‘β ∪ Q‘‘α ∪ Q‘‘β. -/
theorem p37_222 : Pr G Ax ((P ∪ᶜ Q) “ (α ∪ᶜ β) ≐ ((P “ α ∪ᶜ P “ β) ∪ᶜ Q “ α) ∪ᶜ Q “ β) := by
  have l1 := p37_221 (Ax := Ax) P Q (α ∪ᶜ β) -- ∗37·221
  have l2 := k22_73 (Ax := Ax) (P “ (α ∪ᶜ β)) (Q “ (α ∪ᶜ β)) (P “ α ∪ᶜ P “ β) (Q “ α ∪ᶜ Q “ β) -- uncited: ∗22·73
  have l3 : Pr G Ax (P “ (α ∪ᶜ β) ∪ᶜ Q “ (α ∪ᶜ β) ≐ (P “ α ∪ᶜ P “ β) ∪ᶜ (Q “ α ∪ᶜ Q “ β)) := by5 Ea.cc [l2, p37_22 (Ax := Ax) P α β, p37_22 (Ax := Ax) Q α β] -- ∗37·22
  have l4 := k22_7 (Ax := Ax) (P “ α ∪ᶜ P “ β) (Q “ α) (Q “ β) -- uncited: ∗22·7
  exact tr l1 (tr l3 (eqSy l4)) -- ∗13·17
omit E0 Eb in
/-- **∗37·17**: R‘‘β ⊂ α .≡: y ∈ β . xRy .⊃ₓ,ᵧ. x ∈ α. -/
theorem p37_17 : Pr G Ax (R “ β ⋐ γ ≡ᶠ allN (A2 a b) (∊β ⋏ ∊R ⊃ᶠ rshift ∊γ)) := by
  have t : TY G (pushN (A2 a b) rnil) (∊β ⋏ ∊R) := ⟨q_more (tyM β) _, tyM R⟩
  have t1 : TY G (pushN (A1 a) rnil) (.ex b (∊β ⋏ ∊R)) := ⟨P0.pa.2.1, t⟩
  have l1 : Pr G Ax (R “ β ⋐ γ ≡ᶠ allN (A1 a) (.ex b (∊β ⋏ ∊R) ⊃ᶠ ∊γ)) := lnE (fc (f37_1 R β) f0) (p := ∊(R “ β) ⊃ᶠ ∊γ) ⟨tyM _, tyM γ⟩ ⟨t1, tyM γ⟩ (by tauto5) -- ∗37·1
  have l2 := ex23 (Ax := Ax) (a := a) (b := b) Ea.rich Ea.cc t (tyM γ) -- ∗10·23
  have l3 : Pr G Ax (allN (A1 a) (.all b (∊β ⋏ ∊R ⊃ᶠ rshift ∊γ)) ≡ᶠ allN (A1 a) (.ex b (∊β ⋏ ∊R) ⊃ᶠ ∊γ)) := n10_271 Ea.rich Ea.cc Pa.pa l2.1.1.1 l2.1.1.2 l2.2
  exact iff_syll Ea.cc l1 (iff_comm' Ea.cc l3)
section
variable [Px : PrA (Xs a b)] [Ex : Cal G Ax (Xs a b)] [K : Arr11 G Ax a b]
omit Eb in
/-- **∗37·18**: y ∈ β .⊃. R⃗‘y ⊂ R‘‘β. -/
theorem p37_18 {y : Nat} (hy : G y = some b) : Pr G Ax (rat y ∊β ⊃ᶠ allN (A1 a) (inRef R.hat y ⊃ᶠ ∊(R “ β))) :=
  XinC _ (ty_refV R.hat hy) (qrat_ok hy (tyM β)) fun x hx => by -- ∗10·11·21, uncited
    have o : OK G (rat y ∊β) := qrat_ok hy (tyM β)
    have l1 : Pr G Ax (rat y ∊β ⊃ᶠ (RrD R y (inAt a x) ⊃ᶠ rat x ∊(R “ β))) := by5 Ea.cc [p32_18 (Ax := Ax) R hx hy, Im_I (Ax := Ax) hx (tyM β) (tyM R) hy, p37_1 (Ax := Ax) R β hx] -- ∗32·18 . ∗37·1 (with ∗10·24)
    exact l1
end
omit Eb in
/-- ∗12·1 at R‘‘ᗡ‘R and R̆‘‘D‘R, from ∗12·1 at R‘‘β and ∗20·57. -/
theorem rd_img {p : RF} {K : Kls G (A1 b)} (h : Fa G Ax (A1 b) (∊K ≡ᶠ p)) : RdC Ax (imgK h.1.1.2 (tyM R)) :=
  ⟨red_ext (R “ K).ty (imgK h.1.1.2 (tyM R)).ty (M.red R K) (ex281 Ea.rich Ea.cc (p := ∊K ⋏ ∊R) (q := p ⋏ ∊R) (mkF (fc (all_snd (a := a) Ea.rich h) f0) (tyI ⟨q_more (tyM K) _, tyM R⟩ ⟨q_more h.1.1.2 _, tyM R⟩) (by tauto5))).2⟩
omit E0 in
/-- α = β .⊃. R‘‘α = R‘‘β, uncited wherever it is used. -/
theorem imgKls [RdC Ax α] [RdC Ax β] : Pr G Ax (α ≐ β ⊃ᶠ R “ α ≐ R “ β) := klAtC _ _ (okE α β) fun x hx => by
  have l2 : Pr G Ax (α ≐ β ⊃ᶠ (Im b ∊α ∊R x ≡ᶠ Im b ∊β ∊R x)) := Im_iffC hx (tyM α) (tyM R) Ea.rich Ea.cc (tyM β) (tyM R) (okE α β) fun y hy => by
    have o := ok2 (tyM R) hx hy
    exact by5 Ea.cc [atEq1 (Ax := Ax) α β hy]
  exact by5 Ea.cc [l2, p37_1 (Ax := Ax) R α hx, p37_1 (Ax := Ax) R β hx]
omit E0 in
/-- Lines (1) and (2) of ∗37·29: R‘‘Λ = Λ. -/
theorem l37_29 : Pr G Ax (R “ (𝚲 : Kls G (A1 b)) ≐ 𝚲) := by
  have rich := Ea.rich; have cc := Ea.cc
  have t : TY G (pushN (A2 a b) rnil) (∊(𝚲 : Kls G (A1 b)) ⋏ ∊R) := ⟨q_more (tyM _) _, tyM R⟩
  have l2 : Fa G Ax (A1 a) (∼ᶠ(.ex b (∊(𝚲 : Kls G (A1 b)) ⋏ ∊R))) := ⟨⟨P0.pa.2.1, t⟩, gen0 rich Pa.pa.1 (u := ∼ᶠ(.ex b (∊(𝚲 : Kls G (A1 b)) ⋏ ∊R))) fun x hx => by
    show Pr G Ax (∼ᶠ(.ex b (atx x ∊(𝚲 : Kls G (A1 b)) ⋏ atx x ∊R)))
    rw [show atx x ∊(𝚲 : Kls G (A1 b)) = ∊(𝚲 : Kls G (A1 b)) from fix1 (tyM _) (fun _ => rfl) rfl]
    have l1 : Pr G Ax (.ex b (∊(𝚲 : Kls G (A1 b)) ⋏ atx x ∊R) ⊃ᶠ .ex b ∊(𝚲 : Kls G (A1 b)) ⋏ .ex b (atx x ∊R)) := n10_5 (as := A1 b) rich cc Pb.pa (tyM _) (q_at (tyM R) hx) -- (1): ∗10·5
    have l1' : Pr G Ax (∼ᶠ(.ex b ∊(𝚲 : Kls G (A1 b)))) := p24_53 (G := G) (Ax := Ax) (as := A1 b) -- ∗24·53
    exact by5 cc [l1, l1']⟩ -- (1) . Transp
  have l3 : Pr G Ax (∼ᶠ(∃!ᶜ (R “ (𝚲 : Kls G (A1 b))))) := by -- ∗37·1; ∗10·252, uncited, for "∼∃!"
    have m : Pr G Ax (allN (A1 a) (∼ᶠ∊(R “ (𝚲 : Kls G (A1 b))))) := lnA (fc (f37_1 R 𝚲) (fc l2 f0)) (q := ∼ᶠ∊(R “ (𝚲 : Kls G (A1 b)))) (tyM (R “ (𝚲 : Kls G (A1 b)))) (by tauto5)
    exact iff_mp' cc m (n10_252 (as := A1 a) rich cc Pa.pa (tyM _))
  exact by_iff cc l3 (p24_51 (R “ (𝚲 : Kls G (A1 b)))) -- (2): ∗24·51
end Pt

/-! ## 2. R̆‘‘α, and D‘R and ᗡ‘R as R‘‘ᗡ‘R and R̆‘‘D‘R: ∗37·105, ·16, ·171, ·181, ·25 to ·29 -/

/-- (∃x) . px . r(x,y), y being a name. -/
def Jm (a : RTy) (p r : RF) (y : Nat) : RF := .ex a (p ⋏ rat y r)
/-- R‘‘ᗡ‘R and R̆‘‘D‘R, by ∗37·01, the description with the smallest scope. -/
abbrev imI (Ax : RF → Prop) [PrA (A2 a b)] [PrA (A2 b a)] [Cal G Ax (A2 a b)] [PrA (A1 b)] (R : Rl G a b) : Kls G (A1 a) := imgK (ty_xIn (ty_dV (mI (Ax := Ax)) R)) (tyM R)
abbrev imD (Ax : RF → Prop) [PrA (A2 a b)] [PrA (A2 b a)] [Cal G Ax (A2 a b)] [PrA (A1 a)] (R : Rl G a b) : Kls G (A1 b) := imgK (ty_xIn (ty_dV (mD (Ax := Ax)) R)) (tyM R.cnv)

section Cv
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [M : Img11 G Ax a b] [M' : Img11 G Ax b a] [C : Conv11 G Ax a b] [Y0 : PrA (Zs a a b)] [Z0 : PrA (Zs b a b)] [F0 : Cal G Ax (Zs a a b)] [H0 : Cal G Ax (Zs b a b)]
  [w0 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k0 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w0' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k0' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))] (R : Rl G a b) (α γ : Kls G (A1 a)) (β δ : Kls G (A1 b)) [r : RdC Ax R]
section
variable {p q : RF} {x y : Nat} (hx : G x = some a) (hy : G y = some b)
include hy
omit P0 P1 Pa Pb Y0 Z0 in
theorem ty_Jm {s : RF} (hp : TY G (rpush a rnil) p) (hs : TY G (pushN (A2 a b) rnil) s) : TY G (rpush a rnil) (p ⋏ rat y s) := ⟨hp, qtyped_apply (open_maps hy) hs⟩
omit Pb Y0 Z0 in
omit E0 Eb M M' F0 H0 w0 k0 w0' k0' r in
/-- (∃x) . px . yR̆x .≡. (∃x) . px . xRy: ∗31·11, with ∗10·11·281. -/
theorem Im_cnv (hp : TY G (rpush a rnil) p) : Pr G Ax (Im a p ∊R.cnv y ≡ᶠ Jm a p ∊R y) := ex_iff Ea.rich Ea.cc P0.pa.1 (ty_Im hy hp (tyM R.cnv)) (ty_Jm hy hp (tyM R)) fun x hx => by
  have o : OK G (rat x p) := qrat_ok hx hp
  show Pr G Ax (rat x p ⋏ rat2 y x ∊R.cnv ≡ᶠ rat x p ⋏ rat x (rat y ∊R))
  rw [open_swap]
  exact by5 Ea.cc [p31_11 (Ax := Ax) R hy hx]
omit Y0 Z0 in
omit E0 M F0 H0 w0 k0 w0' k0' r in
/-- **∗37·105** [∗37·1 . ∗31·11]: x ∈ R̆‘‘β .≡. (∃y) . y ∈ β . yRx, here with α, y and x. -/
theorem p37_105 : Pr G Ax (rat y ∊(R.cnv “ α) ≡ᶠ Jm a ∊α ∊R y) := iff_syll Ea.cc (p37_1 R.cnv α hy) (Im_cnv R hy (tyM α))
omit Pb E0 E1 Eb M M' C Y0 Z0 F0 H0 w0 k0 w0' k0' r in
/-- ∗10·281 for y ∈ β at a description that is β, by ∗20·57. -/
theorem Im_mem {u : RF} {K : Kls G (A1 a)} (I : Is Ax u K) : Pr G Ax (Im a (xIn a u) ∊R.cnv y ≡ᶠ Im a ∊K ∊R.cnv y) := Im_iff hy I.tyx (tyM R.cnv) Ea.rich Ea.cc (tyM K) (tyM R.cnv) fun x hx => by
  have o := ok2 (tyM R.cnv) hy hx
  have m : Pr G Ax (rat x (xIn a u) ≡ᶠ rat x ∊K) := I.mem.at1 hx
  exact by5 Ea.cc [m]
end
omit Y0 Z0 in
omit E0 M F0 H0 w0 k0 w0' k0' r in
/-- ∗37·105 for every x. -/
theorem f37_105 : Fa G Ax (A1 b) (∊(R.cnv “ α) ≡ᶠ .ex a (∊α ⋏ R.cv)) :=
  have t : TY G (rpush b rnil) (.ex a (∊α ⋏ R.cv)) := ⟨P0.pa.1, q_more (tyM α) _, q_swap (tyM R)⟩
  ⟨tyI (tyM _) t, gen0 Eb.rich Pb.pa.1 (u := ∊(R.cnv “ α) ≡ᶠ .ex a (∊α ⋏ R.cv)) fun y hy => by
    show Pr G Ax (rat y ∊(R.cnv “ α) ≡ᶠ .ex a (atx y ∊α ⋏ atx y (exch ∊R)))
    rw [show atx y (exch ∊R) = rat y ∊R from exch_at (a := a) ∊R y, show atx y ∊α = ∊α from fix1 (tyM α) (fun _ => rfl) rfl]
    exact p37_105 R α hy⟩
omit Y0 Z0 in
omit E0 M F0 H0 w0 k0 w0' k0' r in
/-- **∗37·171**: R̆‘‘α ⊂ β .≡: x ∈ α . xRy .⊃ₓ,ᵧ. y ∈ β. -/
theorem p37_171 : Pr G Ax (R.cnv “ α ⋐ β ≡ᶠ allN (A2 a b) (rshift ∊α ⋏ ∊R ⊃ᶠ ∊β)) := by
  have t : TY G (pushN (A2 b a) rnil) (∊α ⋏ R.cv) := ⟨q_more (tyM α) _, q_swap (tyM R)⟩
  have t1 : TY G (pushN (A1 b) rnil) (.ex a (∊α ⋏ R.cv)) := ⟨P0.pa.1, t⟩
  have l1 : Pr G Ax (R.cnv “ α ⋐ β ≡ᶠ allN (A1 b) (.ex a (∊α ⋏ R.cv) ⊃ᶠ ∊β)) := lnE (fc (f37_105 R α) f0) (p := ∊(R.cnv “ α) ⊃ᶠ ∊β) ⟨tyM _, tyM β⟩ ⟨t1, tyM β⟩ (by tauto5) -- ∗37·105
  have l2 := ex23 (Ax := Ax) (a := b) (b := a) Ea.rich Ea.cc t (tyM β) -- ∗10·23
  have l3 : Pr G Ax (allN (A1 b) (.all a (∊α ⋏ R.cv ⊃ᶠ rshift ∊β)) ≡ᶠ allN (A1 b) (.ex a (∊α ⋏ R.cv) ⊃ᶠ ∊β)) := n10_271 Ea.rich Ea.cc Pb.pa l2.1.1.1 l2.1.1.2 l2.2
  have l4 : Pr G Ax (allN (A2 b a) (∊α ⋏ R.cv ⊃ᶠ rshift ∊β) ≡ᶠ allN (A2 a b) (exch (∊α ⋏ R.cv ⊃ᶠ rshift ∊β))) := c11_2 (a := b) (b := a) (p := ∊α ⋏ R.cv ⊃ᶠ rshift ∊β) ⟨t, q_shift (tyM β) a⟩ -- uncited: ∗11·2
  rw [show exch (∊α ⋏ R.cv ⊃ᶠ rshift ∊β) = (exch ∊α ⋏ exch (exch ∊R) ⊃ᶠ exch (rshift ∊β)) from rfl, exch2, exch_sh (tyM β), exch_one (tyM α)] at l4
  exact iff_syll Ea.cc l1 (iff_syll Ea.cc (iff_comm' Ea.cc l3) l4)
section
variable [Y1 : PrA (Zs b b a)] [F1 : Cal G Ax (Zs b b a)] [w1 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := a))]
omit M Y0 F0 w0 k0 in
/-- **∗37·16** [∗37·15 R̆/R . ∗33·2]: R̆‘‘α ⊂ ᗡ‘R. -/
theorem p37_16 : Pr G Ax (allN (A1 b) (∊(R.cnv “ α) ⊃ᶠ xIn b (uI Ax R))) := by
  have l1 := p37_15 (Ax := Ax) R.cnv α -- ∗37·15, R̆/R
  have l2 := (iI (Ax := Ax) R).toF2 (iD (Ax := Ax) R.cnv) (p33_2 R) -- ∗33·2
  have l1 : Fa G Ax (A1 b) (∊(R.cnv “ α) ⊃ᶠ xIn b (uD Ax R.cnv)) := ⟨⟨tyM _, (iD (Ax := Ax) R.cnv).tyx⟩, l1⟩
  exact lnA (fc l1 (fc l2 f0)) (q := ∊(R.cnv “ α) ⊃ᶠ xIn b (uI Ax R)) ⟨tyM _, (iI (Ax := Ax) R).tyx⟩ (by tauto5)
end
section
variable [Pz : PrA (Xs b a)] [Ez : Cal G Ax (Xs b a)] [K : Arr11 G Ax b a]
omit Y0 Z0 in
omit E0 M F0 H0 w0 k0 w0' k0' r in
/-- **∗37·181**: x ∈ α .⊃. R⃖‘x ⊂ R̆‘‘α. "Proof as in ∗37·18." -/
theorem p37_181 {x : Nat} (hx : G x = some a) : Pr G Ax (rat x ∊α ⊃ᶠ allN (A1 b) (inRef R.cnv x ⊃ᶠ ∊(R.cnv “ α))) :=
  XinC _ (ty_refV R.cnv hx) (qrat_ok hx (tyM α)) fun y hy => by
    have o : OK G (rat x ∊α) := qrat_ok hx (tyM α)
    have e : Pr G Ax (rat x ∊α ⋏ rat2 x y ∊R ⊃ᶠ Jm a ∊α ∊R y) := by
      have i := QTrace.exI (Ax := Ax) hx (ty_Jm hy (tyM α) (tyM R)) P0.pa.1
      have i : Pr G Ax (rat x ∊α ⋏ rat x (rat y ∊R) ⊃ᶠ Jm a ∊α ∊R y) := i
      rwa [open_swap] at i
    have l1 : Pr G Ax (rat x ∊α ⊃ᶠ (RlD R x (inAt b y) ⊃ᶠ rat y ∊(R.cnv “ α))) := by5 Ea.cc [p32_181 (Ax := Ax) R hx hy, e, p37_105 (Ax := Ax) R α hy] -- ∗32·181 . ∗37·105
    exact l1
end
/-! ### ∗37·25 to ·29 -/
instance rdImI : RdC Ax (imI Ax R) := rd_img R (K := (mI (Ax := Ax)).K R) (p := xIn b (uI Ax R)) (mkF (fc (iI (Ax := Ax) R).mem f0) (tyI (tyM _) (iI (Ax := Ax) R).tyx) (by tauto5))
instance rdImD : RdC Ax (imD Ax R) := rd_img R.cnv (K := (mD (Ax := Ax)).K R) (p := xIn a (uD Ax R)) (mkF (fc (iD (Ax := Ax) R).mem f0) (tyI (tyM _) (iD (Ax := Ax) R).tyx) (by tauto5))
omit E1 M' C Y0 F0 w0 k0 in
theorem imI_at {x : Nat} (hx : G x = some a) : Pr G Ax (rat x ∊(imI Ax R) ≡ᶠ Im b (xIn b (uI Ax R)) ∊R x) := imgK_at hx (ty_xIn (ty_dV (mI (Ax := Ax)) R)) (tyM R)
omit M Z0 H0 w0' k0' in
theorem imD_at {y : Nat} (hy : G y = some b) : Pr G Ax (rat y ∊(imD Ax R) ≡ᶠ Im a (xIn a (uD Ax R)) ∊R.cnv y) := imgK_at hy (ty_xIn (ty_dV (mD (Ax := Ax)) R)) (tyM R.cnv)
/-- **∗37·25**: D‘R = R‘‘ᗡ‘R . ᗡ‘R = R̆‘‘D‘R. -/
theorem p37_25 : Pr G Ax (DoD (mD (Ax := Ax)) R (isK (imI Ax R)) ⋏ DoD (mI (Ax := Ax)) R (isK (imD Ax R))) := by
  have I := iD (Ax := Ax) R; have J := iI (Ax := Ax) R; have tR := tyM R
  refine s_and Ea.cc (I.ofF (xinAll I.ty (tyM _) fun x hx => ?_)) (J.ofF (xinAll J.ty (tyM _) fun y hy => ?_)) -- ∗10·11 . ∗20·43, uncited
  · have l2 : Pr G Ax (.ex b (R.xat x) ≡ᶠ Im b (xIn b (uI Ax R)) ∊R x) := ex_iff Ea.rich Ea.cc P0.pa.2.1 (ty_xat R hx) (ty_Im hx J.tyx tR) fun y hy => by -- ∗33·14 . ∗4·71
      show Pr G Ax (rat2 x y ∊R ≡ᶠ rat y (xIn b (uI Ax R)) ⋏ rat2 x y ∊R)
      rw [open_xIn J.ty]
      have m : Pr G Ax (rat2 x y ∊R ≡ᶠ DoD (mI (Ax := Ax)) R (inAt b y) ⋏ rat2 x y ∊R) := by5 Ea.cc [p33_14 (Ax := Ax) R hx hy]
      exact m
    have l3 : Pr G Ax (DoD (mD (Ax := Ax)) R (inAt a x) ≡ᶠ rat x ∊(imI Ax R)) := by5 Ea.cc [p33_13 (Ax := Ax) R hx, l2, imI_at (Ax := Ax) R hx] -- (1): ∗33·13 . ∗37·1
    exact l3
  · have l2 : Pr G Ax (.ex a (R.yat y) ≡ᶠ Jm a (xIn a (uD Ax R)) ∊R y) := ex_iff Ea.rich Ea.cc P0.pa.1 (ty_yat R hy) (ty_Jm hy I.tyx tR) fun x hx => by
      show Pr G Ax (rat x (rat y ∊R) ≡ᶠ rat x (xIn a (uD Ax R)) ⋏ rat x (rat y ∊R))
      rw [open_xIn I.ty, open_swap]
      have m : Pr G Ax (rat2 x y ∊R ≡ᶠ DoD (mD (Ax := Ax)) R (inAt a x) ⋏ rat2 x y ∊R) := by5 Ea.cc [p33_14 (Ax := Ax) R hx hy]
      exact m
    have l3 : Pr G Ax (DoD (mI (Ax := Ax)) R (inAt b y) ≡ᶠ rat y ∊(imD Ax R)) := by5 Ea.cc [p33_131 (Ax := Ax) R hy, l2, Im_cnv (Ax := Ax) R hy I.tyx, imD_at (Ax := Ax) R hy] -- (2): ∗33·131 . ∗37·105
    exact l3
omit E1 M' C in
/-- **∗37·26**: R‘‘β = R‘‘(β ∩ ᗡ‘R). -/
theorem p37_26 : Pr G Ax (R “ β ≐ R “ aI Ax β R) := klAt _ _ fun x hx => by
  have l2 : Pr G Ax (Im b ∊β ∊R x ≡ᶠ Im b ∊(aI Ax β R) ∊R x) := Im_iff hx (tyM β) (tyM R) Ea.rich Ea.cc (tyM _) (tyM R) fun y hy => -- ∗33·14 . ∗4·71 . ∗22·33
    by5 Ea.cc [p33_14 (Ax := Ax) R hx hy, aAt (iI (Ax := Ax) R) β hy]
  exact by5 Ea.cc [p37_1 (Ax := Ax) R β hx, l2, p37_1 (Ax := Ax) R (aI Ax β R) hx] -- ∗37·1
omit E1 M' C in
/-- **∗37·262** [∗37·26]: α ∩ ᗡ‘R = β ∩ ᗡ‘R .⊃. R‘‘α = R‘‘β. -/
theorem p37_262 : Pr G Ax (aI Ax β R ≐ aI Ax δ R ⊃ᶠ R “ β ≐ R “ δ) := by
  haveI := (iI (Ax := Ax) R).redR β; haveI := (iI (Ax := Ax) R).redR δ
  have l1 := imgKls (Ax := Ax) R (aI Ax β R) (aI Ax δ R)
  exact by5 Ea.cc [l1, p37_26 (Ax := Ax) R β, p37_26 (Ax := Ax) R δ, eqTurn (Ax := Ax) (R “ δ) (R “ aI Ax δ R), eqJoin (Ax := Ax) (R “ β) (R “ aI Ax β R) (R “ aI Ax δ R), eqJoin (Ax := Ax) (R “ β) (R “ aI Ax δ R) (R “ δ)] -- uncited: ∗20·21·22
/-- **∗37·27** [∗22·621 . ∗37·25·26]: ᗡ‘R ⊂ β .⊃. D‘R = R‘‘β. -/
theorem p37_27 [RdC Ax β] : Pr G Ax (allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β) ⊃ᶠ DoD (mD (Ax := Ax)) R (isK (R “ β))) := by
  have I := iD (Ax := Ax) R; have J := iI (Ax := Ax) R; have tR := tyM R
  have oC : OK G (allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β)) := okIs R β
  refine I.ofAtC (R “ β) oC fun x hx => ?_ -- ∗10·11·21 . ∗20·43, uncited
  have l2 : Pr G Ax (allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β) ⊃ᶠ (Im b (xIn b (uI Ax R)) ∊R x ≡ᶠ Im b ∊(aI Ax β R) ∊R x)) := Im_iffC hx J.tyx tR Ea.rich Ea.cc (tyM _) tR oC fun y hy => by -- ∗22·621: ᗡ‘R = β ∩ ᗡ‘R; uncited: ∗22·51
    have o := ok2 tR hx hy
    rw [open_xIn J.ty]
    have m0 : Pr G Ax (allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β) ⊃ᶠ (rat y ∊(aI Ax β R) ≡ᶠ DoD (mI (Ax := Ax)) R (inAt b y))) := J.at621 β hy
    have m : Pr G Ax (allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β) ⊃ᶠ (DoD (mI (Ax := Ax)) R (inAt b y) ⋏ rat2 x y ∊R ≡ᶠ rat y ∊(aI Ax β R) ⋏ rat2 x y ∊R)) := by5 Ea.cc [m0]
    exact m
  have l3 := p37_26 (Ax := Ax) R β; have l4 := atEq1 (Ax := Ax) (R “ β) (R “ aI Ax β R) hx -- ∗37·26
  have l5 : Pr G Ax (DoD (mD (Ax := Ax)) R (inAt a x) ≡ᶠ rat x ∊(imI Ax R)) := .mp (by_and1 Ea.cc (p37_25 (Ax := Ax) R)) (I.atE (imI Ax R) hx) -- ∗37·25
  have l6 : Pr G Ax (allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β) ⊃ᶠ (DoD (mD (Ax := Ax)) R (inAt a x) ≡ᶠ rat x ∊(R “ β))) := by5 Ea.cc [l5, imI_at (Ax := Ax) R hx, l2, p37_1 (Ax := Ax) R (aI Ax β R) hx, l3, l4]
  exact l6
omit Y0 Z0 in
omit E0 F0 H0 w0 k0 w0' k0' in
/-- **∗37·264**: ∃! α ∩ R‘‘β .≡. (∃x,y) . x ∈ α . y ∈ β . xRy .≡. ∃! β ∩ R̆‘‘α. -/
theorem p37_264 : Pr G Ax ((∃!ᶜ (α ∩ᶜ R “ β) ≡ᶠ .ex a (.ex b (rshift ∊α ⋏ ∊β ⋏ ∊R))) ⋏ (.ex a (.ex b (rshift ∊α ⋏ ∊β ⋏ ∊R)) ≡ᶠ ∃!ᶜ (β ∩ᶜ R.cnv “ α))) := by
  have rich := Ea.rich; have cc := Ea.cc; have pa := P0.pa.1; have pb := P0.pa.2.1
  have tα := tyM α; have tβ := tyM β; have tR := tyM R
  have t : TY G (pushN (A2 a b) rnil) (∊β ⋏ ∊R) := ⟨q_more tβ _, tR⟩
  have t1 : TY G (rpush a rnil) (.ex b (∊β ⋏ ∊R)) := ⟨pb, t⟩
  have tc : TY G (pushN (A2 b a) rnil) R.cv := q_swap tR
  have l1 : Pr G Ax (∃!ᶜ (α ∩ᶜ R “ β) ≡ᶠ .ex a (∊α ⋏ .ex b (∊β ⋏ ∊R))) := n10_281 (as := A1 a) rich cc Pa.pa (tyM _) (q := ∊α ⋏ .ex b (∊β ⋏ ∊R)) ⟨tα, t1⟩ (lnA (fc (fcap α (R “ β)) (fc (f37_1 R β) f0)) (tyI (as := A1 a) (tyM _) ⟨tα, t1⟩) (by tauto5)) -- (1): ∗22·33 . ∗37·1
  have l2 : Pr G Ax (.ex a (.ex b (rshift ∊α ⋏ ∊β ⋏ ∊R)) ≡ᶠ .ex a (∊α ⋏ .ex b (∊β ⋏ ∊R))) := n11_55 rich cc tα t -- (2): ∗11·55
  have l3 : Pr G Ax (.ex a (∊α ⋏ .ex b (∊β ⋏ ∊R)) ≡ᶠ .ex a (.ex b (∊β ⋏ ∊R) ⋏ ∊α)) := n10_281 (as := A1 a) rich cc Pa.pa (p := ∊α ⋏ .ex b (∊β ⋏ ∊R)) ⟨tα, t1⟩ (q := .ex b (∊β ⋏ ∊R) ⋏ ∊α) ⟨t1, tα⟩ (lnA f0 (tyI (as := A1 a) (p := ∊α ⋏ .ex b (∊β ⋏ ∊R)) (q := .ex b (∊β ⋏ ∊R) ⋏ ∊α) ⟨tα, t1⟩ ⟨t1, tα⟩) (by tauto5)) -- ∗4·3
  have l4 : Pr G Ax (.ex a (.ex b (∊β ⋏ ∊R) ⋏ ∊α) ≡ᶠ .ex b (∊β ⋏ .ex a (R.cv ⋏ ∊α))) := by -- (1) . ∗11·6
    have k := n11_6 (Ax := Ax) (b := b) (c := a) rich cc tβ tc tα
    rwa [lift_one tβ, show exch R.cv = ∊R from exch2 _] at k
  have ta : TY G (pushN (A2 b a) rnil) (∊α) := q_more tα _
  have t5 : TY G (pushN (A1 b) rnil) (∊β ⋏ .ex a (R.cv ⋏ ∊α)) := ⟨tβ, pa, tc, ta⟩
  have l5a : Fa G Ax (A1 b) (.ex a (R.cv ⋏ ∊α) ≡ᶠ .ex a (∊α ⋏ R.cv)) := ex281 rich cc (mkF f0 (tyI (as := A2 b a) (p := R.cv ⋏ ∊α) (q := ∊α ⋏ R.cv) ⟨tc, ta⟩ ⟨ta, tc⟩) (by tauto5)) -- ∗4·3
  have l5 : Pr G Ax (.ex b (∊β ⋏ .ex a (R.cv ⋏ ∊α)) ≡ᶠ ∃!ᶜ (β ∩ᶜ R.cnv “ α)) := n10_281 (as := A1 b) rich cc Pb.pa t5 (tyM _) (lnA (fc (fcap β (R.cnv “ α)) (fc (f37_105 R α) (fc l5a f0))) (tyI (as := A1 b) t5 (tyM _)) (by tauto5)) -- (3): ∗37·105 . ∗22·33
  exact by5 cc [l1, l2, l3, l4, l5] -- (2) . (3)
omit E0 E1 in
omit Y0 Z0 F0 H0 w0 k0 w0' k0' in
/-- **∗37·29**: R‘‘Λ = Λ . R̆‘‘Λ = Λ. -/
theorem p37_29 : Pr G Ax (R “ (𝚲 : Kls G (A1 b)) ≐ 𝚲 ⋏ R.cnv “ (𝚲 : Kls G (A1 a)) ≐ 𝚲) := s_and Ea.cc (l37_29 R) (l37_29 (Ax := Ax) R.cnv) -- (2) . (3), R̆/R
section
variable [Y1 : PrA (Zs b b a)] [F1 : Cal G Ax (Zs b b a)] [w1 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [C' : Conv11 G Ax b a]
  [Y2 : PrA (Zs a b a)] [F2 : Cal G Ax (Zs a b a)] [w2 : D11 (mI (G := G) (Ax := Ax) (a := b) (b := a))] [k2 : D1 (mI (G := G) (Ax := Ax) (a := b) (b := a))]
omit M Z0 H0 w0' k0' C' in
/-- **∗37·261** [∗37·26 . ∗33·21]: R̆‘‘β = R̆‘‘(β ∩ D‘R). -/
theorem p37_261 : Pr G Ax (R.cnv “ α ≐ R.cnv “ aD Ax α R) := by
  haveI := (iD (Ax := Ax) R).redR α; haveI := (iI (Ax := Ax) R.cnv).redR α
  have l1 : Pr G Ax (R.cnv “ α ≐ R.cnv “ aI Ax α R.cnv) := p37_26 (Ax := Ax) R.cnv α -- ∗37·26, R̆/R
  have l2 := (iD (Ax := Ax) R).toF2 (iI (Ax := Ax) R.cnv) (p33_21 R) -- ∗33·21
  have l3 : Pr G Ax (aI Ax α R.cnv ≐ aD Ax α R) := ofEqF1 _ _ (mkF (fc l2 (fc ((iD (Ax := Ax) R).capDs33 α) (fc ((iI (Ax := Ax) R.cnv).capDs33 α) f0))) (tyI (as := A1 a) (tyM _) (tyM _)) (by tauto5)) -- uncited: ∗22·481
  exact tr l1 (.mp l3 (imgKls (Ax := Ax) R.cnv (aI Ax α R.cnv) (aD Ax α R)))
omit M Z0 H0 w0' k0' C' in
/-- **∗37·263** [∗37·261]: α ∩ D‘R = β ∩ D‘R .⊃. R̆‘‘α = R̆‘‘β. -/
theorem p37_263 : Pr G Ax (aD Ax α R ≐ aD Ax γ R ⊃ᶠ R.cnv “ α ≐ R.cnv “ γ) := by
  haveI := (iD (Ax := Ax) R).redR α; haveI := (iD (Ax := Ax) R).redR γ
  have l1 := imgKls (Ax := Ax) R.cnv (aD Ax α R) (aD Ax γ R)
  exact by5 Ea.cc [l1, p37_261 (Ax := Ax) R α, p37_261 (Ax := Ax) R γ, eqTurn (Ax := Ax) (R.cnv “ γ) (R.cnv “ aD Ax γ R), eqJoin (Ax := Ax) (R.cnv “ α) (R.cnv “ aD Ax α R) (R.cnv “ aD Ax γ R), eqJoin (Ax := Ax) (R.cnv “ α) (R.cnv “ aD Ax γ R) (R.cnv “ γ)] -- uncited: ∗20·21·22
omit C' in
/-- **∗37·271** [∗22·621 . ∗37·25·261]: D‘R ⊂ α .⊃. ᗡ‘R = R̆‘‘α. -/
theorem p37_271 [RdC Ax α] : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α) ⊃ᶠ DoD (mI (Ax := Ax)) R (isK (R.cnv “ α))) := by
  have I := iI (Ax := Ax) R; have J := iD (Ax := Ax) R; have tR := tyM R.cnv
  have oC : OK G (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α)) := okDs α R
  refine I.ofAtC (R.cnv “ α) oC fun y hy => ?_
  have l2 : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α) ⊃ᶠ (Im a (xIn a (uD Ax R)) ∊R.cnv y ≡ᶠ Im a ∊(aD Ax α R) ∊R.cnv y)) := Im_iffC hy J.tyx tR Ea.rich Ea.cc (tyM _) tR oC fun x hx => by -- ∗22·621; uncited: ∗22·51
    have o := ok2 tR hy hx
    rw [open_xIn J.ty]
    have m0 : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α) ⊃ᶠ (rat x ∊(aD Ax α R) ≡ᶠ DoD (mD (Ax := Ax)) R (inAt a x))) := J.at621 α hx
    have m : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α) ⊃ᶠ (DoD (mD (Ax := Ax)) R (inAt a x) ⋏ rat2 y x ∊R.cnv ≡ᶠ rat x ∊(aD Ax α R) ⋏ rat2 y x ∊R.cnv)) := by5 Ea.cc [m0]
    exact m
  have l3 := p37_261 (Ax := Ax) R α; have l4 := atEq1 (Ax := Ax) (R.cnv “ α) (R.cnv “ aD Ax α R) hy -- ∗37·261
  have l5 : Pr G Ax (DoD (mI (Ax := Ax)) R (inAt b y) ≡ᶠ rat y ∊(imD Ax R)) := .mp (by_and2 Ea.cc (p37_25 (Ax := Ax) R)) (I.atE (imD Ax R) hy) -- ∗37·25
  have l6 : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α) ⊃ᶠ (DoD (mI (Ax := Ax)) R (inAt b y) ≡ᶠ rat y ∊(R.cnv “ α))) := by5 Ea.cc [l5, imD_at (Ax := Ax) R hy, l2, p37_1 (Ax := Ax) R.cnv (aD Ax α R) hy, l3, l4]
  exact l6
omit P0 Pb E0 E1 in
/-- ∗24·11 at a description: (ια)(uα) ⊂ V. -/
theorem le_uni {u : RF} {q : Kls G (A1 a)} (I : Is Ax u q) : Pr G Ax (allN (A1 a) (xIn a u ⊃ᶠ ∊(𝐕 : Kls G (A1 a)))) := by
  have l1 : Fa G Ax (A1 a) (∊q ⊃ᶠ ∊(𝐕 : Kls G (A1 a))) := ⟨⟨tyM q, tyM _⟩, p24_11_3 q⟩
  exact lnA (fc l1 (fc I.mem f0)) (q := xIn a u ⊃ᶠ ∊(𝐕 : Kls G (A1 a))) ⟨I.tyx, tyM _⟩ (by tauto5)
omit C' in
/-- **∗37·28** [∗37·27·271 . ∗24·11]: R‘‘V = D‘R . R̆‘‘V = ᗡ‘R. -/
theorem p37_28 : Pr G Ax (DoD (mD (Ax := Ax)) R (kIs (R “ (𝐕 : Kls G (A1 b)))) ⋏ DoD (mI (Ax := Ax)) R (kIs (R.cnv “ (𝐕 : Kls G (A1 a))))) := by
  have l1 := QTrace.mp (le_uni (iI (Ax := Ax) R)) (p37_27 (Ax := Ax) R 𝐕) -- ∗24·11 . ∗37·27
  have l2 := QTrace.mp (le_uni (iD (Ax := Ax) R)) (p37_271 (Ax := Ax) R 𝐕) -- ∗24·11 . ∗37·271
  exact s_and Ea.cc (iff_mp' Ea.cc l1 ((iD (Ax := Ax) R).turn _)) (iff_mp' Ea.cc l2 ((iI (Ax := Ax) R).turn _)) -- uncited: ∗20·59
end
end Cv

/-! ### ∗37·265: C‘R, so R is between terms of one type -/
section Fd
variable [P0 : PrA (A2 a a)] [Pa : PrA (A1 a)] [E0 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [M : Img11 G Ax a a] [C : Conv11 G Ax a a] [Y0 : PrA (Zs a a a)] [F0 : Cal G Ax (Zs a a a)]
  [w0 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [k0 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [w0' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := a))] [k0' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := a))] [w3 : D11 (mC (G := G) (Ax := Ax) (a := a))] [k3 : D1 (mC (G := G) (Ax := Ax) (a := a))] (R : Rl G a a) (α : Kls G (A1 a)) [r : RdC Ax R]
omit C in
/-- Line (1) of ∗37·265: R‘‘α = R‘‘(α ∩ C‘R). -/
theorem l37_265 : Pr G Ax (R “ α ≐ R “ aC Ax α R) := by
  haveI := (iI (Ax := Ax) R).redR α; haveI := (iI (Ax := Ax) R).redR (aC Ax α R)
  have I := iI (Ax := Ax) R; have J := iC (Ax := Ax) R
  have l0 : Fa G Ax (A1 a) (xIn a (uI Ax R) ⊃ᶠ xIn a (uC Ax R)) := ⟨⟨I.tyx, J.tyx⟩, by_and2 Ea.cc (p33_161 (Ax := Ax) R)⟩ -- ∗33·161
  have l1 : Fa G Ax (A1 a) (xIn a (uI Ax R) ≡ᶠ xIn a (uC Ax R) ⋏ xIn a (uI Ax R)) := mkF (fc l0 f0) (tyI (as := A1 a) (q := xIn a (uC Ax R) ⋏ xIn a (uI Ax R)) I.tyx ⟨J.tyx, I.tyx⟩) (by tauto5) -- ∗22·621
  have l2 : Pr G Ax (aI Ax α R ≐ aI Ax (aC Ax α R) R) := ofEqF1 _ _ (mkF (fc l1 (fc (I.capDs33 α) (fc (I.capDs33 (aC Ax α R)) (fc (J.capDs33 α) f0)))) (tyI (as := A1 a) (tyM _) (tyM _)) (by tauto5)) -- ∗22·481; uncited: ∗22·51·52
  exact .mp l2 (p37_262 (Ax := Ax) R α (aC Ax α R)) -- ∗37·262
/-- **∗37·265**: R‘‘α = R‘‘(α ∩ C‘R) . R̆‘‘α = R̆‘‘(α ∩ C‘R). -/
theorem p37_265 : Pr G Ax (R “ α ≐ R “ aC Ax α R ⋏ R.cnv “ α ≐ R.cnv “ aC Ax α R) := by
  haveI := (iC (Ax := Ax) R).redR α; haveI := (iC (Ax := Ax) R.cnv).redR α
  have l1 : Pr G Ax (R.cnv “ α ≐ R.cnv “ aC Ax α R.cnv) := l37_265 (Ax := Ax) R.cnv α -- (1), R̆/R
  have l2 := (iC (Ax := Ax) R).toF2 (iC (Ax := Ax) R.cnv) (p33_22 R) -- ∗33·22
  have l3 : Pr G Ax (aC Ax α R.cnv ≐ aC Ax α R) := ofEqF1 _ _ (mkF (fc l2 (fc ((iC (Ax := Ax) R).capDs33 α) (fc ((iC (Ax := Ax) R.cnv).capDs33 α) f0))) (tyI (as := A1 a) (tyM _) (tyM _)) (by tauto5)) -- uncited: ∗22·481
  exact s_and Ea.cc (l37_265 (Ax := Ax) R α) (tr l1 (.mp l3 (imgKls (Ax := Ax) R.cnv (aC Ax α R.cnv) (aC Ax α R))))
end Fd

/-! ## 3. The relative product: ∗37·3 to ·302, ·32 to ·33, ·36, ·38, ·39 -/
section Dp
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [Q0 : PrA (A2 b a)] [Q1 : PrA (A2 c b)] [Q2 : PrA (A2 c a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Pc : PrA (A1 c)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b c)] [E2 : Cal G Ax (A2 a c)] [E1' : Cal G Ax (A2 c b)] [E2' : Cal G Ax (A2 c a)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Ec : Cal G Ax (A1 c)]
  [M0 : Img11 G Ax a b] [M1 : Img11 G Ax b c] [M2 : Img11 G Ax a c] [W : Prod11 G Ax a b c] (P : Rl G a b) (Q : Rl G b c) (R : Rl G a c) (γ : Kls G (A1 c)) [r : RdC Ax P] [s : RdC Ax Q] [t : RdC Ax R]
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
end Dp
end M3
