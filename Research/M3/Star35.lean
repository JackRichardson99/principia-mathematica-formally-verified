import Research.M3.Star35Kit
/-
∗35, relations with limited domains and converse domains (pp. 278–290), in printed order within each section.
Experimental, AI-drafted, provisional. Codex's review of 30 December 2026 read this file and the records of ∗35, without running Lean; nothing here is independently verified. No existing file is changed.

`CONCORDANCE.csv` in `handover/star35` has the printed lines one by one. What the print leaves out is marked "uncited".

  `α ↿ R`   **∗35·01**: α↿R = x̂ŷ(x ∈ α . xRy)     `R ↾ β`   **∗35·02**: R↾β = x̂ŷ(xRy . y ∈ β)     `bim α R β`  **∗35·03**: α↿R↾β = x̂ŷ(x ∈ α . xRy . y ∈ β)     `α ⇑ β`   **∗35·04**: α↑β = x̂ŷ(x ∈ α . y ∈ β)
  `limP α R S`  **∗35·24**: α↿R | S = (α↿R) | S     `limQ S R β`  **∗35·25**: S | R↾β = (S | R)↾β     `limPQ α R S β`  **∗35·27**: α↿R | S↾β = (α↿R | S)↾β
  `aD Ax α R`   α ∩ D‘R     `Da Ax R α`   D‘R ∩ α     `aI Ax β R`   β ∩ ᗡ‘R     `Ia Ax R β`   ᗡ‘R ∩ β
  `rimD Ax R S`   R↾D‘S     `limI Ax R S`   ᗡ‘R↿S     `upD Ax R γ`   D‘R↑γ     `upI Ax α S`   α↑ᗡ‘S; each description has the smallest scope
  `fV (A1 a) f`   φα, for a function φ of classes: [φ!ẑ] . f{ẑ(φ!z)}     `DoV W (fV (A1 a) f)`   φ(D‘R), R the loose variable     `eqUp P`   P = α↑α, α the loose variable

**∗35·05**, R‘x↑β = (R‘x)↑β, is a rule about brackets. ·881 uses it: "D‘R↑β" is (D‘R)↑β, here `upD Ax R β`.
"A = B = C" is "A = B . B = C", as ∗13·02·03 direct for "x = y = z".

Premisses, where a route asks for them: `Cyl11` is ∗12·11 at "x ∈ α" and "y ∈ β" as functions of x and y; ∗12·11 at the functions that ∗35·01 to ·04 put is got from it (`Star35Kit`).
`RdC Ax R` is ∗12·11 at the letter R, asked for only where R itself is a side of an equation or stands before "D‘", "ᗡ‘", "C‘" or "|". The others are as in ∗31 to ∗34.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- **∗35·01 ·02 ·03 ·04** as definitions. -/
theorem star35_01 [PrA (A2 a b)] [PrA (A1 a)] [PrA (A1 b)] (α : Kls G (A1 a)) (R : Rl G a b) (β : Kls G (A1 b)) :
    (α ↿ R).f = (rshift ∊α ⋏ ∊R) ∧ (R ↾ β).f = (∊R ⋏ ∊β) ∧ (bim α R β).f = ((rshift ∊α ⋏ ∊R) ⋏ ∊β) ∧ (α ⇑ β).f = (rshift ∊α ⋏ ∊β) := ⟨rfl, rfl, rfl, rfl⟩

section Eqs
variable [P0 : PrA (A2 a b)] [E0 : Cal G Ax (A2 a b)] (K L M : Rl G a b) [RdC Ax K] [RdC Ax L] [RdC Ax M]
omit [RdC Ax M] in
/-- K = L . K = M .⊃. L = M, detached: ∗21·23. -/
theorem eq3 (h : Pr G Ax (K ≐ L)) (k : Pr G Ax (K ≐ M)) : Pr G Ax (L ≐ M) := .mp (s_and E0.cc h k) (k20_23 K L M)
/-- From K = L to xKy .≡ₓ,ᵧ. xLy and back: ∗21·43. -/
theorem eqF (h : Pr G Ax (K ≐ L)) : Fa G Ax (A2 a b) (∊K ≡ᶠ ∊L) := ⟨tyI (tyM K) (tyM L), by_iff E0.cc h (k20_43 K L)⟩
theorem ofEqF (h : Fa G Ax (A2 a b) (∊K ≡ᶠ ∊L)) : Pr G Ax (K ≐ L) := iff_mp' E0.cc h.2 (k20_43 K L)
end Eqs

/-! ## 1. ∗35·1 to ·21, ·31 to ·34, ·41 to ·442, ·46 to ·462 -/

section Pt
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [C : Cyl11 G Ax a b] (α α' : Kls G (A1 a)) (R S : Rl G a b) (β β' : Kls G (A1 b))
section Names
variable {x y : Nat} (hx : G x = some a) (hy : G y = some b)
include hx hy
omit Eb in
/-- **∗35·1** [∗21·3 . (∗35·01)]: x(α↿R)y .≡. x ∈ α . xRy. -/
theorem p35_1 : Pr G Ax (rat2 x y ∊(α ↿ R) ≡ᶠ rat x ∊α ⋏ rat2 x y ∊R) :=
  haveI : RdC Ax (limK (tyM α) (tyM R)) := (inferInstance : RdC Ax (α ↿ R))
  limK_at (tyM α) (tyM R) hx hy
omit Ea in
/-- **∗35·101**: x(R↾β)y .≡. xRy . y ∈ β. Nothing is printed. -/
theorem p35_101 : Pr G Ax (rat2 x y ∊(R ↾ β) ≡ᶠ rat2 x y ∊R ⋏ rat y ∊β) :=
  haveI : RdC Ax (rimK (tyM R) (tyM β)) := (inferInstance : RdC Ax (R ↾ β))
  rimK_at (tyM R) (tyM β) hx hy
/-- **∗35·102**: x(α↿R↾β)y .≡. x ∈ α . xRy . y ∈ β. Nothing is printed. -/
theorem p35_102 : Pr G Ax (rat2 x y ∊(bim α R β) ≡ᶠ (rat x ∊α ⋏ rat2 x y ∊R) ⋏ rat y ∊β) :=
  haveI : RdC Ax (bimK (tyM α) (tyM R) (tyM β)) := (inferInstance : RdC Ax (bim α R β))
  bimK_at (tyM α) (tyM R) (tyM β) hx hy
/-- **∗35·103**: x(α↑β)y .≡. x ∈ α . y ∈ β. Nothing is printed. -/
theorem p35_103 : Pr G Ax (rat2 x y ∊(α ⇑ β) ≡ᶠ rat x ∊α ⋏ rat y ∊β) :=
  haveI : RdC Ax (upK (tyM α) (tyM β)) := (inferInstance : RdC Ax (α ⇑ β))
  upK_at (tyM α) (tyM β) hx hy
end Names
omit Eb in
/-- ∗35·1 ·101 ·102 ·103 for every x and y. -/
theorem f35_1 : Fa G Ax (A2 a b) (∊(α ↿ R) ≡ᶠ rshift ∊α ⋏ ∊R) := f20_3 (α ↿ R)
omit Ea in
theorem f35_101 : Fa G Ax (A2 a b) (∊(R ↾ β) ≡ᶠ ∊R ⋏ ∊β) := f20_3 (R ↾ β)
theorem f35_102 : Fa G Ax (A2 a b) (∊(bim α R β) ≡ᶠ (rshift ∊α ⋏ ∊R) ⋏ ∊β) := f20_3 (bim α R β)
theorem f35_103 : Fa G Ax (A2 a b) (∊(α ⇑ β) ≡ᶠ rshift ∊α ⋏ ∊β) := f20_3 (α ⇑ β)

/-- **∗35·11**: α↿R↾β = (α↿R) ∩̇ (R↾β). -/
theorem p35_11 : Pr G Ax (bim α R β ≐ (α ↿ R) ∩ᶜ (R ↾ β)) := eqAt _ _ fun x y hx hy => -- ∗11·11 . ∗21·43
  by5 E0.cc [p35_102 (Ax := Ax) α R β hx hy, p35_1 (Ax := Ax) α R hx hy, p35_101 (Ax := Ax) R β hx hy, cap2 (Ax := Ax) (α ↿ R) (R ↾ β) hx hy] -- ∗35·102 . ∗4·24 . ∗35·1·101 . ∗23·33
/-- **∗35·12**: (α↿R) ∩̇ (S↾β) = α↿(R ∩̇ S)↾β. -/
theorem p35_12 : Pr G Ax ((α ↿ R) ∩ᶜ (S ↾ β) ≐ bim α (R ∩ᶜ S) β) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [cap2 (Ax := Ax) (α ↿ R) (S ↾ β) hx hy, p35_1 (Ax := Ax) α R hx hy, p35_101 (Ax := Ax) S β hx hy, cap2 (Ax := Ax) R S hx hy, p35_102 (Ax := Ax) α (R ∩ᶜ S) β hx hy] -- ∗23·33 . ∗35·1·101 . ∗23·33 . ∗35·102
omit Eb in
/-- **∗35·13**: (α↿R) ∩̇ (β↿S) = (α ∩ β)↿(R ∩̇ S). -/
theorem p35_13 : Pr G Ax ((α ↿ R) ∩ᶜ (α' ↿ S) ≐ (α ∩ᶜ α') ↿ (R ∩ᶜ S)) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [cap2 (Ax := Ax) (α ↿ R) (α' ↿ S) hx hy, p35_1 (Ax := Ax) α R hx hy, p35_1 (Ax := Ax) α' S hx hy, cap1 (Ax := Ax) hx α α', cap2 (Ax := Ax) R S hx hy, p35_1 (Ax := Ax) (α ∩ᶜ α') (R ∩ᶜ S) hx hy] -- ∗23·33 . ∗35·1 . ∗22·33 . ∗23·33 . ∗35·1
omit Ea in
/-- **∗35·14**: (R↾α) ∩̇ (S↾β) = (R ∩̇ S)↾(α ∩ β). "Similar proof to ∗35·13." -/
theorem p35_14 : Pr G Ax ((R ↾ β) ∩ᶜ (S ↾ β') ≐ (R ∩ᶜ S) ↾ (β ∩ᶜ β')) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [cap2 (Ax := Ax) (R ↾ β) (S ↾ β') hx hy, p35_101 (Ax := Ax) R β hx hy, p35_101 (Ax := Ax) S β' hx hy, cap1 (Ax := Ax) hy β β', cap2 (Ax := Ax) R S hx hy, p35_101 (Ax := Ax) (R ∩ᶜ S) (β ∩ᶜ β') hx hy]
/-- **∗35·15**: (α↿R↾β) ∩̇ (α′↿S↾β′) = (α ∩ α′)↿(R ∩̇ S)↾(β ∩ β′). -/
theorem p35_15 : Pr G Ax ((bim α R β) ∩ᶜ (bim α' S β') ≐ bim (α ∩ᶜ α') (R ∩ᶜ S) (β ∩ᶜ β')) := by
  have l1 := eqF (Ax := Ax) _ _ (p35_11 α R β); have l1' := eqF (Ax := Ax) _ _ (p35_11 α' S β') -- ∗35·11
  have l2 := eqF (Ax := Ax) _ _ (p35_13 α α' R S); have l3 := eqF (Ax := Ax) _ _ (p35_14 R S β β') -- ∗35·13·14
  have l4 := eqF (Ax := Ax) _ _ (p35_11 (α ∩ᶜ α') (R ∩ᶜ S) (β ∩ᶜ β')) -- ∗35·11
  have k1 : Fa G Ax (A2 a b) (∊((bim α R β) ∩ᶜ (bim α' S β')) ≡ᶠ ∊(((α ↿ R) ∩ᶜ (R ↾ β)) ∩ᶜ ((α' ↿ S) ∩ᶜ (S ↾ β')))) := mkF (fc l1 (fc l1' (fc (fcap (bim α R β) (bim α' S β')) (fc (fcap ((α ↿ R) ∩ᶜ (R ↾ β)) ((α' ↿ S) ∩ᶜ (S ↾ β'))) f0)))) (tyI (tyM _) (tyM _)) (by tauto5) -- uncited: ∗23·481
  have k2 : Fa G Ax (A2 a b) (∊(((α ↿ R) ∩ᶜ (R ↾ β)) ∩ᶜ ((α' ↿ S) ∩ᶜ (S ↾ β'))) ≡ᶠ ∊(((α ↿ R) ∩ᶜ (α' ↿ S)) ∩ᶜ ((R ↾ β) ∩ᶜ (S ↾ β')))) := -- uncited: ∗23·51 ·52
    mkF (fc (fcap ((α ↿ R) ∩ᶜ (R ↾ β)) ((α' ↿ S) ∩ᶜ (S ↾ β'))) (fc (fcap (α ↿ R) (R ↾ β)) (fc (fcap (α' ↿ S) (S ↾ β')) (fc (fcap ((α ↿ R) ∩ᶜ (α' ↿ S)) ((R ↾ β) ∩ᶜ (S ↾ β'))) (fc (fcap (α ↿ R) (α' ↿ S)) (fc (fcap (R ↾ β) (S ↾ β')) f0)))))) (tyI (tyM _) (tyM _)) (by tauto5)
  have k3 : Fa G Ax (A2 a b) (∊(((α ↿ R) ∩ᶜ (α' ↿ S)) ∩ᶜ ((R ↾ β) ∩ᶜ (S ↾ β'))) ≡ᶠ ∊(((α ∩ᶜ α') ↿ (R ∩ᶜ S)) ∩ᶜ ((R ∩ᶜ S) ↾ (β ∩ᶜ β')))) := mkF (fc l2 (fc l3 (fc (fcap ((α ↿ R) ∩ᶜ (α' ↿ S)) ((R ↾ β) ∩ᶜ (S ↾ β'))) (fc (fcap ((α ∩ᶜ α') ↿ (R ∩ᶜ S)) ((R ∩ᶜ S) ↾ (β ∩ᶜ β'))) f0)))) (tyI (tyM _) (tyM _)) (by tauto5) -- uncited: ∗23·481
  exact ofEqF _ _ (mkF (fc k1 (fc k2 (fc k3 (fc l4 f0)))) (tyI (tyM _) (tyM _)) (by tauto5)) -- ∗13·17
omit Eb in
/-- **∗35·16**: (α↿R) ∩̇ S = α↿(R ∩̇ S) = R ∩̇ α↿S. "Similar proof to ∗35·13." -/
theorem p35_16 : Pr G Ax ((α ↿ R) ∩ᶜ S ≐ α ↿ (R ∩ᶜ S) ⋏ α ↿ (R ∩ᶜ S) ≐ R ∩ᶜ (α ↿ S)) :=
  s_and E0.cc (eqAt _ _ fun x y hx hy => by5 E0.cc [cap2 (Ax := Ax) (α ↿ R) S hx hy, p35_1 (Ax := Ax) α R hx hy, cap2 (Ax := Ax) R S hx hy, p35_1 (Ax := Ax) α (R ∩ᶜ S) hx hy])
    (eqAt _ _ fun x y hx hy => by5 E0.cc [p35_1 (Ax := Ax) α (R ∩ᶜ S) hx hy, cap2 (Ax := Ax) R S hx hy, p35_1 (Ax := Ax) α S hx hy, cap2 (Ax := Ax) R (α ↿ S) hx hy])
omit Ea in
/-- **∗35·17**: (R↾β) ∩̇ S = (R ∩̇ S)↾β = R ∩̇ S↾β. "Similar proof to ∗35·13." -/
theorem p35_17 : Pr G Ax ((R ↾ β) ∩ᶜ S ≐ (R ∩ᶜ S) ↾ β ⋏ (R ∩ᶜ S) ↾ β ≐ R ∩ᶜ (S ↾ β)) :=
  s_and E0.cc (eqAt _ _ fun x y hx hy => by5 E0.cc [cap2 (Ax := Ax) (R ↾ β) S hx hy, p35_101 (Ax := Ax) R β hx hy, cap2 (Ax := Ax) R S hx hy, p35_101 (Ax := Ax) (R ∩ᶜ S) β hx hy])
    (eqAt _ _ fun x y hx hy => by5 E0.cc [p35_101 (Ax := Ax) (R ∩ᶜ S) β hx hy, cap2 (Ax := Ax) R S hx hy, p35_101 (Ax := Ax) S β hx hy, cap2 (Ax := Ax) R (S ↾ β) hx hy])
/-- **∗35·18**: (α↿R↾β) ∩̇ S = α↿(R ∩̇ S)↾β = R ∩̇ α↿S↾β. "Similar proof to ∗35·15": by ∗35·11, S = S ∩̇ S, ∗35·16·17 for ∗35·13·14, and ∗35·11. -/
theorem p35_18 : Pr G Ax ((bim α R β) ∩ᶜ S ≐ bim α (R ∩ᶜ S) β ⋏ bim α (R ∩ᶜ S) β ≐ R ∩ᶜ (bim α S β)) := by
  have l1 := eqF (Ax := Ax) _ _ (p35_11 α R β); have l1' := eqF (Ax := Ax) _ _ (p35_11 α S β); have l4 := eqF (Ax := Ax) _ _ (p35_11 α (R ∩ᶜ S) β) -- ∗35·11
  have m := p35_16 (Ax := Ax) α R S; have n := p35_17 (Ax := Ax) R S β
  have l2 := eqF (Ax := Ax) _ _ (by_and1 E0.cc m); have l2' := eqF (Ax := Ax) _ _ (by_and2 E0.cc m) -- ∗35·16
  have l3 := eqF (Ax := Ax) _ _ (by_and1 E0.cc n); have l3' := eqF (Ax := Ax) _ _ (by_and2 E0.cc n) -- ∗35·17
  have k1 : Fa G Ax (A2 a b) (∊((bim α R β) ∩ᶜ S) ≡ᶠ ∊(((α ↿ R) ∩ᶜ S) ∩ᶜ ((R ↾ β) ∩ᶜ S))) := -- uncited: ∗23·5 ·51 ·52
    mkF (fc l1 (fc (fcap (bim α R β) S) (fc (fcap (α ↿ R) (R ↾ β)) (fc (fcap ((α ↿ R) ∩ᶜ S) ((R ↾ β) ∩ᶜ S)) (fc (fcap (α ↿ R) S) (fc (fcap (R ↾ β) S) f0)))))) (tyI (tyM _) (tyM _)) (by tauto5)
  have k2 : Fa G Ax (A2 a b) (∊(((α ↿ R) ∩ᶜ S) ∩ᶜ ((R ↾ β) ∩ᶜ S)) ≡ᶠ ∊(bim α (R ∩ᶜ S) β)) := mkF (fc l2 (fc l3 (fc l4 (fc (fcap ((α ↿ R) ∩ᶜ S) ((R ↾ β) ∩ᶜ S)) (fc (fcap (α ↿ (R ∩ᶜ S)) ((R ∩ᶜ S) ↾ β)) f0))))) (tyI (tyM _) (tyM _)) (by tauto5)
  have k3 : Fa G Ax (A2 a b) (∊(bim α (R ∩ᶜ S) β) ≡ᶠ ∊((R ∩ᶜ (α ↿ S)) ∩ᶜ (R ∩ᶜ (S ↾ β)))) := mkF (fc l4 (fc l2' (fc l3' (fc (fcap (α ↿ (R ∩ᶜ S)) ((R ∩ᶜ S) ↾ β)) (fc (fcap (R ∩ᶜ (α ↿ S)) (R ∩ᶜ (S ↾ β))) f0))))) (tyI (tyM _) (tyM _)) (by tauto5)
  have k4 : Fa G Ax (A2 a b) (∊((R ∩ᶜ (α ↿ S)) ∩ᶜ (R ∩ᶜ (S ↾ β))) ≡ᶠ ∊(R ∩ᶜ (bim α S β))) := -- uncited: ∗23·5 ·51 ·52
    mkF (fc l1' (fc (fcap (R ∩ᶜ (α ↿ S)) (R ∩ᶜ (S ↾ β))) (fc (fcap R (α ↿ S)) (fc (fcap R (S ↾ β)) (fc (fcap (α ↿ S) (S ↾ β)) (fc (fcap R (bim α S β)) f0)))))) (tyI (tyM _) (tyM _)) (by tauto5)
  exact s_and E0.cc (ofEqF _ _ (mkF (fc k1 (fc k2 f0)) (tyI (tyM _) (tyM _)) (by tauto5))) (ofEqF _ _ (mkF (fc k3 (fc k4 f0)) (tyI (tyM _) (tyM _)) (by tauto5)))
/-- Lines (1) and (2) of ∗35·21, with ∗11·11 and ∗21·43. -/
theorem l21_1 : Pr G Ax (bim α R β ≐ (α ↿ R) ↾ β) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_102 (Ax := Ax) α R β hx hy, p35_1 (Ax := Ax) α R hx hy, p35_101 (Ax := Ax) (α ↿ R) β hx hy] -- ∗35·102 . ∗35·1 . ∗35·101
theorem l21_2 : Pr G Ax (bim α R β ≐ α ↿ (R ↾ β)) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_102 (Ax := Ax) α R β hx hy, p35_101 (Ax := Ax) R β hx hy, p35_1 (Ax := Ax) α (R ↾ β) hx hy] -- ∗35·102 . ∗35·101 . ∗35·1
/-- **∗35·21**: α↿R↾β = (α↿R)↾β = α↿(R↾β). -/
theorem p35_21 : Pr G Ax (bim α R β ≐ (α ↿ R) ↾ β ⋏ (α ↿ R) ↾ β ≐ α ↿ (R ↾ β)) := s_and E0.cc (l21_1 α R β) (eq3 (bim α R β) _ _ (l21_1 α R β) (l21_2 α R β)) -- (1) . (2)

omit Ea in
/-- **∗35·31**: (R↾α)↾β = R↾(α ∩ β). -/
theorem p35_31 : Pr G Ax ((R ↾ β) ↾ β' ≐ R ↾ (β ∩ᶜ β')) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_101 (Ax := Ax) (R ↾ β) β' hx hy, p35_101 (Ax := Ax) R β hx hy, cap1 (Ax := Ax) hy β β', p35_101 (Ax := Ax) R (β ∩ᶜ β') hx hy] -- ∗35·101 . ∗35·101 . ∗22·33 . ∗35·101
omit Eb in
/-- **∗35·32**: α↿(β↿R) = (α ∩ β)↿R. "Proof similar to that of ∗35·31." -/
theorem p35_32 : Pr G Ax (α ↿ (α' ↿ R) ≐ (α ∩ᶜ α') ↿ R) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_1 (Ax := Ax) α (α' ↿ R) hx hy, p35_1 (Ax := Ax) α' R hx hy, cap1 (Ax := Ax) hx α α', p35_1 (Ax := Ax) (α ∩ᶜ α') R hx hy]
/-- **∗35·33**: (α↿R↾β)↾γ = α↿R↾(β ∩ γ). "Proof similar to that of ∗35·31." -/
theorem p35_33 : Pr G Ax ((bim α R β) ↾ β' ≐ bim α R (β ∩ᶜ β')) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_101 (Ax := Ax) (bim α R β) β' hx hy, p35_102 (Ax := Ax) α R β hx hy, cap1 (Ax := Ax) hy β β', p35_102 (Ax := Ax) α R (β ∩ᶜ β') hx hy]
/-- **∗35·34**: α↿(β↿R↾γ) = (α ∩ β)↿R↾γ. "Proof similar to that of ∗35·31." -/
theorem p35_34 : Pr G Ax (α ↿ (bim α' R β) ≐ bim (α ∩ᶜ α') R β) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_1 (Ax := Ax) α (bim α' R β) hx hy, p35_102 (Ax := Ax) α' R β hx hy, cap1 (Ax := Ax) hx α α', p35_102 (Ax := Ax) (α ∩ᶜ α') R β hx hy]

omit Eb in
/-- **∗35·41** [∗35·1 . ∗22·34]: (α ∪ α′)↿R = α↿R ⊍ α′↿R. -/
theorem p35_41 : Pr G Ax ((α ∪ᶜ α') ↿ R ≐ (α ↿ R) ∪ᶜ (α' ↿ R)) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_1 (Ax := Ax) (α ∪ᶜ α') R hx hy, cup1 (Ax := Ax) hx α α', p35_1 (Ax := Ax) α R hx hy, p35_1 (Ax := Ax) α' R hx hy, cup2 (Ax := Ax) (α ↿ R) (α' ↿ R) hx hy]
omit Ea in
/-- **∗35·412** [∗35·101 . ∗22·34]: R↾(β ∪ β′) = R↾β ⊍ R↾β′. -/
theorem p35_412 : Pr G Ax (R ↾ (β ∪ᶜ β') ≐ (R ↾ β) ∪ᶜ (R ↾ β')) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_101 (Ax := Ax) R (β ∪ᶜ β') hx hy, cup1 (Ax := Ax) hy β β', p35_101 (Ax := Ax) R β hx hy, p35_101 (Ax := Ax) R β' hx hy, cup2 (Ax := Ax) (R ↾ β) (R ↾ β') hx hy]
/-- **∗35·413** [∗35·102 . ∗22·34]: (α ∪ α′)↿R↾(β ∪ β′) = (α↿R↾β) ⊍ (α↿R↾β′) ⊍ (α′↿R↾β) ⊍ (α′↿R↾β′). -/
theorem p35_413 : Pr G Ax (bim (α ∪ᶜ α') R (β ∪ᶜ β') ≐ ((bim α R β ∪ᶜ bim α R β') ∪ᶜ bim α' R β) ∪ᶜ bim α' R β') := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_102 (Ax := Ax) (α ∪ᶜ α') R (β ∪ᶜ β') hx hy, cup1 (Ax := Ax) hx α α', cup1 (Ax := Ax) hy β β', p35_102 (Ax := Ax) α R β hx hy, p35_102 (Ax := Ax) α R β' hx hy, p35_102 (Ax := Ax) α' R β hx hy, p35_102 (Ax := Ax) α' R β' hx hy,
    cup2 (Ax := Ax) (bim α R β) (bim α R β') hx hy, cup2 (Ax := Ax) (bim α R β ∪ᶜ bim α R β') (bim α' R β) hx hy, cup2 (Ax := Ax) ((bim α R β ∪ᶜ bim α R β') ∪ᶜ bim α' R β) (bim α' R β') hx hy]
omit Eb in
/-- **∗35·42** [∗35·1 . ∗23·34]: α↿(R ⊍ S) = (α↿R) ⊍ (α↿S). -/
theorem p35_42 : Pr G Ax (α ↿ (R ∪ᶜ S) ≐ (α ↿ R) ∪ᶜ (α ↿ S)) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_1 (Ax := Ax) α (R ∪ᶜ S) hx hy, cup2 (Ax := Ax) R S hx hy, p35_1 (Ax := Ax) α R hx hy, p35_1 (Ax := Ax) α S hx hy, cup2 (Ax := Ax) (α ↿ R) (α ↿ S) hx hy]
omit Ea in
/-- **∗35·421** [∗35·101 . ∗23·34]: (R ⊍ S)↾β = (R↾β) ⊍ (S↾β). -/
theorem p35_421 : Pr G Ax ((R ∪ᶜ S) ↾ β ≐ (R ↾ β) ∪ᶜ (S ↾ β)) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_101 (Ax := Ax) (R ∪ᶜ S) β hx hy, cup2 (Ax := Ax) R S hx hy, p35_101 (Ax := Ax) R β hx hy, p35_101 (Ax := Ax) S β hx hy, cup2 (Ax := Ax) (R ↾ β) (S ↾ β) hx hy]
/-- **∗35·422** [∗35·102 . ∗23·34]: α↿(R ⊍ S)↾β = (α↿R↾β) ⊍ (α↿S↾β). -/
theorem p35_422 : Pr G Ax (bim α (R ∪ᶜ S) β ≐ (bim α R β) ∪ᶜ (bim α S β)) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_102 (Ax := Ax) α (R ∪ᶜ S) β hx hy, cup2 (Ax := Ax) R S hx hy, p35_102 (Ax := Ax) α R β hx hy, p35_102 (Ax := Ax) α S β hx hy, cup2 (Ax := Ax) (bim α R β) (bim α S β) hx hy]

omit Eb in
/-- **∗35·43**: α ⊂ β .⊃. α↿R ⋐ β↿R. -/
theorem p35_43 : Pr G Ax (α ⋐ α' ⊃ᶠ α ↿ R ⋐ α' ↿ R) := leAtC _ _ (okS α α') fun x y hx hy => -- ∗11·11·3
  by5 E0.cc [p35_1 (Ax := Ax) α R hx hy, le1 (Ax := Ax) hx α α', p35_1 (Ax := Ax) α' R hx hy] -- ∗35·1 . ∗22·1 . ∗35·1
omit Ea in
/-- **∗35·431**: β ⊂ γ .⊃. R↾β ⋐ R↾γ. "Proof similar to that of ∗35·43." -/
theorem p35_431 : Pr G Ax (β ⋐ β' ⊃ᶠ R ↾ β ⋐ R ↾ β') := leAtC _ _ (okS β β') fun x y hx hy =>
  by5 E0.cc [p35_101 (Ax := Ax) R β hx hy, le1 (Ax := Ax) hy β β', p35_101 (Ax := Ax) R β' hx hy]
/-- **∗35·432**: α ⊂ γ . β ⊂ δ .⊃. α↿R↾β ⋐ γ↿R↾δ. "Proof similar to that of ∗35·43." -/
theorem p35_432 : Pr G Ax (α ⋐ α' ⋏ β ⋐ β' ⊃ᶠ bim α R β ⋐ bim α' R β') := leAtC _ _ ⟨okS α α', okS β β'⟩ fun x y hx hy =>
  by5 E0.cc [p35_102 (Ax := Ax) α R β hx hy, le1 (Ax := Ax) hx α α', le1 (Ax := Ax) hy β β', p35_102 (Ax := Ax) α' R β' hx hy]
omit Eb in
/-- **∗35·44**: α↿R ⋐ R. -/
theorem p35_44 : Pr G Ax (α ↿ R ⋐ R) := leAt _ _ fun x y hx hy => by5 E0.cc [p35_1 (Ax := Ax) α R hx hy] -- ∗35·1 . ∗3·27; ∗11·11
omit Ea in
/-- **∗35·441**: R↾β ⋐ R. "Proof similar to that of ∗35·44." -/
theorem p35_441 : Pr G Ax (R ↾ β ⋐ R) := leAt _ _ fun x y hx hy => by5 E0.cc [p35_101 (Ax := Ax) R β hx hy]
/-- **∗35·442**: α↿R↾β ⋐ R. "Proof similar to that of ∗35·44." -/
theorem p35_442 : Pr G Ax (bim α R β ⋐ R) := leAt _ _ fun x y hx hy => by5 E0.cc [p35_102 (Ax := Ax) α R β hx hy]
omit Eb in
/-- **∗35·46**: R ⋐ S .⊃. α↿R ⋐ α↿S. -/
theorem p35_46 : Pr G Ax (R ⋐ S ⊃ᶠ α ↿ R ⋐ α ↿ S) := leAtC _ _ (okS R S) fun x y hx hy =>
  by5 E0.cc [atLe (Ax := Ax) R S hx hy, p35_1 (Ax := Ax) α R hx hy, p35_1 (Ax := Ax) α S hx hy] -- ∗23·1 . Fact . ∗35·1
omit Ea in
/-- **∗35·461**: R ⋐ S .⊃. R↾β ⋐ S↾β. "Similar proof." -/
theorem p35_461 : Pr G Ax (R ⋐ S ⊃ᶠ R ↾ β ⋐ S ↾ β) := leAtC _ _ (okS R S) fun x y hx hy =>
  by5 E0.cc [atLe (Ax := Ax) R S hx hy, p35_101 (Ax := Ax) R β hx hy, p35_101 (Ax := Ax) S β hx hy]
/-- **∗35·462**: R ⋐ S .⊃. α↿R↾β ⋐ α↿S↾β. "Similar proof." -/
theorem p35_462 : Pr G Ax (R ⋐ S ⊃ᶠ bim α R β ⋐ bim α S β) := leAtC _ _ (okS R S) fun x y hx hy =>
  by5 E0.cc [atLe (Ax := Ax) R S hx hy, p35_102 (Ax := Ax) α R β hx hy, p35_102 (Ax := Ax) α S β hx hy]
/-- **∗35·76**: V↿R = R↾V = V↿R↾V = R. -/
theorem p35_76 [RdC Ax R] : Pr G Ax ((𝐕 : Kls G (A1 a)) ↿ R ≐ R ↾ (𝐕 : Kls G (A1 b)) ⋏ R ↾ (𝐕 : Kls G (A1 b)) ≐ bim 𝐕 R 𝐕 ⋏ bim 𝐕 R 𝐕 ≐ R) := by
  have v1 : ∀ {x}, G x = some a → Pr G Ax (rat x ∊(𝐕 : Kls G (A1 a))) := fun hx => Fa.at1 (Ax := Ax) (a := a) ⟨tyM _, p24_104⟩ hx -- ∗24·104
  have v2 : ∀ {x}, G x = some b → Pr G Ax (rat x ∊(𝐕 : Kls G (A1 b))) := fun hx => Fa.at1 (Ax := Ax) (a := b) ⟨tyM _, p24_104⟩ hx
  have l1 : Pr G Ax ((𝐕 : Kls G (A1 a)) ↿ R ≐ R) := eqAt _ _ fun x y hx hy => by5 E0.cc [p35_1 (Ax := Ax) 𝐕 R hx hy, v1 hx] -- (1): ∗35·1 . ∗24·104 . ∗4·73
  have l2 : Pr G Ax (R ↾ (𝐕 : Kls G (A1 b)) ≐ R) := eqAt _ _ fun x y hx hy => by5 E0.cc [p35_101 (Ax := Ax) R 𝐕 hx hy, v2 hy] -- (2)
  have l3 : Pr G Ax (bim 𝐕 R 𝐕 ≐ R) := eqAt _ _ fun x y hx hy => by5 E0.cc [p35_102 (Ax := Ax) 𝐕 R 𝐕 hx hy, v1 hx, v2 hy] -- (3)
  have k1 := by_iff E0.cc l1 (eqTurn (Ax := Ax) ((𝐕 : Kls G (A1 a)) ↿ R) R); have k2 := by_iff E0.cc l2 (eqTurn (Ax := Ax) (R ↾ (𝐕 : Kls G (A1 b))) R); have k3 := by_iff E0.cc l3 (eqTurn (Ax := Ax) (bim 𝐕 R 𝐕) R) -- uncited: ∗21·21
  exact s_and E0.cc (eq3 R _ _ k1 k2) (s_and E0.cc (eq3 R _ _ k2 k3) l3) -- (1) . (2) . (3)

/-! ## 2. α↑β: ∗35·81 to ·822, ·831 to ·834 -/

section Names
variable {x y : Nat} (hx : G x = some a) (hy : G y = some b)
include hx hy
omit Eb in
/-- **∗35·81** [∗35·1 . ∗25·104]: x(α↿V̇)y .≡. x ∈ α. -/
theorem p35_81 : Pr G Ax (rat2 x y ∊(α ↿ (𝐕 : Rl G a b)) ≡ᶠ rat x ∊α) := by5 E0.cc [p35_1 (Ax := Ax) α 𝐕 hx hy, Fa.at2 (Ax := Ax) (a := a) (b := b) E0.cc ⟨tyM (𝐕 : Rl G a b), p25_104⟩ hx hy]
omit Ea in
/-- **∗35·812** [∗35·101 . ∗25·104]: x(V̇↾β)y .≡. y ∈ β. -/
theorem p35_812 : Pr G Ax (rat2 x y ∊((𝐕 : Rl G a b) ↾ β) ≡ᶠ rat y ∊β) := by5 E0.cc [p35_101 (Ax := Ax) 𝐕 β hx hy, Fa.at2 (Ax := Ax) (a := a) (b := b) E0.cc ⟨tyM (𝐕 : Rl G a b), p25_104⟩ hx hy]
end Names
/-- **∗35·82**: α↑β = α↿V̇↾β. -/
theorem p35_82 : Pr G Ax (α ⇑ β ≐ bim α (𝐕 : Rl G a b) β) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_103 (Ax := Ax) α β hx hy, Fa.at2 (Ax := Ax) (a := a) (b := b) E0.cc ⟨tyM (𝐕 : Rl G a b), p25_104⟩ hx hy, p35_102 (Ax := Ax) α 𝐕 β hx hy] -- ∗35·103 . ∗25·104 . ∗35·102
/-- **∗35·822**: α↿R↾β = R ∩̇ (α↑β). -/
theorem p35_822 : Pr G Ax (bim α R β ≐ R ∩ᶜ (α ⇑ β)) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_102 (Ax := Ax) α R β hx hy, p35_103 (Ax := Ax) α β hx hy, cap2 (Ax := Ax) R (α ⇑ β) hx hy] -- ∗35·102 . ∗4·3 . ∗35·103 . ∗23·33
/-- (−α↑β) ⊍ (α↑−β) ⊍ (−α↑−β). -/
abbrev offUp (α : Kls G (A1 a)) (β : Kls G (A1 b)) : Rl G a b := ((−ᶜα ⇑ β) ∪ᶜ (α ⇑ −ᶜβ)) ∪ᶜ (−ᶜα ⇑ −ᶜβ)
/-- **∗35·831**: ∸(α↑β) = (−α↑β) ⊍ (α↑−β) ⊍ (−α↑−β). -/
theorem p35_831 : Pr G Ax (−ᶜ(α ⇑ β) ≐ offUp α β) := eqAt _ _ fun x y hx hy => by
  have l1 : Pr G Ax (rat2 x y ∊(−ᶜ(α ⇑ β)) ≡ᶠ ∼ᶠ(rat2 x y ∊(α ⇑ β))) := Fa.at2 E0.cc (fneg (α ⇑ β)) hx hy -- ∗23·35
  exact by5 E0.cc [l1, p35_103 (Ax := Ax) α β hx hy, neg1 (Ax := Ax) hx α, neg1 (Ax := Ax) hy β, p35_103 (Ax := Ax) (−ᶜα) β hx hy, p35_103 (Ax := Ax) α (−ᶜβ) hx hy, p35_103 (Ax := Ax) (−ᶜα) (−ᶜβ) hx hy,
    cup2 (Ax := Ax) (−ᶜα ⇑ β) (α ⇑ −ᶜβ) hx hy, cup2 (Ax := Ax) ((−ᶜα ⇑ β) ∪ᶜ (α ⇑ −ᶜβ)) (−ᶜα ⇑ −ᶜβ) hx hy] -- ∗35·103 . ∗4·51·42·4·25·31·37 . ∗22·35 . ∗35·103 . ∗23·34
/-- **∗35·832** [∗35·822·831 . Transp . ∗23·84]: ∸(α↿R↾β) = (−α↑β) ⊍ (α↑−β) ⊍ (−α↑−β) ⊍ ∸R. -/
theorem p35_832 : Pr G Ax (−ᶜ(bim α R β) ≐ offUp α β ∪ᶜ −ᶜR) := by
  have l1 : Pr G Ax (−ᶜ(bim α R β) ≐ −ᶜ(R ∩ᶜ (α ⇑ β))) := by_iff E0.cc (p35_822 α R β) (k22_83 (bim α R β) (R ∩ᶜ (α ⇑ β))) -- ∗35·822 . Transp (∗23·83)
  have l2 : Pr G Ax (−ᶜ(R ∩ᶜ (α ⇑ β)) ≐ −ᶜR ∪ᶜ −ᶜ(α ⇑ β)) := k22_84 R (α ⇑ β) -- ∗23·84
  have l3 : Pr G Ax (−ᶜR ∪ᶜ −ᶜ(α ⇑ β) ≐ −ᶜ(α ⇑ β) ∪ᶜ −ᶜR) := k22_57 _ _ -- uncited: ∗23·57
  have l4 : Pr G Ax (−ᶜ(α ⇑ β) ∪ᶜ −ᶜR ≐ offUp α β ∪ᶜ −ᶜR) := .mp (p35_831 α β) (k22_551 (−ᶜ(α ⇑ β)) (offUp α β) (−ᶜR)) -- ∗35·831
  exact tr (tr (tr l1 l2) l3) l4
/-- **∗35·834**: (α↑β) ∩̇ (γ↑δ) = (α ∩ γ)↑(β ∩ δ). -/
theorem p35_834 : Pr G Ax ((α ⇑ β) ∩ᶜ (α' ⇑ β') ≐ (α ∩ᶜ α') ⇑ (β ∩ᶜ β')) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [cap2 (Ax := Ax) (α ⇑ β) (α' ⇑ β') hx hy, p35_103 (Ax := Ax) α β hx hy, p35_103 (Ax := Ax) α' β' hx hy, cap1 (Ax := Ax) hx α α', cap1 (Ax := Ax) hy β β', p35_103 (Ax := Ax) (α ∩ᶜ α') (β ∩ᶜ β') hx hy] -- ∗35·103 (uncited: ∗23·33) . ∗22·33 . ∗35·103
end Pt

/-! ## 3. Relative products: ∗35·22 to ·27, ·354, ·471 to ·481 -/

section Pull
variable (rich : Rich G) (cc : Closed Predicative G Ax)
include rich cc
/-- (∃y) . φy .≡: C : (∃y) . ψy, if φy .≡. C . ψy for every y: ∗10·11·281 and **∗10·35**. -/
theorem exPull (pb : Predicative b) {C u w : RF} (oC : OK G C) (hu : TY G (rpush b rnil) u) (hw : TY G (rpush b rnil) w) (k : ∀ y, G y = some b → Pr G Ax (rat y u ≡ᶠ C ⋏ rat y w)) : Pr G Ax (.ex b u ≡ᶠ C ⋏ .ex b w) :=
  iff_syll cc (ex_iff rich cc pb hu (w := rshift C ⋏ w) ⟨q_shift oC b, hw⟩ fun y hy => by
    show Pr G Ax (_ ≡ᶠ rat y (rshift C) ⋏ rat y w)
    rw [ratShift]; exact k y hy) (iff_comm' cc (cite10_35 rich cc pb oC hw))
/-- The same for (∃y) . p(x,y) . q(y,z), x and z names. -/
theorem Th_pull [P1 : PrA (A2 b c)] {p q p' q' C : RF} {x z : Nat} (hx : G x = some a) (hz : G z = some c) (oC : OK G C) (hp : TY G (pushN (A2 a b) rnil) p) (hq : TY G (pushN (A2 b c) rnil) q) (hp' : TY G (pushN (A2 a b) rnil) p') (hq' : TY G (pushN (A2 b c) rnil) q')
    (k : ∀ y, G y = some b → Pr G Ax (rat2 x y p ⋏ rat2 y z q ≡ᶠ C ⋏ (rat2 x y p' ⋏ rat2 y z q'))) : Pr G Ax (Th b p q x z ≡ᶠ C ⋏ Th b p' q' x z) :=
  exPull rich cc P1.pa.1 oC (ty_Th hx hz hp hq) (ty_Th hx hz hp' hq') fun y hy => by rw [at_Th, at_Th]; exact k y hy
end Pull

section Pr3
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Pc : PrA (A1 c)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b c)] [E2 : Cal G Ax (A2 a c)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Ec : Cal G Ax (A1 c)]
  [C0 : Cyl11 G Ax a b] [C1 : Cyl11 G Ax b c] [C2 : Cyl11 G Ax a c] [W : Prod11 G Ax a b c] (α : Kls G (A1 a)) (β : Kls G (A1 b)) (γ : Kls G (A1 c)) (R : Rl G a b) (S : Rl G b c) [r : RdC Ax R] [s : RdC Ax S]
omit E1 Eb Ec C1 in
/-- **∗35·22**: (α↿R) | S = α↿(R | S). -/
theorem p35_22 : Pr G Ax ((α ↿ R).prod S ≐ α ↿ (R.prod S)) := eqAt _ _ fun x y hx hy => by
  have l1 := p34_1 (Ax := Ax) (α ↿ R) S hx hy -- ∗34·1
  have l2 : Pr G Ax (Th b ∊(α ↿ R) ∊S x y ≡ᶠ rat x ∊α ⋏ Th b ∊R ∊S x y) := Th_pull E2.rich E2.cc hx hy (qrat_ok hx (tyM α)) (tyM _) (tyM S) (tyM R) (tyM S) fun z hz => by -- ∗35·1 . ∗10·35
    have o := ok2 (tyM S) hz hy
    exact by5 E2.cc [p35_1 (Ax := Ax) α R hx hz]
  exact by5 E2.cc [l1, l2, p34_1 (Ax := Ax) R S hx hy, p35_1 (Ax := Ax) α (R.prod S) hx hy] -- ∗34·1 . ∗35·1
omit E0 Ea Eb C0 in
/-- **∗35·23**: S | (R↾β) = (S | R)↾β. "Similar proof to ∗35·22." -/
theorem p35_23 : Pr G Ax (R.prod (S ↾ γ) ≐ (R.prod S) ↾ γ) := eqAt _ _ fun x y hx hy => by
  have l1 := p34_1 (Ax := Ax) R (S ↾ γ) hx hy
  have l2 : Pr G Ax (Th b ∊R ∊(S ↾ γ) x y ≡ᶠ rat y ∊γ ⋏ Th b ∊R ∊S x y) := Th_pull E2.rich E2.cc hx hy (qrat_ok hy (tyM γ)) (tyM R) (tyM _) (tyM R) (tyM S) fun z hz => by
    have o := ok2 (tyM R) hx hz
    exact by5 E2.cc [p35_101 (Ax := Ax) S γ hz hy]
  exact by5 E2.cc [l1, l2, p34_1 (Ax := Ax) R S hx hy, p35_101 (Ax := Ax) (R.prod S) γ hx hy]
/-- **∗35·24**: α↿R | S = (α↿R) | S. -/
def limP (α : Kls G (A1 a)) (R : Rl G a b) (S : Rl G b c) : Rl G a c := (α ↿ R).prod S
/-- **∗35·25**: S | R↾β = (S | R)↾β. -/
def limQ (R : Rl G a b) (S : Rl G b c) (γ : Kls G (A1 c)) : Rl G a c := (R.prod S) ↾ γ
/-- **∗35·27**: α↿R | S↾β = (α↿R | S)↾β. -/
def limPQ (α : Kls G (A1 a)) (R : Rl G a b) (S : Rl G b c) (γ : Kls G (A1 c)) : Rl G a c := (limP α R S) ↾ γ
instance : RdC Ax (limP α R S) := (inferInstance : RdC Ax ((α ↿ R).prod S))
omit E0 E1 Ea Eb C0 C1 W r s in
instance [Cyl11 G Ax a c] : RdC Ax (limQ R S γ) := (inferInstance : RdC Ax ((R.prod S) ↾ γ))
omit [PrA (A1 b)] in
/-- **∗35·24 ·25 ·27** as definitions. -/
theorem star35_24 : limP α R S = (α ↿ R).prod S ∧ limQ R S γ = (R.prod S) ↾ γ ∧ limPQ α R S γ = (limP α R S) ↾ γ := ⟨rfl, rfl, rfl⟩
omit Eb in
/-- Line (1) of ∗35·26, with ∗11·11 and ∗21·43. -/
theorem l26 : Pr G Ax ((α ↿ R).prod (S ↾ γ) ≐ bim α (R.prod S) γ) := eqAt _ _ fun x y hx hy => by
  have l1 := p34_1 (Ax := Ax) (α ↿ R) (S ↾ γ) hx hy -- ∗34·1
  have l2 : Pr G Ax (Th b ∊(α ↿ R) ∊(S ↾ γ) x y ≡ᶠ (rat x ∊α ⋏ rat y ∊γ) ⋏ Th b ∊R ∊S x y) := Th_pull E2.rich E2.cc hx hy ⟨qrat_ok hx (tyM α), qrat_ok hy (tyM γ)⟩ (tyM _) (tyM _) (tyM R) (tyM S) fun z hz => -- ∗35·1·101 . ∗10·35
    by5 E2.cc [p35_1 (Ax := Ax) α R hx hz, p35_101 (Ax := Ax) S γ hz hy]
  exact by5 E2.cc [l1, l2, p34_1 (Ax := Ax) R S hx hy, p35_102 (Ax := Ax) α (R.prod S) γ hx hy] -- ∗34·1 . ∗35·102
omit Eb in
/-- **∗35·26**: (α↿R) | (S↾β) = α↿(R | S)↾β = {α↿(R | S)}↾β = α↿{(R | S)↾β} = {(α↿R) | S}↾β = α↿{R | (S↾β)} = (α↿R | S)↾β = α↿(R | S↾β). -/
theorem p35_26 : Pr G Ax ((α ↿ R).prod (S ↾ γ) ≐ bim α (R.prod S) γ ⋏ bim α (R.prod S) γ ≐ (α ↿ (R.prod S)) ↾ γ ⋏ (α ↿ (R.prod S)) ↾ γ ≐ α ↿ ((R.prod S) ↾ γ) ⋏ α ↿ ((R.prod S) ↾ γ) ≐ ((α ↿ R).prod S) ↾ γ
    ⋏ ((α ↿ R).prod S) ↾ γ ≐ α ↿ (R.prod (S ↾ γ)) ⋏ α ↿ (R.prod (S ↾ γ)) ≐ (limP α R S) ↾ γ ⋏ (limP α R S) ↾ γ ≐ α ↿ (limQ R S γ)) := by
  let T := R.prod S
  have k1 := l26 (Ax := Ax) α γ R S -- (1)
  have k := p35_21 (Ax := Ax) α T γ -- ∗35·21
  have k2 := by_and1 E2.cc k; have k3 := by_and2 E2.cc k
  have m2 := eqF (Ax := Ax) _ _ (p35_22 α R S); have m3 := eqF (Ax := Ax) _ _ (p35_23 γ R S) -- ∗35·22·23
  have n3 := eqF (Ax := Ax) _ _ k3
  have e5 : Fa G Ax (A2 a c) (∊(((α ↿ R).prod S) ↾ γ) ≡ᶠ ∊((α ↿ T) ↾ γ)) := mkF (fc m2 (fc (f35_101 ((α ↿ R).prod S) γ) (fc (f35_101 (α ↿ T) γ) f0))) (tyI (tyM _) (tyM _)) (by tauto5) -- uncited: P = Q .⊃. P↾β = Q↾β
  have e6 : Fa G Ax (A2 a c) (∊(α ↿ (R.prod (S ↾ γ))) ≡ᶠ ∊(α ↿ (T ↾ γ))) := mkF (fc m3 (fc (f35_1 α (R.prod (S ↾ γ))) (fc (f35_1 α (T ↾ γ)) f0))) (tyI (tyM _) (tyM _)) (by tauto5) -- uncited: P = Q .⊃. α↿P = α↿Q
  have k4 : Pr G Ax (α ↿ (T ↾ γ) ≐ ((α ↿ R).prod S) ↾ γ) := ofEqF _ _ (mkF (fc n3 (fc e5 f0)) (tyI (tyM _) (tyM _)) (by tauto5))
  have k5 : Pr G Ax (((α ↿ R).prod S) ↾ γ ≐ α ↿ (R.prod (S ↾ γ))) := ofEqF _ _ (mkF (fc n3 (fc e5 (fc e6 f0))) (tyI (tyM _) (tyM _)) (by tauto5))
  have k6 : Pr G Ax (α ↿ (R.prod (S ↾ γ)) ≐ ((α ↿ R).prod S) ↾ γ) := ofEqF _ _ (mkF (fc n3 (fc e5 (fc e6 f0))) (tyI (tyM _) (tyM _)) (by tauto5)) -- (∗35·24)
  have k7 : Pr G Ax (((α ↿ R).prod S) ↾ γ ≐ α ↿ (T ↾ γ)) := ofEqF _ _ (mkF (fc n3 (fc e5 f0)) (tyI (tyM _) (tyM _)) (by tauto5)) -- (∗35·25)
  exact s_and E2.cc k1 (s_and E2.cc k2 (s_and E2.cc k3 (s_and E2.cc k4 (s_and E2.cc k5 (s_and E2.cc k6 k7)))))
omit Ea Ec C2 in
/-- **∗35·354**: (R↾α) | S = R | α↿S. -/
theorem p35_354 : Pr G Ax ((R ↾ β).prod S ≐ R.prod (β ↿ S)) := eqAt _ _ fun x z hx hz => by
  have l2 : Pr G Ax (Th b ∊(R ↾ β) ∊S x z ≡ᶠ Th b ∊R ∊(β ↿ S) x z) := Th_iff hx hz (tyM _) (tyM S) (tyM R) (tyM _) E2.rich E2.cc fun y hy => by -- ∗35·101 . ∗35·1
    have o := ok2 (tyM S) hy hz
    exact by5 E2.cc [p35_101 (Ax := Ax) R β hx hy, p35_1 (Ax := Ax) β S hy hz]
  exact by5 E2.cc [p34_1 (Ax := Ax) (R ↾ β) S hx hz, l2, p34_1 (Ax := Ax) R (β ↿ S) hx hz] -- ∗34·1
omit Pa Pc E0 E1 Ea Ec C0 C1 C2 in
/-- The proof of ∗35·471 from line 3 on: if xRy . ySz .⊃. y ∈ K, then K = Λ .⊃. R | S = Λ̇. -/
theorem nullProd (K : Kls G (A1 b)) [RdC Ax K] (h : ∀ x y z, G x = some a → G y = some b → G z = some c → Pr G Ax (rat2 x y ∊R ⋏ rat2 y z ∊S ⊃ᶠ rat y ∊K)) : Pr G Ax (K ≐ 𝚲 ⊃ᶠ R.prod S ≐ 𝚲) := by
  have cc := E2.cc
  have l1 : ∀ x z, G x = some a → G z = some c → Pr G Ax (K ≐ 𝚲 ⊃ᶠ ∼ᶠ(rat2 x z ∊(R.prod S))) := fun x z hx hz => by
    have m1 := p34_1 (Ax := Ax) R S hx hz -- ∗34·1
    have t := ty_Th hx hz (tyM R) (tyM S)
    have m2 : Pr G Ax (Th b ∊R ∊S x z ⊃ᶠ .ex b ∊K) := .mp (gen0 E2.rich P1.pa.1 (u := (atx x ∊R ⋏ rat z ∊S) ⊃ᶠ ∊K) fun y hy => by
      show Pr G Ax (rat y (atx x ∊R ⋏ rat z ∊S) ⊃ᶠ rat y ∊K)
      rw [at_Th]; exact h x y z hx hy hz) (n10_28 (as := A1 b) E2.rich cc Pb.pa (p := atx x ∊R ⋏ rat z ∊S) t (tyM K)) -- ∗10·28
    have m3 : Pr G Ax (∃!ᶜ K ≡ᶠ .ex b ∊K) := p24_5 K -- ∗24·5
    exact by5 cc [m1, m2, m3, p24_51 (Ax := Ax) K] -- (1) . Transp . ∗24·51
  exact s_impT cc (genC2 E2.rich P2.pa.1 P2.pa.2.1 (u := ∼ᶠ∊(R.prod S)) (tyM (R.prod S)) (okE K 𝚲) l1) (s_iff1 cc (p25_15 (R.prod S))) -- ∗11·11·3 . ∗25·15
end Pr3

section Abbr
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [Q0 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Pc : PrA (A1 c)]
/-- α ∩ D‘R, D‘R ∩ α, β ∩ ᗡ‘R, ᗡ‘R ∩ β, by ∗22·02. -/
abbrev aD (Ax : RF → Prop) [Cal G Ax (A2 a b)] (α : Kls G (A1 a)) (R : Rl G a b) : Kls G (A1 a) := capDs α (ty_dV (mD (Ax := Ax)) R)
abbrev Da (Ax : RF → Prop) [Cal G Ax (A2 a b)] (R : Rl G a b) (α : Kls G (A1 a)) : Kls G (A1 a) := dsCap (ty_dV (mD (Ax := Ax)) R) α
abbrev aI (Ax : RF → Prop) [Cal G Ax (A2 a b)] (β : Kls G (A1 b)) (R : Rl G a b) : Kls G (A1 b) := capDs β (ty_dV (mI (Ax := Ax)) R)
abbrev Ia (Ax : RF → Prop) [Cal G Ax (A2 a b)] (R : Rl G a b) (β : Kls G (A1 b)) : Kls G (A1 b) := dsCap (ty_dV (mI (Ax := Ax)) R) β
/-- R↾D‘S, ᗡ‘R↿S, D‘R↑β, α↑ᗡ‘R, by ∗35·02·01·04, each description with the smallest scope. -/
abbrev rimD (Ax : RF → Prop) [Cal G Ax (A2 b c)] (R : Rl G a b) (S : Rl G b c) : Rl G a b := rimK (tyM R) (ty_xIn (ty_dV (mD (Ax := Ax)) S))
abbrev limI (Ax : RF → Prop) [Cal G Ax (A2 a b)] (R : Rl G a b) (S : Rl G b c) : Rl G b c := limK (ty_xIn (ty_dV (mI (Ax := Ax)) R)) (tyM S)
abbrev upD (Ax : RF → Prop) [Cal G Ax (A2 a b)] (R : Rl G a b) (γ : Kls G (A1 c)) : Rl G a c := upK (ty_xIn (ty_dV (mD (Ax := Ax)) R)) (tyM γ)
abbrev upI (Ax : RF → Prop) [Cal G Ax (A2 b c)] [PrA (A2 c b)] (α : Kls G (A1 a)) (S : Rl G b c) : Rl G a c := upK (tyM α) (ty_xIn (ty_dV (mI (Ax := Ax)) S))
end Abbr

section Nl
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [Q0 : PrA (A2 b a)] [Q1 : PrA (A2 c b)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Pc : PrA (A1 c)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b c)] [E2 : Cal G Ax (A2 a c)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Ec : Cal G Ax (A1 c)]
  [Y0 : PrA (Zs a a b)] [Z0 : PrA (Zs b a b)] [Y1 : PrA (Zs b b c)] [Z1 : PrA (Zs c b c)] [F0 : Cal G Ax (Zs a a b)] [H0 : Cal G Ax (Zs b a b)] [F1 : Cal G Ax (Zs b b c)] [H1 : Cal G Ax (Zs c b c)]
  [w0 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k0 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w0' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k0' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))]
  [w1 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := c))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := c))] [w1' : D11 (mI (G := G) (Ax := Ax) (a := b) (b := c))] [k1' : D1 (mI (G := G) (Ax := Ax) (a := b) (b := c))]
  [C0 : Cyl11 G Ax a b] [C1 : Cyl11 G Ax b c] [C2 : Cyl11 G Ax a c] [W : Prod11 G Ax a b c] (α : Kls G (A1 a)) (β : Kls G (A1 b)) (γ : Kls G (A1 c)) (P : Rl G a b) (R : Rl G b c) [r : RdC Ax P] [s : RdC Ax R]
omit Q1 Y1 Z1 F1 H1 w1 k1 w1' k1' s Ec C0 C2 in
/-- **∗35·471**: ᗡ‘P ∩ α = Λ .⊃. P | (α↿R) = Λ̇. -/
theorem p35_471 : Pr G Ax (Ia Ax P β ≐ 𝚲 ⊃ᶠ P.prod (β ↿ R) ≐ 𝚲) := by
  haveI := (iI (Ax := Ax) P).redR' β
  exact nullProd P (β ↿ R) (Ia Ax P β) fun x y z hx hy hz => by5 Eb.cc [p35_1 (Ax := Ax) β R hy hz, p33_14 (Ax := Ax) P hx hy, Aat (iI (Ax := Ax) P) β hy] -- ∗35·1 . ∗33·14 . ∗22·33
omit Q0 Y0 Z0 F0 H0 w0 k0 w0' k0' r Ea C1 C2 in
/-- **∗35·472**: D‘P ∩ α = Λ .⊃. (R↾α) | P = Λ̇. Nothing is printed. -/
theorem p35_472 : Pr G Ax (Da Ax R β ≐ 𝚲 ⊃ᶠ (P ↾ β).prod R ≐ 𝚲) := by
  haveI := (iD (Ax := Ax) R).redR' β
  exact nullProd (P ↾ β) R (Da Ax R β) fun x y z hx hy hz => by5 Eb.cc [p35_101 (Ax := Ax) P β hx hy, p33_14 (Ax := Ax) R hy hz, Aat (iD (Ax := Ax) R) β hy]
omit Q1 Y1 Z1 F1 H1 w1 k1 w1' k1' s C0 C2 in
/-- **∗35·473**: ᗡ‘P ∩ α = Λ .⊃. P | (α↿R↾β) = Λ̇. Nothing is printed. -/
theorem p35_473 : Pr G Ax (Ia Ax P β ≐ 𝚲 ⊃ᶠ P.prod (bim β R γ) ≐ 𝚲) := by
  haveI := (iI (Ax := Ax) P).redR' β
  exact nullProd P (bim β R γ) (Ia Ax P β) fun x y z hx hy hz => by5 Eb.cc [p35_102 (Ax := Ax) β R γ hy hz, p33_14 (Ax := Ax) P hx hy, Aat (iI (Ax := Ax) P) β hy]
omit Q0 Y0 Z0 F0 H0 w0 k0 w0' k0' r C1 C2 in
/-- **∗35·474**: D‘P ∩ β = Λ .⊃. (α↿R↾β) | P = Λ̇. Nothing is printed. -/
theorem p35_474 : Pr G Ax (Da Ax R β ≐ 𝚲 ⊃ᶠ (bim α P β).prod R ≐ 𝚲) := by
  haveI := (iD (Ax := Ax) R).redR' β
  exact nullProd (bim α P β) R (Da Ax R β) fun x y z hx hy hz => by5 Eb.cc [p35_102 (Ax := Ax) α P β hx hy, p33_14 (Ax := Ax) R hy hz, Aat (iD (Ax := Ax) R) β hy]
omit Q1 Ec Y1 Z1 F1 H1 w1 k1 w1' k1' C0 C2 in
/-- **∗35·48**: ᗡ‘P ⊂ α .⊃. P | (α↿R) = P | R. -/
theorem p35_48 : Pr G Ax (allN (A1 b) (xIn b (uI Ax P) ⊃ᶠ ∊β) ⊃ᶠ P.prod (β ↿ R) ≐ P.prod R) := by
  have oC : OK G (allN (A1 b) (xIn b (uI Ax P) ⊃ᶠ ∊β)) := allN_q Pb.pa (p := .imp _ _) ⟨(iI (Ax := Ax) P).tyx, tyM β⟩
  refine eqAtC _ _ oC fun x z hx hz => ?_ -- ∗11·11·3 . ∗21·43, uncited
  have l1 : Pr G Ax (allN (A1 b) (xIn b (uI Ax P) ⊃ᶠ ∊β) ⊃ᶠ (Th b ∊P ∊(β ↿ R) x z ≡ᶠ Th b ∊P ∊R x z)) := Th_iffC hx hz (tyM P) (tyM _) (tyM P) (tyM R) E2.rich E2.cc oC fun y hy => by -- ∗10·281
    have o := ok2 (tyM R) hy hz
    exact by5 E2.cc [lAt (iI (Ax := Ax) P) β hy, p33_14 (Ax := Ax) P hx hy, p35_1 (Ax := Ax) β R hy hz] -- (1) . (2) . ∗10·311 . ∗35·1
  exact by5 E2.cc [l1, p34_1 (Ax := Ax) P (β ↿ R) hx hz, p34_1 (Ax := Ax) P R hx hz] -- ∗34·1
omit Q0 Ea Y0 Z0 F0 H0 w0 k0 w0' k0' C1 C2 in
/-- **∗35·481**: D‘R ⊂ β .⊃. (P↾β) | R = P | R. "Similar proof." -/
theorem p35_481 : Pr G Ax (allN (A1 b) (xIn b (uD Ax R) ⊃ᶠ ∊β) ⊃ᶠ (P ↾ β).prod R ≐ P.prod R) := by
  have oC : OK G (allN (A1 b) (xIn b (uD Ax R) ⊃ᶠ ∊β)) := allN_q Pb.pa (p := .imp _ _) ⟨(iD (Ax := Ax) R).tyx, tyM β⟩
  refine eqAtC _ _ oC fun x z hx hz => ?_
  have l1 : Pr G Ax (allN (A1 b) (xIn b (uD Ax R) ⊃ᶠ ∊β) ⊃ᶠ (Th b ∊(P ↾ β) ∊R x z ≡ᶠ Th b ∊P ∊R x z)) := Th_iffC hx hz (tyM _) (tyM R) (tyM P) (tyM R) E2.rich E2.cc oC fun y hy => by
    have o := ok2 (tyM P) hx hy
    exact by5 E2.cc [lAt (iD (Ax := Ax) R) β hy, p33_14 (Ax := Ax) R hy hz, p35_101 (Ax := Ax) P β hx hy]
  exact by5 E2.cc [l1, p34_1 (Ax := Ax) (P ↾ β) R hx hz, p34_1 (Ax := Ax) P R hx hz]
end Nl

/-! ## 4. Converses: ∗35·51 to ·53, ·84 -/

section Cn
variable [P0 : PrA (A2 a b)] [Q0 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [D0 : Cal G Ax (A2 b a)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [C0 : Cyl11 G Ax a b] [C1 : Cyl11 G Ax b a]
  [cn : Cnv11 G Ax a b] [cv : Conv11 G Ax a b] (α : Kls G (A1 a)) (β : Kls G (A1 b)) (R : Rl G a b)
omit Pa Pb Ea Eb C0 C1 in
/-- From x(Cnv‘K)y .≡. xLy to Cnv‘K = L: ∗11·11, and **∗21·43** for the description Cnv‘K, which needs **∗21·57**. Both are uncited in ∗35. -/
theorem cnvEq (K : Rl G a b) (L : Rl G b a) [RdC Ax K] [RdC Ax L] (k : ∀ x y, G x = some b → G y = some a → Pr G Ax (cnvAt K x y ≡ᶠ rat2 x y ∊L)) : Pr G Ax (CnvD K (isRel (A2 b a) L)) := by
  have h : Fa G Ax (A2 b a) (cnvM K ≡ᶠ ∊L) := gen2 E0.rich (tyI (ty_cnvM _) (tyM _)) fun x y hx hy => by
    show Pr G Ax (rat2 x y (cnvM K) ≡ᶠ _)
    rw [show rat2 x y (cnvM K) = cnvAt K x y from open_xDy (ty_cnvV _) x y]
    exact k x y hx hy
  exact by_iff E0.cc h.2 (put_43 (ty_cnvV K) (isCnv K) L)
omit Eb in
/-- **∗35·51**: Cnv‘(α↿R) = R̆↾α. -/
theorem p35_51 : Pr G Ax (CnvD (α ↿ R) (isRel (A2 b a) (R.cnv ↾ α))) := cnvEq _ _ fun x y hx hy =>
  by5 E0.cc [p31_131 (Ax := Ax) (α ↿ R) hx hy, p35_1 (Ax := Ax) α R hy hx, p31_11 (Ax := Ax) R hx hy, p35_101 (Ax := Ax) R.cnv α hx hy] -- ∗31·131 . ∗35·1 . ∗31·11 . ∗35·101
omit Ea in
/-- **∗35·52**: Cnv‘(R↾β) = β↿R̆. "Proof similar to that of ∗35·51." -/
theorem p35_52 : Pr G Ax (CnvD (R ↾ β) (isRel (A2 b a) (β ↿ R.cnv))) := cnvEq _ _ fun x y hx hy =>
  by5 E0.cc [p31_131 (Ax := Ax) (R ↾ β) hx hy, p35_101 (Ax := Ax) R β hy hx, p31_11 (Ax := Ax) R hx hy, p35_1 (Ax := Ax) β R.cnv hx hy]
/-- **∗35·53**: Cnv‘(α↿R↾β) = β↿R̆↾α. "Proof similar to that of ∗35·51." -/
theorem p35_53 : Pr G Ax (CnvD (bim α R β) (isRel (A2 b a) (bim β R.cnv α))) := cnvEq _ _ fun x y hx hy =>
  by5 E0.cc [p31_131 (Ax := Ax) (bim α R β) hx hy, p35_102 (Ax := Ax) α R β hy hx, p31_11 (Ax := Ax) R hx hy, p35_102 (Ax := Ax) β R.cnv α hx hy]
/-- **∗35·84** [∗35·103 . ∗31·131]: Cnv‘(α↑β) = β↑α. -/
theorem p35_84 : Pr G Ax (CnvD (α ⇑ β) (isRel (A2 b a) (β ⇑ α))) := cnvEq _ _ fun x y hx hy =>
  by5 E0.cc [p31_131 (Ax := Ax) (α ⇑ β) hx hy, p35_103 (Ax := Ax) α β hy hx, p35_103 (Ax := Ax) β α hx hy]
end Cn

/-! ## 5. Domains and converse domains -/

section Tools
variable [Pa : PrA (A1 a)] [Ea : Cal G Ax (A1 a)]
/-- From x ∈ (ια)(uα) .≡. px for names to every x: **∗10·11**. -/
theorem xinAll {u p : RF} (hu : TY G (rpush (cl (A1 a)) rnil) u) (hp : TY G (pushN (A1 a) rnil) p) (k : ∀ x, G x = some a → Pr G Ax (IotaS id (A1 a) u (inAt a x) ≡ᶠ rat x p)) : Fa G Ax (A1 a) (xIn a u ≡ᶠ p) :=
  ⟨tyI (ty_xIn hu) hp, gen0 Ea.rich Pa.pa.1 (u := xIn a u ≡ᶠ p) fun x hx => by
    show Pr G Ax (rat x (xIn a u) ≡ᶠ _)
    rw [open_xIn hu]; exact k x hx⟩
variable [P0 : PrA (A2 a b)] [Pc : PrA (A2 c d)] [Pb : PrA (A1 b)] [Ec : Cal G Ax (A2 c d)] (W : Mk G Ax a b c d) [w : D11 W] [k1 : D1 W] [Py : PrA (Zs a c d)] [Ey : Cal G Ax (Zs a c d)] (R S : Rl G c d) [r : RdC Ax R] [s : RdC Ax S]
/-- R = S .⊃. D‘R = D‘S, for D, ᗡ and C. PM pass this over. -/
theorem domEq : Pr G Ax (R ≐ S ⊃ᶠ IotaEq id (A1 a) (dV W R) (dV W S)) := by
  have I := dIs (Ax := Ax) W R; have J := dIs (Ax := Ax) W S
  exact s_impT Ea.cc (K_ext W R S) (s_impT Ea.cc (lnI (fc (d13 W R) (fc (d13 W S) f0)) (tyI (W.K R).ty (W.K S).ty) (tyI I.tyx J.tyx) (by tauto5)) (s_iff2 Ea.cc (I.eq43 J)))
omit Py Ey in
/-- D‘R = Λ .≡. R = Λ̇, from ∃!D‘R .≡. ∃̇!R by Transp, ∗24·51 and ∗25·51: **∗33·241**, for an R between terms of any two types. -/
theorem h241 {u : RF} {q : Kls G (A1 a)} (I : Is Ax u q) (h : Pr G Ax (.ex a (xIn a u) ≡ᶠ ∃!ᶜ R)) : Pr G Ax (IotaS id (A1 a) u (isK (𝚲 : Kls G (A1 a))) ≡ᶠ R ≐ 𝚲) := by
  have k1 := I.nul; have k2 := p24_51 (Ax := Ax) R
  exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin1 Ea.cc h fun _ => lin0 (by sig) (by prop)
omit P0 Pc Pb Ec Py Ey r s in
/-- α ⊂ (ια)(uα) .⊃. (ια)(wα) = α, if (ια)(wα) = α ∩ (ια)(uα): **∗22·621**. -/
theorem sub621 {u w' : RF} {q r : Kls G (A1 a)} (I : Is Ax u q) (J : Is Ax w' r) (α : Kls G (A1 a)) [RdC Ax α] (h : Fa G Ax (A1 a) (xIn a w' ≡ᶠ ∊(capDs α I.ty))) : Pr G Ax (allN (A1 a) (∊α ⊃ᶠ xIn a u) ⊃ᶠ IotaS id (A1 a) w' (isK α)) := by
  have l1 : Pr G Ax (allN (A1 a) (∊α ⊃ᶠ xIn a u) ⊃ᶠ α ⋐ q) := lnI (fc I.mem f0) ⟨tyM α, I.tyx⟩ (q := ∊α ⊃ᶠ ∊q) ⟨tyM α, tyM q⟩ (by tauto5)
  have l2 : Pr G Ax (α ⋐ q ≡ᶠ α ∩ᶜ q ≐ α) := k22_621 α q -- ∗22·621
  have l3 : Pr G Ax (α ∩ᶜ q ≐ α ⊃ᶠ allN (A1 a) (xIn a w' ≡ᶠ ∊α)) := s_impT Ea.cc (s_iff1 Ea.cc (k20_43 (α ∩ᶜ q) α)) (lnI (fc h (fc (I.capDs33 α) (fc I.mem (fc (fcap α q) f0)))) (tyI (tyM _) (tyM _)) (tyI J.tyx (tyM α)) (by tauto5))
  exact s_impT Ea.cc l1 (s_impT Ea.cc (s_iff1 Ea.cc l2) (s_impT Ea.cc l3 (s_iff2 Ea.cc (J.eqK α))))
omit P0 Pc Pb Ec Py Ey r s in
/-- (ια)(wα) = (ια)(uα) .⊃. (ια)(uα) ⊂ α, under the same condition: **∗22·621**, with ∗22·51. -/
theorem eq621 {u w' : RF} {q r : Kls G (A1 a)} (I : Is Ax u q) (J : Is Ax w' r) (α : Kls G (A1 a)) (h : Fa G Ax (A1 a) (xIn a w' ≡ᶠ ∊(capDs α I.ty))) : Pr G Ax (IotaEq id (A1 a) w' u ⊃ᶠ allN (A1 a) (xIn a u ⊃ᶠ ∊α)) := by
  haveI := I.red
  have l1 : Pr G Ax (IotaEq id (A1 a) w' u ⊃ᶠ q ∩ᶜ α ≐ q) := s_impT Ea.cc (s_iff1 Ea.cc (J.eq43 I)) (s_impT Ea.cc (lnI (fc h (fc (I.capDs33 α) (fc I.mem (fc (fcap q α) f0)))) (tyI J.tyx I.tyx) (q := ∊(q ∩ᶜ α) ≡ᶠ ∊q) (tyI (tyM _) (tyM _)) (by tauto5)) (s_iff2 Ea.cc (k20_43 (q ∩ᶜ α) q))) -- uncited: ∗22·51
  have l2 : Pr G Ax (q ⋐ α ≡ᶠ q ∩ᶜ α ≐ q) := k22_621 q α -- ∗22·621
  exact s_impT Ea.cc l1 (s_impT Ea.cc (s_iff2 Ea.cc l2) (lnI (fc I.mem f0) (p := ∊q ⊃ᶠ ∊α) ⟨tyM q, tyM α⟩ ⟨I.tyx, tyM α⟩ (by tauto5)))
end Tools

section Dom
variable [P0 : PrA (A2 a b)] [Q0 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Y0 : PrA (Zs a a b)] [Z0 : PrA (Zs b a b)] [F0 : Cal G Ax (Zs a a b)] [H0 : Cal G Ax (Zs b a b)]
  [w0 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k0 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w0' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k0' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))]
  [C : Cyl11 G Ax a b] (α : Kls G (A1 a)) (R S : Rl G a b) (β : Kls G (A1 b)) [r : RdC Ax R]
omit Q0 Eb Z0 H0 w0' k0' C in
/-- "D‘R ⊂ α" and "ᗡ‘R ⊂ β" are propositions. -/
theorem okDs : OK G (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α)) := allN_q Pa.pa (p := .imp _ _) ⟨(iD (Ax := Ax) R).tyx, tyM α⟩
omit Ea Y0 F0 w0 k0 C in
theorem okIs : OK G (allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β)) := allN_q Pb.pa (p := .imp _ _) ⟨(iI (Ax := Ax) R).tyx, tyM β⟩
/-- **∗35·35**: α↿R = (α ∩ D‘R)↿R. -/
theorem p35_35 : Pr G Ax (α ↿ R ≐ aD Ax α R ↿ R) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_1 (Ax := Ax) α R hx hy, p33_14 (Ax := Ax) R hx hy, aAt (iD (Ax := Ax) R) α hx, p35_1 (Ax := Ax) (aD Ax α R) R hx hy] -- ∗35·1 . ∗33·14 . ∗22·33 . ∗35·1
/-- **∗35·351**: R↾β = R↾(β ∩ ᗡ‘R). "Proof as in ∗35·35." -/
theorem p35_351 : Pr G Ax (R ↾ β ≐ R ↾ aI Ax β R) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_101 (Ax := Ax) R β hx hy, p33_14 (Ax := Ax) R hx hy, aAt (iI (Ax := Ax) R) β hy, p35_101 (Ax := Ax) R (aI Ax β R) hx hy]
/-- **∗35·352**: α↿R↾β = (α ∩ D‘R)↿R↾(β ∩ ᗡ‘R). "Proof as in ∗35·35." -/
theorem p35_352 : Pr G Ax (bim α R β ≐ bim (aD Ax α R) R (aI Ax β R)) := eqAt _ _ fun x y hx hy =>
  by5 E0.cc [p35_102 (Ax := Ax) α R β hx hy, p33_14 (Ax := Ax) R hx hy, aAt (iD (Ax := Ax) R) α hx, aAt (iI (Ax := Ax) R) β hy, p35_102 (Ax := Ax) (aD Ax α R) R (aI Ax β R) hx hy]
/-- **∗35·451**: D‘R ⊂ α .⊃. α↿R = R. -/
theorem p35_451 : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α) ⊃ᶠ α ↿ R ≐ R) := eqAtC _ _ (okDs α R) fun x y hx hy => -- ∗11·11·3 . ∗21·43, uncited
  by5 E0.cc [lAt (iD (Ax := Ax) R) α hx, p33_14 (Ax := Ax) R hx hy, p35_1 (Ax := Ax) α R hx hy] -- (1), (2) . ∗35·1
/-- **∗35·452**: ᗡ‘R ⊂ β .⊃. R↾β = R. "Similar proof." -/
theorem p35_452 : Pr G Ax (allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β) ⊃ᶠ R ↾ β ≐ R) := eqAtC _ _ (okIs R β) fun x y hx hy =>
  by5 E0.cc [lAt (iI (Ax := Ax) R) β hy, p33_14 (Ax := Ax) R hx hy, p35_101 (Ax := Ax) R β hx hy]
/-- **∗35·453**: D‘R ⊂ α .⊃. α↿R↾β = R↾β. "Similar proof." -/
theorem p35_453 : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α) ⊃ᶠ bim α R β ≐ R ↾ β) := eqAtC _ _ (okDs α R) fun x y hx hy =>
  by5 E0.cc [lAt (iD (Ax := Ax) R) α hx, p33_14 (Ax := Ax) R hx hy, p35_102 (Ax := Ax) α R β hx hy, p35_101 (Ax := Ax) R β hx hy]
/-- **∗35·454**: ᗡ‘R ⊂ β .⊃. α↿R↾β = α↿R. "Similar proof." -/
theorem p35_454 : Pr G Ax (allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β) ⊃ᶠ bim α R β ≐ α ↿ R) := eqAtC _ _ (okIs R β) fun x y hx hy =>
  by5 E0.cc [lAt (iI (Ax := Ax) R) β hy, p33_14 (Ax := Ax) R hx hy, p35_102 (Ax := Ax) α R β hx hy, p35_1 (Ax := Ax) α R hx hy]
omit Q0 Eb Z0 H0 w0' k0' in
/-- x ∈ D‘(α↿R) .≡. x ∈ α . x ∈ D‘R, the first five lines of ∗35·61. -/
theorem l61 {x : Nat} (hx : G x = some a) : Pr G Ax (DoD (mD (Ax := Ax)) (α ↿ R) (inAt a x) ≡ᶠ rat x ∊α ⋏ DoD (mD (Ax := Ax)) R (inAt a x)) := by
  have l2 : Pr G Ax (.ex b ((α ↿ R).xat x) ≡ᶠ rat x ∊α ⋏ .ex b (R.xat x)) := exPull Ea.rich Ea.cc P0.pa.2.1 (qrat_ok hx (tyM α)) (ty_xat (α ↿ R) hx) (ty_xat R hx) fun y hy => p35_1 α R hx hy -- ∗35·1 . ∗10·35
  exact by5 Ea.cc [p33_13 (Ax := Ax) (α ↿ R) hx, l2, p33_13 (Ax := Ax) R hx] -- ∗33·13
omit Q0 Eb Z0 H0 w0' k0' in
/-- **∗35·61**: D‘(α↿R) = α ∩ D‘R; first as x ∈ D‘(α↿R) .≡ₓ. x ∈ α ∩ D‘R. -/
theorem f61 : Fa G Ax (A1 a) (xIn a (uD Ax (α ↿ R)) ≡ᶠ ∊(aD Ax α R)) := xinAll (iD (Ax := Ax) (α ↿ R)).ty (tyM _) fun x hx => by
  have l1 : Pr G Ax (DoD (mD (Ax := Ax)) (α ↿ R) (inAt a x) ≡ᶠ rat x ∊(aD Ax α R)) := by5 Ea.cc [l61 (Ax := Ax) α R hx, aAt (iD (Ax := Ax) R) α hx] -- ∗22·33
  exact l1
omit Q0 Eb Z0 H0 w0' k0' in
theorem p35_61 : Pr G Ax (DoD (mD (Ax := Ax)) (α ↿ R) (isK (aD Ax α R))) := haveI := (iD (Ax := Ax) R).redR α; (iD (Ax := Ax) (α ↿ R)).ofF (f61 α R) -- ∗10·11 . ∗20·43
omit Ea Y0 F0 w0 k0 in
/-- **∗35·64**: ᗡ‘(R↾β) = β ∩ ᗡ‘R. "Proof as in ∗35·61." -/
theorem l64 {y : Nat} (hy : G y = some b) : Pr G Ax (DoD (mI (Ax := Ax)) (R ↾ β) (inAt b y) ≡ᶠ rat y ∊β ⋏ DoD (mI (Ax := Ax)) R (inAt b y)) := by
  have l2 : Pr G Ax (.ex a ((R ↾ β).yat y) ≡ᶠ rat y ∊β ⋏ .ex a (R.yat y)) := exPull Eb.rich Eb.cc P0.pa.1 (qrat_ok hy (tyM β)) (ty_yat (R ↾ β) hy) (ty_yat R hy) fun x hx => by
    rw [yat_xy, yat_xy]
    have o := ok2 (tyM R) hx hy
    exact by5 Eb.cc [p35_101 (Ax := Ax) R β hx hy]
  exact by5 Eb.cc [p33_131 (Ax := Ax) (R ↾ β) hy, l2, p33_131 (Ax := Ax) R hy]
omit Ea Y0 F0 w0 k0 in
theorem f64 : Fa G Ax (A1 b) (xIn b (uI Ax (R ↾ β)) ≡ᶠ ∊(aI Ax β R)) := xinAll (iI (Ax := Ax) (R ↾ β)).ty (tyM _) fun y hy => by
  have l1 : Pr G Ax (DoD (mI (Ax := Ax)) (R ↾ β) (inAt b y) ≡ᶠ rat y ∊(aI Ax β R)) := by5 Eb.cc [l64 (Ax := Ax) R β hy, aAt (iI (Ax := Ax) R) β hy]
  exact l1
omit Ea Y0 F0 w0 k0 in
theorem p35_64 : Pr G Ax (DoD (mI (Ax := Ax)) (R ↾ β) (isK (aI Ax β R))) := haveI := (iI (Ax := Ax) R).redR β; (iI (Ax := Ax) (R ↾ β)).ofF (f64 R β)
omit Q0 Eb Z0 H0 w0' k0' in
/-- **∗35·62** [∗35·61 . ∗22·621]: α ⊂ D‘R .⊃. D‘(α↿R) = α. -/
theorem p35_62 [RdC Ax α] : Pr G Ax (allN (A1 a) (∊α ⊃ᶠ xIn a (uD Ax R)) ⊃ᶠ DoD (mD (Ax := Ax)) (α ↿ R) (isK α)) := sub621 (iD (Ax := Ax) R) (iD (Ax := Ax) (α ↿ R)) α (f61 α R)
omit Ea Y0 F0 w0 k0 in
/-- **∗35·65** [∗35·64 . ∗22·621]: β ⊂ ᗡ‘R .⊃. ᗡ‘(R↾β) = β. -/
theorem p35_65 [RdC Ax β] : Pr G Ax (allN (A1 b) (∊β ⊃ᶠ xIn b (uI Ax R)) ⊃ᶠ DoD (mI (Ax := Ax)) (R ↾ β) (isK β)) := sub621 (iI (Ax := Ax) R) (iI (Ax := Ax) (R ↾ β)) β (f64 R β)
/-- **∗35·63**: D‘R ⊂ α .≡. α↿R = R. -/
theorem p35_63 : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α) ≡ᶠ α ↿ R ≐ R) := by
  have l1 : Pr G Ax (α ↿ R ≐ R ⊃ᶠ allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α)) := s_impT Ea.cc (domEq mD (α ↿ R) R) (eq621 (iD (Ax := Ax) R) (iD (Ax := Ax) (α ↿ R)) α (f61 α R)) -- (1): ∗35·61 . ∗22·621
  exact by5 Ea.cc [l1, p35_451 (Ax := Ax) α R] -- (1) . ∗35·451
/-- **∗35·66**: ᗡ‘R ⊂ β .≡. R↾β = R. "Proof as in ∗35·63." -/
theorem p35_66 : Pr G Ax (allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β) ≡ᶠ R ↾ β ≐ R) := by
  have l1 : Pr G Ax (R ↾ β ≐ R ⊃ᶠ allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β)) := s_impT Eb.cc (domEq mI (R ↾ β) R) (eq621 (iI (Ax := Ax) R) (iI (Ax := Ax) (R ↾ β)) β (f64 R β))
  exact by5 Eb.cc [l1, p35_452 (Ax := Ax) R β]
omit Q0 Eb Z0 H0 w0' k0' C in
/-- **∗33·241** for D and ᗡ, x and y being of any two types. -/
theorem h241D : Pr G Ax (DoD (mD (Ax := Ax)) R (isK (𝚲 : Kls G (A1 a))) ≡ᶠ R ≐ 𝚲) := h241 R (iD (Ax := Ax) R) (h24_1 R)
omit Ea Y0 F0 w0 k0 C in
theorem h241I : Pr G Ax (DoD (mI (Ax := Ax)) R (isK (𝚲 : Kls G (A1 b))) ≡ᶠ R ≐ 𝚲) := h241 R (iI (Ax := Ax) R) (h24_2 R)
omit Q0 Eb Z0 H0 w0' k0' in
/-- **∗35·641** [∗35·61 . ∗33·241]: α ∩ D‘R = Λ .⊃. α↿R = Λ̇. -/
theorem p35_641 : Pr G Ax (aD Ax α R ≐ 𝚲 ⊃ᶠ α ↿ R ≐ 𝚲) := by
  haveI := (iD (Ax := Ax) R).redR α
  have l1 : Pr G Ax (aD Ax α R ≐ 𝚲 ⊃ᶠ DoD (mD (Ax := Ax)) (α ↿ R) (isK (𝚲 : Kls G (A1 a)))) := s_impT Ea.cc (s_iff1 Ea.cc (k20_43 (aD Ax α R) 𝚲)) (s_impT Ea.cc (lnI (fc (f61 α R) f0) (tyI (tyM _) (tyM _)) (q := xIn a (uD Ax (α ↿ R)) ≡ᶠ ∊(𝚲 : Kls G (A1 a))) (tyI (iD (Ax := Ax) (α ↿ R)).tyx (tyM _)) (by tauto5)) (s_iff2 Ea.cc ((iD (Ax := Ax) (α ↿ R)).eqK 𝚲)))
  exact s_impT Ea.cc l1 (s_iff1 Ea.cc (h241D (α ↿ R)))
omit Ea Y0 F0 w0 k0 in
/-- **∗35·642** [∗35·64 . ∗33·241]: α ∩ ᗡ‘R = Λ .⊃. R↾α = Λ̇. -/
theorem p35_642 : Pr G Ax (aI Ax β R ≐ 𝚲 ⊃ᶠ R ↾ β ≐ 𝚲) := by
  haveI := (iI (Ax := Ax) R).redR β
  have l1 : Pr G Ax (aI Ax β R ≐ 𝚲 ⊃ᶠ DoD (mI (Ax := Ax)) (R ↾ β) (isK (𝚲 : Kls G (A1 b)))) := s_impT Eb.cc (s_iff1 Eb.cc (k20_43 (aI Ax β R) 𝚲)) (s_impT Eb.cc (lnI (fc (f64 R β) f0) (tyI (tyM _) (tyM _)) (q := xIn b (uI Ax (R ↾ β)) ≡ᶠ ∊(𝚲 : Kls G (A1 b))) (tyI (iI (Ax := Ax) (R ↾ β)).tyx (tyM _)) (by tauto5)) (s_iff2 Eb.cc ((iI (Ax := Ax) (R ↾ β)).eqK 𝚲)))
  exact s_impT Eb.cc l1 (s_iff1 Eb.cc (h241I (R ↾ β)))
omit Q0 Eb Z0 H0 w0' k0' in
/-- **∗35·643** [∗35·641·42]: α ∩ D‘R = Λ .⊃. α↿(R ⊍ S) = α↿S. -/
theorem p35_643 : Pr G Ax (aD Ax α R ≐ 𝚲 ⊃ᶠ α ↿ (R ∪ᶜ S) ≐ α ↿ S) := by
  have l1 := p35_641 (Ax := Ax) α R; have l2 := p35_42 (Ax := Ax) α R S -- ∗35·641·42
  have l3 := p25_36 (Ax := Ax) (α ↿ R) (α ↿ S) -- uncited: ∗25·36
  have l4 := eqJoin (Ax := Ax) (α ↿ (R ∪ᶜ S)) ((α ↿ R) ∪ᶜ (α ↿ S)) (α ↿ S) -- uncited: ∗21·22
  exact by5 Ea.cc [l1, l2, l3, l4]
omit Ea Y0 F0 w0 k0 in
/-- **∗35·644** [∗35·642·421]: α ∩ ᗡ‘R = Λ .⊃. (R ⊍ S)↾α = S↾α. -/
theorem p35_644 : Pr G Ax (aI Ax β R ≐ 𝚲 ⊃ᶠ (R ∪ᶜ S) ↾ β ≐ S ↾ β) := by
  have l1 := p35_642 (Ax := Ax) R β; have l2 := p35_421 (Ax := Ax) R S β
  have l3 := p25_36 (Ax := Ax) (R ↾ β) (S ↾ β)
  have l4 := eqJoin (Ax := Ax) ((R ∪ᶜ S) ↾ β) ((R ↾ β) ∪ᶜ (S ↾ β)) (S ↾ β)
  exact by5 Eb.cc [l1, l2, l3, l4]
/-- **∗35·75**: Λ↿R = R↾Λ = Λ↿R↾β = α↿R↾Λ = Λ̇. -/
theorem p35_75 : Pr G Ax ((𝚲 : Kls G (A1 a)) ↿ R ≐ R ↾ (𝚲 : Kls G (A1 b)) ⋏ R ↾ (𝚲 : Kls G (A1 b)) ≐ bim 𝚲 R β ⋏ bim 𝚲 R β ≐ bim α R 𝚲 ⋏ bim α R 𝚲 ≐ 𝚲) := by
  let L : Kls G (A1 a) := 𝚲; let M : Kls G (A1 b) := 𝚲; let N : Rl G a b := 𝚲
  have n1 : Fa G Ax (A1 a) (∼ᶠ∊L) := ⟨tyM L, p24_105⟩; have n2 : Fa G Ax (A1 b) (∼ᶠ∊M) := ⟨tyM M, p24_105⟩
  have m1 : Pr G Ax (DoD (mD (Ax := Ax)) (L ↿ R) (isK L)) := (iD (Ax := Ax) (L ↿ R)).ofF (mkF (fc (f61 L R) (fc ((iD (Ax := Ax) R).capDs33 L) (fc n1 f0))) (tyI (iD (Ax := Ax) (L ↿ R)).tyx (tyM L)) (by tauto5)) -- ∗35·61; uncited: ∗24·23, ∗22·51
  have m2 : Pr G Ax (DoD (mI (Ax := Ax)) (R ↾ M) (isK M)) := (iI (Ax := Ax) (R ↾ M)).ofF (mkF (fc (f64 R M) (fc ((iI (Ax := Ax) R).capDs33 M) (fc n2 f0))) (tyI (iI (Ax := Ax) (R ↾ M)).tyx (tyM M)) (by tauto5)) -- ∗35·64
  have l1 : Pr G Ax (L ↿ R ≐ N) := iff_mp' Ea.cc m1 (iff_comm' Ea.cc (h241D (L ↿ R))) -- (1): ∗33·241
  have l2 : Pr G Ax (R ↾ M ≐ N) := iff_mp' Ea.cc m2 (iff_comm' Ea.cc (h241I (R ↾ M))) -- (2)
  have g1 := eqF (Ax := Ax) _ _ (l21_1 L R β); have g2 := eqF (Ax := Ax) _ _ (l21_2 α R M) -- ∗35·21
  have o1 : Fa G Ax (A2 a b) (∊((L ↿ R) ↾ β) ⊃ᶠ ∊(L ↿ R)) := ⟨⟨tyM _, tyM _⟩, p35_441 (L ↿ R) β⟩ -- ∗35·441
  have o2 : Fa G Ax (A2 a b) (∊(α ↿ (R ↾ M)) ⊃ᶠ ∊(R ↾ M)) := ⟨⟨tyM _, tyM _⟩, p35_44 α (R ↾ M)⟩ -- ∗35·44
  have l3 : Pr G Ax (bim L R β ≐ N) := .mp l1 (nulLe (L ↿ R) (bim L R β) (mkF (fc g1 (fc o1 f0)) ⟨tyM _, tyM _⟩ (by tauto5))) -- (3): (1) . ∗25·13; uncited: ∗23·54, to put ∗35·21 into ∗35·441
  have l4 : Pr G Ax (bim α R M ≐ N) := .mp l2 (nulLe (R ↾ M) (bim α R M) (mkF (fc g2 (fc o2 f0)) ⟨tyM _, tyM _⟩ (by tauto5))) -- (4): (2) . ∗25·13
  have t : ∀ (K K' : Rl G a b) [RdC Ax K] [RdC Ax K'], Pr G Ax (K ≐ N) → Pr G Ax (K' ≐ N) → Pr G Ax (K ≐ K') := fun K K' _ _ h h' => by5 E0.cc [h, h', eqTurn (Ax := Ax) K' N, eqJoin (Ax := Ax) K N K'] -- uncited: ∗21·21·22
  exact s_and E0.cc (t _ _ l1 l2) (s_and E0.cc (t _ _ l2 l3) (s_and E0.cc (t _ _ l3 l4) l4)) -- (1) . (2) . (3) . (4)
/-- **∗35·83**: D‘R ⊂ α . ᗡ‘R ⊂ β .≡. R ⋐ α↑β. -/
theorem p35_83 : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α) ⋏ allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β) ≡ᶠ R ⋐ α ⇑ β) := by
  have l2 : Pr G Ax (allN (A1 a) (xIn a (uD Ax R) ⊃ᶠ ∊α) ⋏ allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β) ⊃ᶠ R ⋐ α ⇑ β) := leAtC _ _ ⟨okDs α R, okIs R β⟩ fun x y hx hy => -- (2) . ∗11·11·3
    by5 E0.cc [p33_14 (Ax := Ax) R hx hy, lAt (iD (Ax := Ax) R) α hx, lAt (iI (Ax := Ax) R) β hy, p35_103 (Ax := Ax) α β hx hy] -- (1): ∗33·14 . ∗22·46; Comm . ∗35·103
  have t0 := tyM R; have t1 : TY G (pushN (A2 a b) rnil) (rshift ∊α) := q_shift (tyM α) b; have t2 : TY G (pushN (A2 a b) rnil) ∊β := q_more (tyM β) _
  have m1 : Pr G Ax (R ⋐ α ⇑ β ⊃ᶠ allN (A2 a b) (∊R ⊃ᶠ rshift ∊α)) := lnI (fc (f35_103 α β) f0) (p := ∊R ⊃ᶠ ∊(α ⇑ β)) ⟨t0, tyM _⟩ ⟨t0, t1⟩ (by tauto5) -- ∗35·103; then each half by itself, by ∗3·26 under (x,y) (∗11·32), and not ∗11·391
  have m2 : Pr G Ax (R ⋐ α ⇑ β ⊃ᶠ allN (A2 a b) (∊R ⊃ᶠ ∊β)) := lnI (fc (f35_103 α β) f0) (p := ∊R ⊃ᶠ ∊(α ⇑ β)) ⟨t0, tyM _⟩ ⟨t0, t2⟩ (by tauto5) -- the other half, by ∗3·27
  exact by5 E0.cc [l2, m1, m2, p33_35 (Ax := Ax) R α, p33_351 (Ax := Ax) R β] -- (3): ∗33·35·351; (2) . (3)
omit Q0 Z0 H0 w0' k0' in
/-- **∗35·85**: ∃!β .⊃. D‘(α↑β) = α. -/
theorem p35_85 [RdC Ax α] : Pr G Ax (∃!ᶜ β ⊃ᶠ DoD (mD (Ax := Ax)) (α ⇑ β) (isK α)) := by
  have I := iD (Ax := Ax) (α ⇑ β)
  refine s_impT Ea.cc (genC Ea.rich Pa.pa.1 (okX β) (u := xIn a (uD Ax (α ⇑ β)) ≡ᶠ ∊α) (tyI I.tyx (tyM α)) fun x hx => ?_) (s_iff2 Ea.cc (I.eqK α)) -- ∗10·11·21 . ∗20·43, uncited
  show Pr G Ax (_ ⊃ᶠ (rat x (xIn a (uD Ax (α ⇑ β))) ≡ᶠ rat x ∊α))
  rw [open_xIn I.ty]
  have l1 : Pr G Ax (.ex b ((α ⇑ β).xat x) ≡ᶠ rat x ∊α ⋏ .ex b ∊β) := exPull Ea.rich Ea.cc P0.pa.2.1 (qrat_ok hx (tyM α)) (ty_xat (α ⇑ β) hx) (tyM β) fun y hy => p35_103 α β hx hy -- ∗35·103 . ∗10·281·35
  have l2 : Pr G Ax (∃!ᶜ β ≡ᶠ .ex b ∊β) := p24_5 β -- ∗24·5
  have l3 : Pr G Ax (IotaS id (A1 a) (uD Ax (α ⇑ β)) (inAt a x) ≡ᶠ .ex b ((α ⇑ β).xat x)) := p33_13 (Ax := Ax) (α ⇑ β) hx -- ∗33·13
  exact by5 Ea.cc [l1, l2, l3]
omit Y0 F0 w0 k0 in
/-- **∗35·86**: ∃!α .⊃. ᗡ‘(α↑β) = β. "Similar proof." -/
theorem p35_86 [RdC Ax β] : Pr G Ax (∃!ᶜ α ⊃ᶠ DoD (mI (Ax := Ax)) (α ⇑ β) (isK β)) := by
  have I := iI (Ax := Ax) (α ⇑ β)
  refine s_impT Eb.cc (genC Eb.rich Pb.pa.1 (okX α) (u := xIn b (uI Ax (α ⇑ β)) ≡ᶠ ∊β) (tyI I.tyx (tyM β)) fun y hy => ?_) (s_iff2 Eb.cc (I.eqK β))
  show Pr G Ax (_ ⊃ᶠ (rat y (xIn b (uI Ax (α ⇑ β))) ≡ᶠ rat y ∊β))
  rw [open_xIn I.ty]
  have l1 : Pr G Ax (.ex a ((α ⇑ β).yat y) ≡ᶠ rat y ∊β ⋏ .ex a ∊α) := exPull Eb.rich Eb.cc P0.pa.1 (qrat_ok hy (tyM β)) (ty_yat (α ⇑ β) hy) (tyM α) fun x hx => by
    rw [yat_xy]; exact by5 Eb.cc [p35_103 (Ax := Ax) α β hx hy]
  have l2 : Pr G Ax (∃!ᶜ α ≡ᶠ .ex a ∊α) := p24_5 α
  have l3 : Pr G Ax (IotaS id (A1 b) (uI Ax (α ⇑ β)) (inAt b y) ≡ᶠ .ex a ((α ⇑ β).yat y)) := p33_131 (Ax := Ax) (α ⇑ β) hy
  exact by5 Eb.cc [l1, l2, l3]
omit Q0 Y0 Z0 F0 H0 w0 k0 w0' k0' in
/-- **∗35·87**: ∃̇!(α↑β) .≡. ∃!α . ∃!β. -/
theorem p35_87 : Pr G Ax (∃!ᶜ (α ⇑ β) ≡ᶠ ∃!ᶜ α ⋏ ∃!ᶜ β) := by
  have l1 : Pr G Ax (∃!ᶜ (α ⇑ β) ≡ᶠ .ex a (.ex b (rshift ∊α ⋏ ∊β))) := n10_281 (as := A2 a b) E0.rich E0.cc P0.pa (tyM (α ⇑ β)) (q := rshift ∊α ⋏ ∊β) ⟨q_shift (tyM α) b, q_more (tyM β) _⟩ (f35_103 α β).2 -- ∗35·103
  have l2 := n11_54 (Ax := Ax) E0.rich E0.cc P0.pa.1 P0.pa.2.1 (tyM α) (tyM β) -- ∗11·54
  have l3 : Pr G Ax (∃!ᶜ α ≡ᶠ .ex a ∊α) := p24_5 α; have l4 : Pr G Ax (∃!ᶜ β ≡ᶠ .ex b ∊β) := p24_5 β -- ∗24·5
  exact by5 E0.cc [l1, l2, l3, l4]
omit Q0 Y0 Z0 F0 H0 w0 k0 w0' k0' in
/-- **∗35·88** [∗35·87 . Transp . ∗24·51 . ∗25·51]: α↑β = Λ̇ .≡: α = Λ .∨. β = Λ. -/
theorem p35_88 [RdC Ax α] [RdC Ax β] : Pr G Ax (α ⇑ β ≐ 𝚲 ≡ᶠ α ≐ 𝚲 ⋎ β ≐ 𝚲) := by
  have o : OK G (α ≐ 𝚲 ⋎ β ≐ 𝚲) := ⟨okE α 𝚲, okE β 𝚲⟩
  exact by5 E0.cc [p35_87 (Ax := Ax) α β, p24_51 (Ax := Ax) α, p24_51 (Ax := Ax) β, p25_51 (Ax := Ax) (α ⇑ β)]
end Dom

/-! ## 6. Domains of products, products of the relations α↑β -/

section Dp
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 a c)] [Q0 : PrA (A2 b a)] [Q1 : PrA (A2 c b)] [Q2 : PrA (A2 c a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Pc : PrA (A1 c)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b c)] [E2 : Cal G Ax (A2 a c)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [Ec : Cal G Ax (A1 c)]
  [Y0 : PrA (Zs a a b)] [Z0 : PrA (Zs b a b)] [Y1 : PrA (Zs b b c)] [Z1 : PrA (Zs c b c)] [Y2 : PrA (Zs a a c)] [Z2 : PrA (Zs c a c)] [F0 : Cal G Ax (Zs a a b)] [H0 : Cal G Ax (Zs b a b)] [F1 : Cal G Ax (Zs b b c)] [H1 : Cal G Ax (Zs c b c)] [F2 : Cal G Ax (Zs a a c)] [H2 : Cal G Ax (Zs c a c)]
  [w0 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k0 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w0' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k0' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))]
  [w1 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := c))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := c))] [w1' : D11 (mI (G := G) (Ax := Ax) (a := b) (b := c))] [k1' : D1 (mI (G := G) (Ax := Ax) (a := b) (b := c))]
  [w2 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := c))] [k2 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := c))] [w2' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := c))] [k2' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := c))]
  [C0 : Cyl11 G Ax a b] [C1 : Cyl11 G Ax b c] [C2 : Cyl11 G Ax a c] [W : Prod11 G Ax a b c] (α : Kls G (A1 a)) (β : Kls G (A1 b)) (γ : Kls G (A1 c)) (R : Rl G a b) (S : Rl G b c) [r : RdC Ax R] [s : RdC Ax S]
omit P2 Q0 Q1 Q2 E2 Ea Ec Y0 Z0 Z1 Y2 Z2 F0 H0 H1 F2 H2 w0 k0 w0' k0' w1' k1' w2 k2 w2' k2' C1 C2 W r in
/-- ∗12·11 at R↾D‘S, ᗡ‘R↿S, D‘R↑γ and α↑ᗡ‘S, from ∗12·11 for classes, by ∗20·57. -/
theorem rdRimD : RdC Ax (rimD Ax R S) := rd_rim R (β := (mD (Ax := Ax)).K S) (q := xIn b (uD Ax S)) (mkF (fc (iD (Ax := Ax) S).mem f0) (tyI (tyM _) (iD (Ax := Ax) S).tyx) (by tauto5))
omit P2 Q1 Q2 E2 Ea Ec Y0 Y1 Z1 Y2 Z2 F0 F1 H1 F2 H2 w0 k0 w1 k1 w1' k1' w2 k2 w2' k2' C0 C2 W s in
theorem rdLimI : RdC Ax (limI Ax R S) := rd_lim (α := (mI (Ax := Ax)).K R) (p := xIn b (uI Ax R)) (mkF (fc (iI (Ax := Ax) R).mem f0) (tyI (tyM _) (iI (Ax := Ax) R).tyx) (by tauto5)) S
omit P1 Q0 Q1 Q2 E1 Eb Z0 Y1 Z1 Y2 Z2 H0 F1 H1 F2 H2 w0' k0' w1 k1 w1' k1' w2 k2 w2' k2' C0 C1 W in
theorem rdUpD : RdC Ax (upD Ax R γ) := rd_up (α := (mD (Ax := Ax)).K R) (p := xIn a (uD Ax R)) (mkF (fc (iD (Ax := Ax) R).mem f0) (tyI (tyM _) (iD (Ax := Ax) R).tyx) (by tauto5)) (self2 (tyM γ))
omit P0 Q0 Q2 E0 Eb Y0 Z0 Y1 Y2 Z2 F0 H0 F1 F2 H2 w0 k0 w0' k0' w1 k1 w2 k2 w2' k2' C0 C1 W in
theorem rdUpI : RdC Ax (upI Ax α S) := rd_up (self2 (tyM α)) (β := (mI (Ax := Ax)).K S) (q := xIn c (uI Ax S)) (mkF (fc (iI (Ax := Ax) S).mem f0) (tyI (tyM _) (iI (Ax := Ax) S).tyx) (by tauto5))
omit Q0 Q2 Ec Z0 Z1 Z2 H0 H1 H2 w0' k0' w1' k1' w2' k2' C1 C2 in
/-- **∗35·671**: D‘(R | S) = D‘(R↾D‘S). -/
theorem p35_671 : Pr G Ax (IotaEq id (A1 a) (uD Ax (R.prod S)) (uD Ax (rimD Ax R S))) := by
  haveI := rdRimD (Ax := Ax) R S
  have rich := Ea.rich; have cc := Ea.cc; have pb := P0.pa.2.1; have pc := P1.pa.2.1
  have I := iD (Ax := Ax) (R.prod S); have J := iD (Ax := Ax) (rimD Ax R S)
  refine I.ofF2 J ⟨tyI I.tyx J.tyx, gen0 rich Pa.pa.1 (u := xIn a (uD Ax (R.prod S)) ≡ᶠ xIn a (uD Ax (rimD Ax R S))) fun x hx => ?_⟩ -- ∗10·11 . ∗20·43
  show Pr G Ax (rat x (xIn a _) ≡ᶠ rat x (xIn a _))
  rw [open_xIn I.ty, open_xIn J.ty]
  have tR : TY G (rpush b rnil) (atx x ∊R) := ty_xat R hx; have tS := tyM S
  have l1 : Pr G Ax (DoD (mD (Ax := Ax)) (R.prod S) (inAt a x) ≡ᶠ .ex c (atx x ∊(R.prod S))) := p33_13 (Ax := Ax) (R.prod S) hx -- ∗33·13
  have t2 : TY G (rpush b (rpush c rnil)) (lift1 (atx x ∊R) ⋏ exch ∊S) := ⟨q_lift tR c, q_swap tS⟩
  have l2 : Pr G Ax (.ex c (atx x ∊(R.prod S)) ≡ᶠ .ex c (.ex b (lift1 (atx x ∊R) ⋏ exch ∊S))) := by -- ∗34·1
    refine ex_iff rich cc pc (ty_xat (R.prod S) hx) (w := .ex b (lift1 (atx x ∊R) ⋏ exch ∊S)) ⟨pb, t2⟩ fun z hz => ?_
    have m := p34_1 (Ax := Ax) R S hx hz
    rwa [← open_prodF tS, show rat2 x z (prodF b ∊R ∊S) = rat z (.ex b (lift1 (atx x ∊R) ⋏ exch ∊S)) from congrArg (rat z) (open_prodL tS x)] at m
  have l3 := ex11_2 (Ax := Ax) (P0 := Q1) rich cc t2 -- ∗11·23
  have e : exch (lift1 (atx x ∊R) ⋏ exch ∊S) = (rshift (atx x ∊R) ⋏ ∊S) := by
    show RF.conj (exch (lift1 _)) (exch (exch _)) = _
    rw [lift_one tR, exch_one tR, exch2]
  rw [e] at l3
  have l4 : Pr G Ax (.ex b (.ex c (rshift (atx x ∊R) ⋏ ∊S)) ≡ᶠ .ex b (atx x ∊(rimD Ax R S))) := by -- ∗10·35 . ∗33·13 . ∗35·101, under (∃z)
    refine ex_iff rich cc pb (u := .ex c (rshift (atx x ∊R) ⋏ ∊S)) ⟨pc, q_shift tR c, tS⟩ (ty_xat (rimD Ax R S) hx) fun z hz => ?_
    have m1 : Pr G Ax (rat z (atx x ∊R) ⋏ .ex c (atx z ∊S) ≡ᶠ .ex c (rshift (rat z (atx x ∊R)) ⋏ atx z ∊S)) := cite10_35 (Ax := Ax) rich cc pc (qrat_ok hz tR) (ty_xat S hz)
    have m3 : Pr G Ax (DoD (mD (Ax := Ax)) S (inAt b z) ≡ᶠ .ex c (atx z ∊S)) := p33_13 (Ax := Ax) S hz
    show Pr G Ax (.ex c (atx z (rshift (atx x ∊R)) ⋏ atx z ∊S) ≡ᶠ _)
    rw [show atx z (rshift (atx x ∊R)) = rshift (rat z (atx x ∊R)) from under_shift _ _]
    have m2 : Pr G Ax (rat2 x z ∊(rimD Ax R S) ≡ᶠ rat2 x z ∊R ⋏ rat z (xIn b (uD Ax S))) := rimK_at (tyM R) (iD (Ax := Ax) S).tyx hx hz
    rw [open_xIn (iD (Ax := Ax) S).ty] at m2
    have m2 : Pr G Ax (rat z (atx x ∊(rimD Ax R S)) ≡ᶠ rat z (atx x ∊R) ⋏ DoD (mD (Ax := Ax)) S (inAt b z)) := m2
    exact by5 cc [m1, m3, m2]
  have l5 : Pr G Ax (DoD (mD (Ax := Ax)) (rimD Ax R S) (inAt a x) ≡ᶠ .ex b (atx x ∊(rimD Ax R S))) := p33_13 (Ax := Ax) (rimD Ax R S) hx -- ∗33·13
  exact iff_syll cc l1 (iff_syll cc l2 (iff_syll cc l3 (iff_syll cc l4 (iff_comm' cc l5))))
omit Ea Y0 Y1 Y2 F0 F1 F2 w0 k0 w1 k1 w2 k2 C0 C2 in
/-- **∗35·672**: ᗡ‘(R | S) = ᗡ‘(ᗡ‘R↿S). "Similar proof." -/
theorem p35_672 : Pr G Ax (IotaEq id (A1 c) (uI Ax (R.prod S)) (uI Ax (limI Ax R S))) := by
  haveI := rdLimI (Ax := Ax) R S
  have rich := Ec.rich; have cc := Ec.cc; have pb := P0.pa.2.1; have pa := P0.pa.1
  have I := iI (Ax := Ax) (R.prod S); have J := iI (Ax := Ax) (limI Ax R S)
  refine I.ofF2 J ⟨tyI I.tyx J.tyx, gen0 rich Pc.pa.1 (u := xIn c (uI Ax (R.prod S)) ≡ᶠ xIn c (uI Ax (limI Ax R S))) fun z hz => ?_⟩
  show Pr G Ax (rat z (xIn c _) ≡ᶠ rat z (xIn c _))
  rw [open_xIn I.ty, open_xIn J.ty]
  have tS : TY G (rpush b rnil) (rat z ∊S) := ty_yat S hz; have tR := tyM R
  have l1 : Pr G Ax (DoD (mI (Ax := Ax)) (R.prod S) (inAt c z) ≡ᶠ .ex a (rat z ∊(R.prod S))) := p33_131 (Ax := Ax) (R.prod S) hz -- ∗33·131
  have t2 : TY G (rpush b (rpush a rnil)) (∊R ⋏ rat z ∊S) := ⟨tR, q_more tS _⟩
  have l2 : Pr G Ax (.ex a (rat z ∊(R.prod S)) ≡ᶠ .ex a (.ex b (∊R ⋏ rat z ∊S))) := by -- ∗34·1
    refine ex_iff rich cc pa (ty_yat (R.prod S) hz) (w := .ex b (∊R ⋏ rat z ∊S)) ⟨pb, t2⟩ fun x hx => ?_
    have m := p34_1 (Ax := Ax) R S hx hz
    rw [open_swap]
    show Pr G Ax (_ ≡ᶠ .ex b (atx x ∊R ⋏ atx x (rat z ∊S)))
    rw [show atx x (rat z ∊S) = rat z ∊S from fix1 tS (fun _ => rfl) rfl]
    exact m
  have l3 := ex11_2 (Ax := Ax) (P0 := P0) rich cc t2 -- ∗11·23
  have e : exch (∊R ⋏ rat z ∊S) = (exch ∊R ⋏ rshift (rat z ∊S)) := by
    show RF.conj _ (exch _) = _
    rw [exch_one tS]
  rw [e] at l3
  have l4 : Pr G Ax (.ex b (.ex a (exch ∊R ⋏ rshift (rat z ∊S))) ≡ᶠ .ex b (rat z ∊(limI Ax R S))) := by
    refine ex_iff rich cc pb (u := .ex a (exch ∊R ⋏ rshift (rat z ∊S))) ⟨pa, q_swap tR, q_shift tS a⟩ (ty_yat (limI Ax R S) hz) fun y hy => ?_
    show Pr G Ax (.ex a (atx y (exch ∊R) ⋏ atx y (rshift (rat z ∊S))) ≡ᶠ _)
    rw [show atx y (rshift (rat z ∊S)) = rshift (rat y (rat z ∊S)) from under_shift _ _, show atx y (exch ∊R) = rat y ∊R from exch_at (a := a) ∊R y, open_swap, open_swap]
    have oS := ok2 (tyM S) hy hz
    have m1 : Pr G Ax (.ex a (rat y ∊R ⋏ rshift (rat2 y z ∊S)) ≡ᶠ rat2 y z ∊S ⋏ .ex a (rat y ∊R)) := exPull rich cc pa oS (u := rat y ∊R ⋏ rshift (rat2 y z ∊S)) ⟨ty_yat R hy, q_shift oS a⟩ (ty_yat R hy) fun x hx => by
      have o : OK G (rat x (rat y ∊R)) := qrat_ok hx (ty_yat R hy)
      show Pr G Ax (rat x (rat y ∊R) ⋏ rat x (rshift _) ≡ᶠ _)
      rw [ratShift]; exact lin0 (by sig) (by prop)
    have m2 : Pr G Ax (rat2 y z ∊(limI Ax R S) ≡ᶠ rat y (xIn b (uI Ax R)) ⋏ rat2 y z ∊S) := limK_at (iI (Ax := Ax) R).tyx (tyM S) hy hz
    rw [open_xIn (iI (Ax := Ax) R).ty] at m2
    have m2 : Pr G Ax (rat2 y z ∊(limI Ax R S) ≡ᶠ DoD (mI (Ax := Ax)) R (inAt b y) ⋏ rat2 y z ∊S) := m2
    have m3 : Pr G Ax (DoD (mI (Ax := Ax)) R (inAt b y) ≡ᶠ .ex a (rat y ∊R)) := p33_131 (Ax := Ax) R hy
    exact by5 cc [m1, m3, m2]
  have l5 : Pr G Ax (DoD (mI (Ax := Ax)) (limI Ax R S) (inAt c z) ≡ᶠ .ex b (rat z ∊(limI Ax R S))) := p33_131 (Ax := Ax) (limI Ax R S) hz
  exact iff_syll cc l1 (iff_syll cc l2 (iff_syll cc l3 (iff_syll cc l4 (iff_comm' cc l5))))
omit Q1 Q2 Y1 Z1 Y2 Z2 F1 H1 F2 H2 w1 k1 w1' k1' w2 k2 w2' k2' C0 in
/-- **∗35·881**: ᗡ‘R ⊂ α .⊃. R | (α↑β) = D‘R↑β. -/
theorem p35_881 : Pr G Ax (allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β) ⊃ᶠ R.prod (β ⇑ γ) ≐ upD Ax R γ) := by
  haveI := rdUpD (Ax := Ax) γ R
  have oC := okIs (Ax := Ax) R β
  refine eqAtC _ _ oC fun x y hx hy => ?_ -- ∗11·11·3 . ∗21·43, uncited
  have oy := qrat_ok hy (tyM γ)
  have l1 : Pr G Ax (allN (A1 b) (xIn b (uI Ax R) ⊃ᶠ ∊β) ⊃ᶠ (Th b ∊R ∊(β ⇑ γ) x y ≡ᶠ .ex b (rshift (rat y ∊γ) ⋏ atx x ∊R))) := by -- (1) . (2): ∗35·103 . ∗33·14 . ∗4·73
    refine ex_iffC E2.rich E2.cc P0.pa.2.1 oC (ty_Th hx hy (tyM R) (tyM (β ⇑ γ))) (w := rshift (rat y ∊γ) ⋏ atx x ∊R) ⟨q_shift oy b, ty_xat R hx⟩ fun z hz => ?_
    rw [at_Th]
    show Pr G Ax (_ ⊃ᶠ (_ ≡ᶠ rat z (rshift (rat y ∊γ)) ⋏ rat2 x z ∊R))
    rw [ratShift]
    exact by5 E2.cc [lAt (iI (Ax := Ax) R) β hz, p33_14 (Ax := Ax) R hx hz, p35_103 (Ax := Ax) β γ hz hy]
  have l2 : Pr G Ax (rat y ∊γ ⋏ .ex b (atx x ∊R) ≡ᶠ .ex b (rshift (rat y ∊γ) ⋏ atx x ∊R)) := cite10_35 (Ax := Ax) E2.rich E2.cc P0.pa.2.1 oy (ty_xat R hx) -- ∗10·35
  have l3 : Pr G Ax (rat2 x y ∊(upD Ax R γ) ≡ᶠ rat x (xIn a (uD Ax R)) ⋏ rat y ∊γ) := upK_at (iD (Ax := Ax) R).tyx (tyM γ) hx hy -- ∗35·103
  rw [open_xIn (iD (Ax := Ax) R).ty] at l3
  have l3 : Pr G Ax (rat2 x y ∊(upD Ax R γ) ≡ᶠ DoD (mD (Ax := Ax)) R (inAt a x) ⋏ rat y ∊γ) := l3
  have l4 : Pr G Ax (DoD (mD (Ax := Ax)) R (inAt a x) ≡ᶠ .ex b (atx x ∊R)) := p33_13 (Ax := Ax) R hx
  exact by5 E2.cc [p34_1 (Ax := Ax) R (β ⇑ γ) hx hy, l1, l2, l4, l3] -- ∗34·1; ∗33·13
omit Q0 Q2 Y0 Z0 Y2 Z2 F0 H0 F2 H2 w0 k0 w0' k0' w2 k2 w2' k2' C1 in
/-- **∗35·882**: D‘R ⊂ β .⊃. (α↑β) | R = α↑ᗡ‘R. "Similar proof." -/
theorem p35_882 : Pr G Ax (allN (A1 b) (xIn b (uD Ax S) ⊃ᶠ ∊β) ⊃ᶠ (α ⇑ β).prod S ≐ upI Ax α S) := by
  haveI := rdUpI (Ax := Ax) α S
  have oC := okDs (Ax := Ax) β S
  refine eqAtC _ _ oC fun x y hx hy => ?_
  have ox := qrat_ok hx (tyM α)
  have l1 : Pr G Ax (allN (A1 b) (xIn b (uD Ax S) ⊃ᶠ ∊β) ⊃ᶠ (Th b ∊(α ⇑ β) ∊S x y ≡ᶠ .ex b (rshift (rat x ∊α) ⋏ rat y ∊S))) := by
    refine ex_iffC E2.rich E2.cc P0.pa.2.1 oC (ty_Th hx hy (tyM (α ⇑ β)) (tyM S)) (w := rshift (rat x ∊α) ⋏ rat y ∊S) ⟨q_shift ox b, ty_yat S hy⟩ fun z hz => ?_
    rw [at_Th]
    show Pr G Ax (_ ⊃ᶠ (_ ≡ᶠ rat z (rshift (rat x ∊α)) ⋏ rat z (rat y ∊S)))
    rw [ratShift, open_swap]
    exact by5 E2.cc [lAt (iD (Ax := Ax) S) β hz, p33_14 (Ax := Ax) S hz hy, p35_103 (Ax := Ax) α β hx hz]
  have l2 : Pr G Ax (rat x ∊α ⋏ .ex b (rat y ∊S) ≡ᶠ .ex b (rshift (rat x ∊α) ⋏ rat y ∊S)) := cite10_35 (Ax := Ax) E2.rich E2.cc P0.pa.2.1 ox (ty_yat S hy)
  have l3 : Pr G Ax (rat2 x y ∊(upI Ax α S) ≡ᶠ rat x ∊α ⋏ rat y (xIn c (uI Ax S))) := upK_at (tyM α) (iI (Ax := Ax) S).tyx hx hy
  rw [open_xIn (iI (Ax := Ax) S).ty] at l3
  have l3 : Pr G Ax (rat2 x y ∊(upI Ax α S) ≡ᶠ rat x ∊α ⋏ DoD (mI (Ax := Ax)) S (inAt c y)) := l3
  have l4 : Pr G Ax (DoD (mI (Ax := Ax)) S (inAt c y) ≡ᶠ .ex b (rat y ∊S)) := p33_131 (Ax := Ax) S hy
  exact by5 E2.cc [p34_1 (Ax := Ax) (α ⇑ β) S hx hy, l1, l2, l4, l3]
omit Q0 Q1 Q2 Y0 Z0 Y1 Z1 Y2 Z2 F0 H0 F1 H1 F2 H2 w0 k0 w0' k0' w1 k1 w1' k1' w2 k2 w2' k2' in
/-- **∗35·89**: ∃!β .⊃. (α↑β) | (β↑γ) = α↑γ : ∼∃!β .⊃. (α↑β) | (β↑γ) = Λ̇. The page has "= (β↑γ)"; PM correct it to "α↑γ" in the errata of 1912. -/
theorem p35_89 : Pr G Ax ((∃!ᶜ β ⊃ᶠ (α ⇑ β).prod (β ⇑ γ) ≐ α ⇑ γ) ⋏ (∼ᶠ∃!ᶜ β ⊃ᶠ (α ⇑ β).prod (β ⇑ γ) ≐ 𝚲)) := by
  have l1 : ∀ x z, G x = some a → G z = some c → Pr G Ax (rat2 x z ∊((α ⇑ β).prod (β ⇑ γ)) ≡ᶠ ∃!ᶜ β ⋏ rat2 x z ∊(α ⇑ γ)) := fun x z hx hz => by -- (1)
    have m1 : Pr G Ax (Th b ∊(α ⇑ β) ∊(β ⇑ γ) x z ≡ᶠ (rat x ∊α ⋏ rat z ∊γ) ⋏ .ex b ∊β) := exPull E2.rich E2.cc P0.pa.2.1 ⟨qrat_ok hx (tyM α), qrat_ok hz (tyM γ)⟩ (ty_Th hx hz (tyM _) (tyM _)) (tyM β) fun y hy => by -- ∗35·103 . ∗4·24 . ∗10·35
      rw [at_Th]; exact by5 E2.cc [p35_103 (Ax := Ax) α β hx hy, p35_103 (Ax := Ax) β γ hy hz]
    have m2 : Pr G Ax (∃!ᶜ β ≡ᶠ .ex b ∊β) := p24_5 β -- in PM (∗24·03), the definition
    exact by5 E2.cc [p34_1 (Ax := Ax) (α ⇑ β) (β ⇑ γ) hx hz, m1, m2, p35_103 (Ax := Ax) α γ hx hz] -- ∗34·1; ∗35·103
  have l2 : Pr G Ax (∃!ᶜ β ⊃ᶠ (α ⇑ β).prod (β ⇑ γ) ≐ α ⇑ γ) := eqAtC _ _ (okX β) fun x z hx hz => by5 E2.cc [l1 x z hx hz] -- ∗11·11·3 . ∗21·43, uncited
  have l3 : Pr G Ax (∼ᶠ∃!ᶜ β ⊃ᶠ (α ⇑ β).prod (β ⇑ γ) ≐ 𝚲) := s_impT E2.cc (genC2 E2.rich P2.pa.1 P2.pa.2.1 (u := ∼ᶠ∊((α ⇑ β).prod (β ⇑ γ))) (tyM ((α ⇑ β).prod (β ⇑ γ))) (C := ∼ᶠ∃!ᶜ β) (okX β) fun x z hx hz => by
    show Pr G Ax (_ ⊃ᶠ ∼ᶠ(rat2 x z ∊((α ⇑ β).prod (β ⇑ γ))))
    exact by5 E2.cc [l1 x z hx hz]) (s_iff1 E2.cc (p25_15 ((α ⇑ β).prod (β ⇑ γ)))) -- ∗11·11·3 . ∗25·15, uncited
  exact s_and E2.cc l2 l3
end Dp

section Sq
variable [P0 : PrA (A2 a b)] [Q0 : PrA (A2 b a)] [P2 : PrA (A2 a a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [D0 : Cal G Ax (A2 b a)] [E2 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)]
  [v1 : PrA (Zs a a a)] [v2 : PrA (Zs a a b)] [v3 : PrA (Zs b a b)] [v4 : PrA (Zs b b a)] [v5 : PrA (Zs a b a)] [v6 : Cal G Ax (Zs a a a)] [v7 : Cal G Ax (Zs a a b)] [v8 : Cal G Ax (Zs b a b)] [v9 : Cal G Ax (Zs b b a)] [v10 : Cal G Ax (Zs a b a)]
  [v11 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [v12 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [v13 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := a))] [v14 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := a))] [v15 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [v16 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [v17 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [v18 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [v19 : D11 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [v20 : D1 (mD (G := G) (Ax := Ax) (a := b) (b := a))] [v21 : D11 (mI (G := G) (Ax := Ax) (a := b) (b := a))] [v22 : D1 (mI (G := G) (Ax := Ax) (a := b) (b := a))]
  [C0 : Cyl11 G Ax a b] [C1 : Cyl11 G Ax b a] [C2 : Cyl11 G Ax a a] [W : Prod11 G Ax a b a] (α : Kls G (A1 a)) (β : Kls G (A1 b))
omit v1 v2 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v21 v22 in
/-- **∗35·891**: ∃!β .∨. ∼∃!α :⊃. (α↑β) | (β↑α) = α↑α. -/
theorem p35_891 [RdC Ax α] : Pr G Ax (∃!ᶜ β ⋎ ∼ᶠ∃!ᶜ α ⊃ᶠ (α ⇑ β).prod (β ⇑ α) ≐ α ⇑ α) := by
  have oC : OK G (∃!ᶜ β ⋎ ∼ᶠ∃!ᶜ α) := ⟨okX β, okX α⟩
  have o1 : OK G (α ⇑ α ≐ 𝚲) := okE _ _; have o2 := okE (α ⇑ β) 𝚲; have o3 := okE (β ⇑ α) 𝚲; have o4 : OK G ((α ⇑ β).prod (β ⇑ α) ≐ 𝚲) := okE _ _
  have m1 : Pr G Ax (∼ᶠ∃!ᶜ α ⊃ᶠ α ⇑ α ≐ 𝚲) := by5 E2.cc [p35_87 (Ax := Ax) α α, p25_51 (Ax := Ax) (α ⇑ α)] -- ∗35·88 (·87)
  have m2 : Pr G Ax (∼ᶠ∃!ᶜ α ⊃ᶠ α ⇑ β ≐ 𝚲) := by5 E2.cc [p35_87 (Ax := Ax) α β, p25_51 (Ax := Ax) (α ⇑ β)]
  have m3 : Pr G Ax (α ⇑ β ≐ 𝚲 ⊃ᶠ (α ⇑ β).prod (β ⇑ α) ≐ 𝚲) := by
    have k := p34_32 (Ax := Ax) (α ⇑ β) (β ⇑ α)
    exact by5 E2.cc [k] -- ∗34·32
  have m4 := eqTurn (Ax := Ax) (α ⇑ α) 𝚲; have m5 := eqJoin (Ax := Ax) ((α ⇑ β).prod (β ⇑ α)) 𝚲 (α ⇑ α) -- ∗21·24
  exact by5 E2.cc [m1, m2, m3, m4, m5, by_and1 E2.cc (p35_89 (Ax := Ax) α β α)] -- (1) . ∗35·89
end Sq

/-! ## 7. The square of α↿R↾β, and R↾β as a descriptive function: ∗35·68, ·7, ·71, ·892, ·895 -/

section Seven
variable [P0 : PrA (A2 a b)] [Q0 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [E0 : Cal G Ax (A2 a b)] [D0 : Cal G Ax (A2 b a)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)]
  [Y0 : PrA (Zs a a b)] [Z0 : PrA (Zs b a b)] [F0 : Cal G Ax (Zs a a b)] [H0 : Cal G Ax (Zs b a b)]
  [w0 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [k0 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := b))] [w0' : D11 (mI (G := G) (Ax := Ax) (a := a) (b := b))] [k0' : D1 (mI (G := G) (Ax := Ax) (a := a) (b := b))]
  [C0 : Cyl11 G Ax a b] (β : Kls G (A1 b)) (R S : Rl G a b) [r : RdC Ax R] [s : RdC Ax S] {y : Nat} (hy : G y = some b)
include hy
omit D0 in
/-- **∗35·7**: φ{(R↾β)‘y} .≡. y ∈ β . φ(R‘y). -/
theorem p35_7 {φ : RF} (hφ : TY G (rpush a rnil) φ) : Pr G Ax (elim (Dsc (R ↾ β) y (.base φ)) ≡ᶠ rat y ∊β ⋏ elim (Dsc R y (.base φ))) := by
  have pa : Predicative a := P0.pa.1; have cc := Ea.cc; have rich := Ea.rich
  have t := ty_yat (R ↾ β) hy; have t' := ty_yat R hy
  have oD : OK G (elim (Dsc (R ↾ β) y (.base φ))) := ⟨pa, q_isThe pa t, hφ⟩
  have oD' : OK G (elim (Dsc R y (.base φ))) := ⟨pa, q_isThe pa t', hφ⟩
  have oE : OK G (elim (EDs (R ↾ β) y)) := ⟨pa, q_isThe pa t⟩
  have oI := ok_rInD (Ax := Ax) (R ↾ β) hy
  have l1 : Pr G Ax (elim (Dsc (R ↾ β) y (.base φ)) ⊃ᶠ elim (EDs (R ↾ β) y)) := route_21 (Ax := Ax) pa t hφ (rich a (predicative_wf _ pa)) -- ∗14·21
  have l2 := p33_43 (Ax := Ax) (R ↾ β) hy -- ∗33·43
  have l3 := l64 (Ax := Ax) R β hy -- ∗35·64
  have l4 : Pr G Ax (rat y ∊β ⊃ᶠ .all a ((R ↾ β).yat y ≡ᶠ R.yat y)) := genC rich pa (qrat_ok hy (tyM β)) (u := (R ↾ β).yat y ≡ᶠ R.yat y) (tyI (as := A1 a) t t') fun x hx => by -- ∗4·73 . ∗35·101
    show Pr G Ax (_ ⊃ᶠ (rat x ((R ↾ β).yat y) ≡ᶠ rat x (R.yat y)))
    rw [yat_xy, yat_xy]
    exact by5 cc [p35_101 (Ax := Ax) R β hx hy]
  have l5 : Pr G Ax (.all a ((R ↾ β).yat y ≡ᶠ R.yat y) ⊃ᶠ (elim (Dsc (R ↾ β) y (.base φ)) ≡ᶠ elim (Dsc R y (.base φ)))) := p14_272 (Ax := Ax) rich cc pa t t' hφ -- ∗14·272
  have l6 := s_impT cc l4 l5 -- (3)
  have oy := qrat_ok hy (tyM β)
  generalize elim (Dsc (R ↾ β) y (.base φ)) = A at *
  generalize elim (Dsc R y (.base φ)) = B at *
  generalize elim (EDs (R ↾ β) y) = E at *
  generalize rInD Ax (R ↾ β) y = J at *
  exact by5 cc [l1, l2, l3, l6] -- (1) . ∗4·71; ∗5·32
omit D0 hy in
/-- **∗35·71**: y ∈ β .⊃_y. R‘y = S‘y :⊃. R↾β = S↾β. -/
theorem p35_71 (sa : HSymm G Ax a) (sS : ∀ y, G y = some b → HSubs G Ax a (isThe a ((S ↾ β).yat y))) : Pr G Ax (allN (A1 b) (∊β ⊃ᶠ ddF R S) ⊃ᶠ R ↾ β ≐ S ↾ β) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P0.pa.2.1; have cc := Eb.cc; have rich := Eb.rich
  have tD := ty_allDD R S; have tD' := ty_allDD (R ↾ β) (S ↾ β)
  have oH : OK G (allN (A1 b) (∊β ⊃ᶠ ddF R S)) := ⟨pb, tyM β, tD⟩
  have I := iI (Ax := Ax) (R ↾ β); have J := iI (Ax := Ax) (S ↾ β)
  have tU := tyM (cupX I.ty J.ty)
  refine s_impT cc (genC rich pb oH (u := ∊(cupX I.ty J.ty) ⊃ᶠ ddF (R ↾ β) (S ↾ β)) ⟨tU, tD'⟩ fun y hy => ?_) (p33_45 (Ax := Ax) (R ↾ β) (S ↾ β) sa sS) -- ∗33·45
  show Pr G Ax (_ ⊃ᶠ (rat y ∊(cupX I.ty J.ty) ⊃ᶠ rat y (ddF (R ↾ β) (S ↾ β))))
  have i := QTrace.inst (Ax := Ax) hy (u := ∊β ⊃ᶠ ddF R S) ⟨tyM β, tD⟩ pb
  have i : Pr G Ax (allN (A1 b) (∊β ⊃ᶠ ddF R S) ⊃ᶠ (rat y ∊β ⊃ᶠ rat y (ddF R S))) := i
  rw [show rat y (ddF R S) = elim (DD R y S y) from allDD_at R S y] at i
  rw [show rat y (ddF (R ↾ β) (S ↾ β)) = elim (DD (R ↾ β) y (S ↾ β) y) from allDD_at _ _ y]
  have oy := qrat_ok hy (tyM β)
  have t := q_isThe pa (ty_yat R hy); have t' := q_isThe pa (ty_yat (R ↾ β) hy)
  have hS := ty_yat S hy; have hS' := ty_yat (S ↾ β) hy
  have te : TY G (rpush a rnil) (Ez a (S.yat y)) := by typ2
  have te' : TY G (rpush a rnil) (Ez a ((S ↾ β).yat y)) := by typ2
  have m1 : Pr G Ax (.ex a (isThe a ((R ↾ β).yat y) ⋏ Ez a (S.yat y)) ≡ᶠ rat y ∊β ⋏ .ex a (isThe a (R.yat y) ⋏ Ez a (S.yat y))) := p35_7 (Ax := Ax) β R hy te -- ∗35·7, at R
  have m2 : Pr G Ax (rat y ∊β ⊃ᶠ (.ex a (isThe a ((R ↾ β).yat y) ⋏ Ez a (S.yat y)) ≡ᶠ .ex a (isThe a ((R ↾ β).yat y) ⋏ Ez a ((S ↾ β).yat y)))) := by -- ∗35·7, at S
    refine ex_iffC rich cc pa oy (u := isThe a ((R ↾ β).yat y) ⋏ Ez a (S.yat y)) (w := isThe a ((R ↾ β).yat y) ⋏ Ez a ((S ↾ β).yat y)) ⟨t', te⟩ ⟨t', te'⟩ fun x hx => ?_
    have o := qrat_ok hx t'; have o1 := qrat_ok hx te; have o2 := qrat_ok hx te'
    have ti : TY G (rpush a rnil) (identT a (free x) (bound 0)) := q_ident pa (.var hx) (.idx rfl)
    have k := p35_7 (Ax := Ax) β S hy ti
    have k : Pr G Ax (Ds a ((S ↾ β).yat y) (identT a (free x) (bound 0)) ≡ᶠ rat y ∊β ⋏ Ds a (S.yat y) (identT a (free x) (bound 0))) := k
    rw [← Ez_at, ← Ez_at] at k
    show Pr G Ax (_ ⊃ᶠ (rat x (isThe a ((R ↾ β).yat y)) ⋏ rat x (Ez a (S.yat y)) ≡ᶠ rat x (isThe a ((R ↾ β).yat y)) ⋏ rat x (Ez a ((S ↾ β).yat y))))
    exact by5 cc [k]
  have oE1 : OK G (.ex a (isThe a (R.yat y) ⋏ Ez a (S.yat y))) := ⟨pa, t, te⟩
  have oE2 : OK G (.ex a (isThe a ((R ↾ β).yat y) ⋏ Ez a ((S ↾ β).yat y))) := ⟨pa, t', te'⟩
  have i : Pr G Ax (allN (A1 b) (∊β ⊃ᶠ ddF R S) ⊃ᶠ (rat y ∊β ⊃ᶠ .ex a (isThe a (R.yat y) ⋏ Ez a (S.yat y)))) := i
  have u1 := I.cup_at (Ax := Ax) J hy
  have u2 := l64 (Ax := Ax) R β hy; have u3 := l64 (Ax := Ax) S β hy -- ∗35·64
  show Pr G Ax (_ ⊃ᶠ (_ ⊃ᶠ .ex a (isThe a ((R ↾ β).yat y) ⋏ Ez a ((S ↾ β).yat y))))
  have u1 : Pr G Ax (rat y ∊(cupX I.ty J.ty) ≡ᶠ DoD (mI (Ax := Ax)) (R ↾ β) (inAt b y) ⋎ DoD (mI (Ax := Ax)) (S ↾ β) (inAt b y)) := u1
  exact by5 cc [i, m1, m2, u1, u2, u3] -- ∗4·7
end Seven

/-! ## 8. Relations between terms of one type: ∗35·68, ·892, ·895, ·9 to ·92 -/

section Homog
variable [P0 : PrA (A2 a a)] [Pa : PrA (A1 a)] [E0 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [Z0 : PrA (Zs a a a)] [F0 : Cal G Ax (Zs a a a)] [C0 : Cyl11 G Ax a a] [cn : Conv11 G Ax a a]
  [w1 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [w2 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := a))] [k2 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := a))]
  [w3 : D11 (mC (G := G) (Ax := Ax) (a := a))] [k3 : D1 (mC (G := G) (Ax := Ax) (a := a))]
section Sqr
variable [W : Prod11 G Ax a a a] (α β : Kls G (A1 a)) (R : Rl G a a) [r : RdC Ax R]
omit cn w3 k3 r in
/-- **∗35·68**: α ∩ β = Λ .⊃. (α↿R↾β)² = Λ̇. -/
theorem p35_68 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (bim α R β).sq ≐ 𝚲) := by
  let T := bim α R β
  have I := iD (Ax := Ax) T; have J := iI (Ax := Ax) T; have I' := iD (Ax := Ax) (R ↾ β); have J' := iI (Ax := Ax) (α ↿ R)
  have e1 := I.toF2 (iD (Ax := Ax) (α ↿ (R ↾ β))) (.mp (l21_2 α R β) (domEq (Ax := Ax) (mD (Ax := Ax)) T (α ↿ (R ↾ β)))) -- ∗35·21
  have e2 := J.toF2 (iI (Ax := Ax) ((α ↿ R) ↾ β)) (.mp (l21_1 α R β) (domEq (Ax := Ax) (mI (Ax := Ax)) T ((α ↿ R) ↾ β)))
  have d1 : Fa G Ax (A1 a) (xIn a (uD Ax T) ⊃ᶠ ∊α) := mkF (fc e1 (fc (f61 α (R ↾ β)) (fc (I'.capDs33 α) f0))) ⟨I.tyx, tyM α⟩ (by tauto5) -- ∗35·61
  have d2 : Fa G Ax (A1 a) (xIn a (uI Ax T) ⊃ᶠ ∊β) := mkF (fc e2 (fc (f64 (α ↿ R) β) (fc (J'.capDs33 β) f0))) ⟨J.tyx, tyM β⟩ (by tauto5) -- ∗35·64
  have l : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⊃ᶠ DmI Ax T ≐ 𝚲) := nulLe (α ∩ᶜ β) (DmI Ax T) (mkF (fc d1 (fc d2 (fc (I.cap33 J) (fc (fcap α β) f0)))) ⟨tyM _, tyM _⟩ (by tauto5)) -- ∗22·49 . ∗24·13
  exact s_impT Ea.cc l (s_iff1 Ea.cc (p34_531 (Ax := Ax) T)) -- ∗34·531
omit cn w3 k3 in
/-- **∗35·892** [∗35·891, α for β]: (α↑α)² = α↑α. Uncited: ∗2·11. -/
theorem p35_892 [RdC Ax α] : Pr G Ax ((α ⇑ α).sq ≐ α ⇑ α) := by
  have k := p35_891 (Ax := Ax) α α
  have k : Pr G Ax (∃!ᶜ α ⋎ ∼ᶠ∃!ᶜ α ⊃ᶠ (α ⇑ α).sq ≐ α ⇑ α) := k
  exact by5 E0.cc [k]
omit cn w3 k3 in
/-- **∗35·895** [∗35·68·82]: α ∩ β = Λ .⊃. (α↑β)² = Λ̇. Uncited: ∗34·27·28 and ∗21·22. -/
theorem p35_895 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (α ⇑ β).sq ≐ 𝚲) := by
  let U := α ⇑ β; let V := bim α (𝐕 : Rl G a a) β
  have k1 : Pr G Ax (U ≐ V) := p35_82 α β
  have k2 : Pr G Ax (U.prod U ≐ V.prod U) := .mp k1 (p34_27 U V U)
  have k3 : Pr G Ax (V.prod U ≐ V.prod V) := .mp k1 (p34_28 V U V)
  have k4 : Pr G Ax (U.sq ≐ V.sq) := tr k2 k3
  have k5 := eqJoin (Ax := Ax) U.sq V.sq 𝚲
  have o := okE (α ∩ᶜ β) 𝚲; have o2 : OK G ((α ⇑ β).sq ≐ 𝚲) := okE _ _
  exact by5 E0.cc [p35_68 (Ax := Ax) α β 𝐕, k4, k5]
end Sqr
section Nine
variable (α : Kls G (A1 a)) [ra : RdC Ax α]
omit cn w3 k3 w1 k1 w2 k2 in
/-- D‘(α↑α) = α, from the two halves of ∗35·9 by ∗4·83, for D and for ᗡ. -/
theorem l9 (W : Mk G Ax a a a a) [D11 W] [D1 W] (h1 : Pr G Ax (∃!ᶜ α ⊃ᶠ DoD W (α ⇑ α) (isK α))) (h2 : Pr G Ax (DoD W (𝚲 : Rl G a a) (isK (𝚲 : Kls G (A1 a))))) : Pr G Ax (DoD W (α ⇑ α) (isK α)) := by
  let T := α ⇑ α; let L : Rl G a a := 𝚲
  have I := dIs (Ax := Ax) W T; have J := dIs (Ax := Ax) W L
  have m1 : Pr G Ax (T ≐ L ⊃ᶠ allN (A1 a) (xIn a (dV W T) ≡ᶠ xIn a (dV W L))) := s_impT Ea.cc (domEq W T L) (s_iff1 Ea.cc (I.eq43 J)) -- uncited: ∗30·37 or the like. In Lean by the identity of relations, ∗13·12
  have m2 := J.toF h2 -- ∗33·29
  have m3 : Pr G Ax (T ≐ L ⊃ᶠ DoD W T (isK (𝚲 : Kls G (A1 a)))) := s_impT Ea.cc m1 (s_impT Ea.cc (lnI (fc m2 f0) (tyI I.tyx J.tyx) (tyI I.tyx (tyM _)) (by tauto5)) (s_iff2 Ea.cc (I.eqK 𝚲)))
  have m4 : Pr G Ax (α ≐ 𝚲 ⊃ᶠ (DoD W T (isK (𝚲 : Kls G (A1 a))) ⊃ᶠ DoD W T (isK α))) := by -- ∗24·51, and ∗20·22
    have c := lines_two Ea.rich Ea.cc Pa.pa (f0 (Ax := Ax)) (p := ∊α ≡ᶠ ∊(𝚲 : Kls G (A1 a))) (q := xIn a (dV W T) ≡ᶠ ∊(𝚲 : Kls G (A1 a))) (r := xIn a (dV W T) ≡ᶠ ∊α) (tyI (tyM _) (tyM _)) (tyI I.tyx (tyM _)) (tyI I.tyx (tyM _)) (by tauto5)
    have c1 := k20_43 (Ax := Ax) α 𝚲; have c2 := I.eqK (𝚲 : Kls G (A1 a)); have c3 := I.eqK α
    have c2 : Pr G Ax (DoD W T (isK (𝚲 : Kls G (A1 a))) ≡ᶠ allN (A1 a) (xIn a (dV W T) ≡ᶠ ∊(𝚲 : Kls G (A1 a)))) := c2
    have c3 : Pr G Ax (DoD W T (isK α) ≡ᶠ allN (A1 a) (xIn a (dV W T) ≡ᶠ ∊α)) := c3
    exact by5 Ea.cc [c, c1, c2, c3]
  have m5 := p35_88 (Ax := Ax) α α -- ∗35·88
  exact by5 Ea.cc [h1, m3, m4, m5, p24_51 (Ax := Ax) α] -- (1) . (2) . ∗4·83
omit cn in
/-- **∗35·9**: D‘(α↑α) = ᗡ‘(α↑α) = C‘(α↑α) = α. -/
theorem p35_9 : Pr G Ax (IotaEq id (A1 a) (uD Ax (α ⇑ α)) (uI Ax (α ⇑ α)) ⋏ IotaEq id (A1 a) (uI Ax (α ⇑ α)) (uC Ax (α ⇑ α)) ⋏ DoD (mC (Ax := Ax)) (α ⇑ α) (isK α)) := by
  let T := α ⇑ α; let L : Rl G a a := 𝚲
  have I := iD (Ax := Ax) T; have J := iI (Ax := Ax) T; have M := iC (Ax := Ax) T
  have k := p33_29 (G := G) (Ax := Ax) (a := a) -- ∗33·29
  have m : Fa G Ax (A1 a) (xIn a (uC Ax L) ≡ᶠ ∊(𝚲 : Kls G (A1 a))) := (iC (Ax := Ax) L).toF (by_and2 Ea.cc (by_and2 Ea.cc k))
  have n : Fa G Ax (A1 a) (xIn a (uI Ax L) ≡ᶠ xIn a (uC Ax L)) := (iI (Ax := Ax) L).toF2 (iC (Ax := Ax) L) (by_and1 Ea.cc (by_and2 Ea.cc k))
  have o : Fa G Ax (A1 a) (xIn a (uD Ax L) ≡ᶠ xIn a (uI Ax L)) := (iD (Ax := Ax) L).toF2 (iI (Ax := Ax) L) (by_and1 Ea.cc k)
  have n1 : Fa G Ax (A1 a) (xIn a (uI Ax L) ≡ᶠ ∊(𝚲 : Kls G (A1 a))) := mkF (fc n (fc m f0)) (tyI (iI (Ax := Ax) L).tyx (tyM _)) (by tauto5)
  have o1 : Fa G Ax (A1 a) (xIn a (uD Ax L) ≡ᶠ ∊(𝚲 : Kls G (A1 a))) := mkF (fc o (fc n1 f0)) (tyI (iD (Ax := Ax) L).tyx (tyM _)) (by tauto5)
  have a1 := I.toF (l9 α mD (p35_85 α α) ((iD (Ax := Ax) L).ofF o1)) -- ∗35·85
  have a2 := J.toF (l9 α mI (p35_86 α α) ((iI (Ax := Ax) L).ofF n1)) -- ∗35·86
  have u : Fa G Ax (A1 a) (∊(α ∪ᶜ α) ≡ᶠ ∊α) := ⟨tyI (tyM _) (tyM _), by_iff Ea.cc (p22_56 (Ax := Ax) Ea.rich Ea.cc Pa.pa Ea.three Ea.mm α.ty ra.red (Ea.cup α α)) (k20_43 (α ∪ᶜ α) α)⟩ -- uncited: ∗22·56
  have a3 : Fa G Ax (A1 a) (xIn a (uC Ax T) ≡ᶠ ∊α) := mkF (fc (fC16 T) (fc (f34 T) (fc a1 (fc a2 (fc (fcup α α) (fc u f0)))))) (tyI M.tyx (tyM _)) (by tauto5) -- uncited: ∗33·16
  exact s_and Ea.cc (I.ofF2 J (mkF (fc a1 (fc a2 f0)) (tyI I.tyx J.tyx) (by tauto5))) (s_and Ea.cc (J.ofF2 M (mkF (fc a2 (fc a3 f0)) (tyI J.tyx M.tyx) (by tauto5))) (M.ofF a3))
omit cn in
/-- The three parts of ∗35·9, each for x ∈ α. -/
theorem f9C : Fa G Ax (A1 a) (xIn a (uC Ax (α ⇑ α)) ≡ᶠ ∊α) := (iC (Ax := Ax) (α ⇑ α)).toF (by_and2 Ea.cc (by_and2 Ea.cc (p35_9 α)))
omit cn in
theorem f9I : Fa G Ax (A1 a) (xIn a (uI Ax (α ⇑ α)) ≡ᶠ ∊α) := mkF (fc ((iI (Ax := Ax) (α ⇑ α)).toF2 (iC (α ⇑ α)) (by_and1 Ea.cc (by_and2 Ea.cc (p35_9 α)))) (fc (f9C α) f0)) (tyI (iI (Ax := Ax) (α ⇑ α)).tyx (tyM _)) (by tauto5)
omit cn in
theorem f9D : Fa G Ax (A1 a) (xIn a (uD Ax (α ⇑ α)) ≡ᶠ ∊α) := mkF (fc ((iD (Ax := Ax) (α ⇑ α)).toF2 (iI (α ⇑ α)) (by_and1 Ea.cc (p35_9 α))) (fc (f9I α) f0)) (tyI (iD (Ax := Ax) (α ⇑ α)).tyx (tyM _)) (by tauto5)
end Nine
variable (P R : Rl G a a) [p : RdC Ax P] [r : RdC Ax R]
omit cn in
/-- **∗35·91**: R ⋐ α↑α .≡. C‘R ⊂ α. -/
theorem p35_91 (α : Kls G (A1 a)) : Pr G Ax (R ⋐ α ⇑ α ≡ᶠ allN (A1 a) (xIn a (uC Ax R) ⊃ᶠ ∊α)) := by
  have tα := tyM α
  have l1 : Pr G Ax (R ⋐ α ⇑ α ≡ᶠ allN (A2 a a) (∊R ⊃ᶠ rshift ∊α ⋏ ∊α)) := lnE (fc (f35_103 α α) f0) (p := ∊R ⊃ᶠ ∊(α ⇑ α)) (q := ∊R ⊃ᶠ rshift ∊α ⋏ ∊α) ⟨tyM _, tyM _⟩ ⟨tyM _, q_shift tα a, q_more tα _⟩ (by tauto5) -- ∗35·103
  exact iff_syll Ea.cc l1 (iff_comm' Ea.cc (p33_352 (Ax := Ax) R α)) -- ∗33·352
/-- "x ∈ α", α the variable 1 and x the variable 0; and "P = α↑α", α the loose variable. -/
abbrev inL1 (a : RTy) : RF := inC (A1 a) (cv (A1 a))
def upSelf (a : RTy) : RF := rshift (inL1 a) ⋏ lift1 (inL1 a)
def eqUp (P : Rl G a a) : RF := Cl0 (A2 a a) (lN (A2 a a) P.f) (Cl0 (A2 a a) (lN (A2 a a) (upSelf a)) (identT (cl (A2 a a)) (bound 1) (bound 0)))
omit P0 E0 Ea Z0 F0 C0 cn w1 k1 w2 k2 w3 k3 p in
theorem ty_eqUp [P0 : PrA (A2 a a)] : TY G (rpush (cl (A1 a)) rnil) (eqUp P) := by
  have t : TY G (rpush a (rpush (cl (A1 a)) rnil)) (inL1 a) := in_typed (as := A1 a) Pa.pa (cv_typed (A1 a) rnil)
  have t2 : TY G (pushN (A2 a a) (rpush (cl (A1 a)) rnil)) (upSelf a) := ⟨q_shift t a, q_lift t a⟩
  exact q_Cl0 P0.pa (q_lN P.ty _) (q_Cl0 P0.pa (q_lN t2 _) (q_ident (cl_pred P0.pa) (.idx rfl) (.idx rfl)))
omit Ea Z0 F0 C0 cn w1 k1 w2 k2 w3 k3 p E0 P0 in
theorem open_eqUp {g : Nat} (hg : G g = some (cl (A1 a))) : rat g (eqUp P) = (P ≐ (Kls.var (A1 a) g hg) ⇑ (Kls.var (A1 a) g hg)) := by
  have e1 : rapply (undN 1 (openA (free g))) (inL1 a) = ∊(Kls.var (A1 a) g hg) := by
    show rapply (undN (lenA (A1 a)) (openA (free g))) (inC (A1 a) (cv (A1 a))) = _
    rw [apply_inC, open_cv]; rfl
  have e2 : rapply (undN (lenA (A2 a a)) (openA (free g))) (upSelf a) = ((Kls.var (A1 a) g hg) ⇑ (Kls.var (A1 a) g hg)).f := by
    show RF.conj (rapply (under (undN 1 (openA (free g)))) (rshift (inL1 a))) (rapply (under (under (openA (free g)))) (lift1 (inL1 a))) = _
    rw [under_shift, lift1_under, e1]
    show RF.conj _ (lift1 (rapply (undN 1 (openA (free g))) (inL1 a))) = _
    rw [e1, lift_one (tyM (Kls.var (A1 a) g hg))]; rfl
  show rapply _ (Cl0 _ _ _) = _
  rw [open_Cl0, open_lN, apply_Cl0, apply_lN, e2, r_ident]; rfl
omit cn in
/-- **∗35·92** [∗35·9·91]: (∃α) . P = α↑α .⊃: R ⋐ P .≡. C‘R ⊂ C‘P. -/
theorem p35_92 : Pr G Ax (.ex (cl (A1 a)) (eqUp P) ⊃ᶠ (R ⋐ P ≡ᶠ allN (A1 a) (xIn a (uC Ax R) ⊃ᶠ xIn a (uC Ax P)))) := by
  have M := iC (Ax := Ax) R; have N := iC (Ax := Ax) P
  have oL : OK G (R ⋐ P) := okS R P
  have oR : OK G (allN (A1 a) (xIn a (uC Ax R) ⊃ᶠ xIn a (uC Ax P))) := allN_q Pa.pa (p := _ ⊃ᶠ _) ⟨M.tyx, N.tyx⟩
  refine exE Ea.rich (cl_pred Pa.pa) (C := _ ≡ᶠ _) ⟨⟨oL, oR⟩, oR, oL⟩ (ty_eqUp P) fun g hg => ?_
  rw [open_eqUp P hg]
  haveI := rdVar (Ax := Ax) Pa Ea hg
  let α := Kls.var (A1 a) g hg; let T := α ⇑ α
  have K := iC (Ax := Ax) T
  have m1 := p35_91 (Ax := Ax) R α -- ∗35·91
  have m2 : Pr G Ax (P ≐ T ⊃ᶠ (R ⋐ P ≡ᶠ R ⋐ T)) := by -- uncited: ∗23·55
    have e := k20_43 (Ax := Ax) P T
    have c1 := lines_two E0.rich E0.cc P0.pa (f0 (Ax := Ax)) (p := ∊P ≡ᶠ ∊T) (q := ∊R ⊃ᶠ ∊P) (r := ∊R ⊃ᶠ ∊T) (tyI (tyM _) (tyM _)) ⟨tyM _, tyM _⟩ ⟨tyM _, tyM _⟩ (by tauto5)
    have c2 := lines_two E0.rich E0.cc P0.pa (f0 (Ax := Ax)) (p := ∊P ≡ᶠ ∊T) (q := ∊R ⊃ᶠ ∊T) (r := ∊R ⊃ᶠ ∊P) (tyI (tyM _) (tyM _)) ⟨tyM _, tyM _⟩ ⟨tyM _, tyM _⟩ (by tauto5)
    have c1 : Pr G Ax (allN (A2 a a) (∊P ≡ᶠ ∊T) ⋏ R ⋐ P ⊃ᶠ R ⋐ T) := c1
    have c2 : Pr G Ax (allN (A2 a a) (∊P ≡ᶠ ∊T) ⋏ R ⋐ T ⊃ᶠ R ⋐ P) := c2
    exact by5 E0.cc [e, c1, c2]
  have m3 : Pr G Ax (P ≐ T ⊃ᶠ allN (A1 a) (xIn a (uC Ax P) ≡ᶠ xIn a (uC Ax T))) := s_impT Ea.cc (domEq (mC (Ax := Ax)) P T) (s_iff1 Ea.cc (N.eq43 K))
  have c1 := lines_two Ea.rich Ea.cc Pa.pa (fc (f9C (Ax := Ax) α) f0) (p := xIn a (uC Ax P) ≡ᶠ xIn a (uC Ax T)) (q := xIn a (uC Ax R) ⊃ᶠ xIn a (uC Ax P)) (r := xIn a (uC Ax R) ⊃ᶠ ∊α) (tyI N.tyx K.tyx) ⟨M.tyx, N.tyx⟩ ⟨M.tyx, tyM _⟩ (by tauto5) -- ∗35·9
  have c2 := lines_two Ea.rich Ea.cc Pa.pa (fc (f9C (Ax := Ax) α) f0) (p := xIn a (uC Ax P) ≡ᶠ xIn a (uC Ax T)) (q := xIn a (uC Ax R) ⊃ᶠ ∊α) (r := xIn a (uC Ax R) ⊃ᶠ xIn a (uC Ax P)) (tyI N.tyx K.tyx) ⟨M.tyx, tyM _⟩ ⟨M.tyx, N.tyx⟩ (by tauto5)
  have oE : OK G (P ≐ (Kls.var (A1 a) g hg) ⇑ (Kls.var (A1 a) g hg)) := okE _ _
  exact by5 Ea.cc [m1, m2, m3, c1, c2]
end Homog

/-! ## 9. "φ(D‘R)" for every R and "φα" for every α: ∗35·93 to ·942 -/

section Every
variable [Pa : PrA (A1 a)] [Ea : Cal G Ax (A1 a)]
/-- "φα" goes with equivalence of the functions that determine α. -/
def Ext (G : RCtx) (Ax : RF → Prop) (a : RTy) (h : RF) : Prop := ∀ g g', G g = some (cl (A1 a)) → G g' = some (cl (A1 a)) → Pr G Ax (Coex (A1 a) (lett (A1 a) g) (lett (A1 a) g') ⊃ᶠ (rat g h ≡ᶠ rat g' h))
omit Ea in
theorem ty_fV {f : RF} (hf : TY G (rpush (cl (A1 a)) rnil) f) : TY G (rpush (cl (A1 a)) rnil) (fV (A1 a) f) := cel_typed (t_clv (f := .base f) Pa.pa hf)
/-- ∗20·11 at two letters. -/
theorem ext_fV {f : RF} (hf : TY G (rpush (cl (A1 a)) rnil) f) : Ext G Ax a (fV (A1 a) f) := fun g g' hg hg' => by
  rw [open_clv, open_clv]
  exact p20_11 (Ax := Ax) Ea.rich Ea.cc Pa.pa (q_lett hg) (q_lett hg') hf
theorem ext_neg {h : RF} (hh : TY G (rpush (cl (A1 a)) rnil) h) (e : Ext G Ax a h) : Ext G Ax a (∼ᶠh) := fun g g' hg hg' => by
  have k := e g g' hg hg'
  have o1 := qrat_ok hg hh; have o2 := qrat_ok hg' hh
  show Pr G Ax (_ ⊃ᶠ (∼ᶠ(rat g h) ≡ᶠ ∼ᶠ(rat g' h)))
  exact lin1 Ea.cc k fun _ => lin0 (by sig) (by prop)
variable {h : RF} (hh : TY G (rpush (cl (A1 a)) rnil) h) (e : Ext G Ax a h)
include hh e
/-- φα at the class ẑ(ψz): what holds of a letter for the class holds of the class. -/
theorem at_cl {ψ : RF} (hψ : TY G (pushN (A1 a) rnil) ψ) {g : Nat} (hg : G g = some (cl (A1 a))) : Pr G Ax (Coex (A1 a) (lett (A1 a) g) ψ ⊃ᶠ (rat g h ≡ᶠ Cl0 (A1 a) ψ h)) := by
  have o1 := ok_same Pa.pa (q_lett (as := A1 a) hg) hψ; have o2 := qrat_ok hg hh
  have oC : OK G (Cl0 (A1 a) ψ h) := q_Cl0 Pa.pa hψ hh
  have k1 := cl_I (Ax := Ax) Pa.pa hψ hh hg
  have k2 : Pr G Ax (Cl0 (A1 a) ψ h ⊃ᶠ (Coex (A1 a) (lett (A1 a) g) ψ ⊃ᶠ rat g h)) := cl_E (Ax := Ax) Ea.rich Pa.pa ⟨o1, o2⟩ hψ hh fun g' hg' => by
    have o3 := ok_same Pa.pa (q_lett (as := A1 a) hg') hψ; have o4 := qrat_ok hg' hh
    have j := e g' g hg' hg
    have t := q_lett (as := A1 a) hg; have t' := q_lett (as := A1 a) hg'
    have c := lines_two Ea.rich Ea.cc Pa.pa (f0 (Ax := Ax)) (p := lett (A1 a) g' ≡ᶠ ψ) (q := lett (A1 a) g ≡ᶠ ψ) (r := lett (A1 a) g' ≡ᶠ lett (A1 a) g) (tyI t' hψ) (tyI t hψ) (tyI t' t) (by tauto5)
    exact lin1 Ea.cc j fun _ => lin1 Ea.cc c fun _ => lin0 (by sig) (by prop)
  exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin0 (by sig) (by prop)
variable [P0 : PrA (A2 a b)] [Pc : PrA (A2 c d)] [Pb : PrA (A1 b)] [Ec : Cal G Ax (A2 c d)] (W : Mk G Ax a b c d) [w : D11 W] [k1 : D1 W] [Py : PrA (Zs a c d)] [Ey : Cal G Ax (Zs a c d)]
/-- φ(D‘R) .≡. φ at the class x̂{(∃y) . xRy}, by ∗33·11. -/
theorem dom_put (S : Rl G c d) [RdC Ax S] : Pr G Ax (DoD W S h ≡ᶠ Cl0 (A1 a) (W.K S).f h) := by
  have I := dIs (Ax := Ax) W S
  exact .mp I.is (iotaS_put (Lid Ax) (ty_dV W S) (W.K S).ty I.red.red hh (q_Cl0 Pa.pa (W.K S).ty hh) fun g hg => at_cl hh e (W.K S).ty hg)
/-- **∗14·32** at D‘R, E! D‘R being ∗33·12: [D‘R] . ∼φ(D‘R) .≡. ∼{[D‘R] . φ(D‘R)}. -/
theorem dom_neg (S : Rl G c d) [RdC Ax S] : Pr G Ax (DoD W S (∼ᶠh) ≡ᶠ ∼ᶠ(DoD W S h)) := by
  have hn : TY G (rpush (cl (A1 a)) rnil) (∼ᶠh) := hh
  have m1 := dom_put (Ax := Ax) hh e W S; have m2 := dom_put (Ax := Ax) hn (ext_neg hh e) W S
  have I := dIs (Ax := Ax) W S; have t := (W.K S).ty
  have o1 : OK G (Cl0 (A1 a) (W.K S).f h) := q_Cl0 Pa.pa t hh; have o2 : OK G (Cl0 (A1 a) (W.K S).f (∼ᶠh)) := q_Cl0 Pa.pa t hn
  have m3 : Pr G Ax (Cl0 (A1 a) (W.K S).f (∼ᶠh) ≡ᶠ ∼ᶠ(Cl0 (A1 a) (W.K S).f h)) := red_some Ea.rich Ea.cc Pa.pa t I.red.red (C := _ ≡ᶠ _) ⟨⟨o2, o1⟩, o1, o2⟩ fun g hg => by
    have j1 := at_cl (Ax := Ax) hh e t hg; have j2 := at_cl (Ax := Ax) hn (ext_neg hh e) t hg
    have j2 : Pr G Ax (Coex (A1 a) (lett (A1 a) g) (W.K S).f ⊃ᶠ (∼ᶠ(rat g h) ≡ᶠ Cl0 (A1 a) (W.K S).f (∼ᶠh))) := j2
    exact lin1 Ea.cc j1 fun _ => lin1 Ea.cc j2 fun _ => lin0 (by sig) (by prop)
  exact lin1 Ea.cc m1 fun _ => lin1 Ea.cc m2 fun _ => lin1 Ea.cc m3 fun _ => lin0 (by sig) (by prop)
omit hh e Pb Ec w k1 Py Ey Ea in
/-- "αDR", α the variable 0 and R the variable 1. -/
def dVv (W : Mk G Ax a b c d) : RF := MemK2 id (A1 a) (A2 c d) (DOM W).f (cv (A1 a)) (lN (A2 c d) (cv (A2 c d)))
omit hh e Pb Ec w k1 Py Ey Ea in
theorem ty_dVv : TY G (rpush (cl (A1 a)) (rpush (cl (A2 c d)) rnil)) (dVv W) :=
  q_ClS (law_S2 (law_id _) Pa.pa Pc.pa) (pa2 (cl_pred Pa.pa) (cl_pred Pc.pa)) (q_more2 (DOM W).ty _)
    (q_ClS (law_id _) Pa.pa (q_lN (cv_typed _ _) _) (q_Cl0 Pc.pa (q_lN (q_lN (q_lN (cv_typed _ _) _) _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩))
omit hh e Pb Ec w k1 Py Ey Ea in
theorem open_dVv {g : Nat} (hg : G g = some (cl (A2 c d))) : rapply (under (openA (free g))) (dVv W) = dV W (Kls.var (A2 c d) g hg) := by
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS (law_S2 (law_id _) Pa.pa Pc.pa), lN_fix (DOM W).ty _ (fun _ => rfl), apply_ClS (law_id _), apply_lN, under_cv', apply_Cl0, apply_lN, apply_lN, apply_lN, open_cv]
  rfl
/-- φ(D‘R), R the loose variable. -/
def DoV (W : Mk G Ax a b c d) (h : RF) : RF := IotaS id (A1 a) (dVv W) h
omit e Pb Ec w k1 Py Ey Ea in
theorem ty_DoV : TY G (rpush (cl (A2 c d)) rnil) (DoV W h) := by
  have t := q_isV (G := G) (law_id (A1 a)) (cv_typed (A1 a) (rpush (cl (A2 c d)) rnil))
  exact ⟨cl_pred Pa.pa, ⟨cl_pred Pa.pa, ⟨q_lift (ty_dVv W) _, t⟩, t, q_lift (ty_dVv W) _⟩, q_more hh _⟩
omit e Pb Ec w k1 Py Ey Ea in
theorem open_DoV {g : Nat} (hg : G g = some (cl (A2 c d))) : rat g (DoV W h) = DoD W (Kls.var (A2 c d) g hg) h := by
  show RF.ex _ (.conj (rapply (under (openA (free g))) (IsVS id (A1 a) (dVv W))) (rapply (under (openA (free g))) h)) = _
  rw [apply_IsVS, open_dVv W hg, fix1 hh (fun _ => rfl) rfl]; rfl
omit e in
/-- Line (1) of ∗35·93: (α) . φα .⊃. (R) . φ(D‘R). -/
theorem l93_1 : Pr G Ax (.all (cl (A1 a)) h ⊃ᶠ .all (cl (A2 c d)) (DoV W h)) := by
  have oA : OK G (.all (cl (A1 a)) h) := ⟨cl_pred Pa.pa, hh⟩
  refine genC Ea.rich (cl_pred Pc.pa) oA (ty_DoV hh W) fun g hg => ?_ -- ∗10·11·21
  rw [open_DoV hh W hg]
  haveI := rdVar (Ax := Ax) Pc Ec hg
  let R := Kls.var (A2 c d) g hg
  have tV := q_IsVS (G := G) (law_id (A1 a)) (ty_dV W R)
  have k2 : Pr G Ax (.all (cl (A1 a)) h ⊃ᶠ (DoE W R ⊃ᶠ DoD W R h)) := ex_impC Ea.rich Ea.cc (cl_pred Pa.pa) oA (u := IsVS id (A1 a) (dV W R)) (w := IsVS id (A1 a) (dV W R) ⋏ h) tV ⟨tV, hh⟩ fun g' hg' => by -- ∗14·18
    have i := QTrace.inst (Ax := Ax) hg' hh (cl_pred Pa.pa)
    have o1 := qrat_ok hg' tV; have o2 := qrat_ok hg' hh
    show Pr G Ax (_ ⊃ᶠ (rat g' (IsVS id (A1 a) (dV W R)) ⊃ᶠ rat g' (IsVS id (A1 a) (dV W R)) ⋏ rat g' h))
    exact lin1 Ea.cc i fun _ => lin0 (by sig) (by prop)
  have oF : OK G (DoD W (Kls.var (A2 c d) g hg) h) := ok_IotaS (law_id _) (ty_dV W R) hh
  exact lin1 Ea.cc (d12 W R) fun _ => lin1 Ea.cc k2 fun _ => lin0 (by sig) (by prop) -- ∗33·12
end Every
section Every2
variable [P0 : PrA (A2 a a)] [Pa : PrA (A1 a)] [E0 : Cal G Ax (A2 a a)] [Ea : Cal G Ax (A1 a)] [Z0 : PrA (Zs a a a)] [F0 : Cal G Ax (Zs a a a)] [C0 : Cyl11 G Ax a a]
section Gen
variable (W : Mk G Ax a a a a) [w : D11 W] [k : D1 W] (n9 : ∀ (α : Kls G (A1 a)) [RdC Ax α], Fa G Ax (A1 a) (xIn a (dV W (α ⇑ α)) ≡ᶠ ∊α))
include n9
/-- **∗35·93** for D, ᗡ and C, "φα" being any h that goes with equivalence. -/
theorem l93 {h : RF} (hh : TY G (rpush (cl (A1 a)) rnil) h) (e : Ext G Ax a h) : Pr G Ax (.all (cl (A2 a a)) (DoV W h) ≡ᶠ .all (cl (A1 a)) h) := by
  have tD := ty_DoV (G := G) hh W
  have oD : OK G (.all (cl (A2 a a)) (DoV W h)) := ⟨cl_pred P0.pa, tD⟩
  refine iff_intro Ea.cc (genC Ea.rich (cl_pred Pa.pa) oD hh fun g hg => ?_) (l93_1 hh W) -- (2): ∗10·11·21
  haveI := rdVar (Ax := Ax) Pa Ea hg
  let α := Kls.var (A1 a) g hg; let T := α ⇑ α
  have rT : RdC Ax T := inferInstance
  have o1 := qrat_ok hg hh
  refine red_some E0.rich E0.cc P0.pa T.ty rT.red (C := _ ⊃ᶠ _) ⟨oD, o1⟩ fun g' hg' => ?_
  haveI := rdVar (Ax := Ax) P0 E0 hg'
  let S := Kls.var (A2 a a) g' hg'
  have i := QTrace.inst (Ax := Ax) hg' tD (cl_pred P0.pa) -- ∗10·1
  rw [open_DoV hh W hg'] at i
  have m1 := dom_put (Ax := Ax) hh e W S
  have m2 := at_cl (Ax := Ax) hh e (W.K S).ty hg
  have m3 : Pr G Ax (Coex (A2 a a) (lett (A2 a a) g') T.f ≡ᶠ S ≐ T) := k20_15 S T
  have I := dIs (Ax := Ax) W T
  have m4 : Pr G Ax (S ≐ T ⊃ᶠ Coex (A1 a) (lett (A1 a) g) (W.K S).f) := s_impT Ea.cc (K_ext W S T) (lnI (fc (n9 α) (fc I.app (fc (f20_3 α) f0))) (q := α.f ≡ᶠ (W.K S).f) (tyI (W.K S).ty (W.K T).ty) (tyI α.ty (W.K S).ty) (by tauto5)) -- ∗35·9
  have oC : OK G (Coex (A2 a a) (lett (A2 a a) g') T.f) := ok_same P0.pa (q_lett hg') T.ty
  exact by5 Ea.cc [i, m1, m2, m3, m4]
/-- **∗35·94** for D, ᗡ and C, from ∗35·93 at ∼φ by Transp, with ∗14·32 and ∗10·252. -/
theorem l94 {h : RF} (hh : TY G (rpush (cl (A1 a)) rnil) h) (e : Ext G Ax a h) : Pr G Ax (.ex (cl (A2 a a)) (DoV W h) ≡ᶠ .ex (cl (A1 a)) h) := by
  have hn : TY G (rpush (cl (A1 a)) rnil) (∼ᶠh) := hh
  have q1 := cl_pred P0.pa; have q2 := cl_pred Pa.pa
  have tD := ty_DoV (G := G) hh W; have tD' := ty_DoV (G := G) hn W
  have m1 := l93 W n9 hn (ext_neg hh e) -- ∗35·93
  have m2 : Pr G Ax (.all (cl (A2 a a)) (DoV W (∼ᶠh)) ≡ᶠ .all (cl (A2 a a)) (∼ᶠ(DoV W h))) := all_iff Ea.rich Ea.cc q1 tD' (w := ∼ᶠ(DoV W h)) tD fun g hg => by -- uncited: ∗14·32
    show Pr G Ax (_ ≡ᶠ ∼ᶠ(rat g (DoV W h)))
    rw [open_DoV hn W hg, open_DoV hh W hg]
    haveI := rdVar (Ax := Ax) P0 E0 hg
    exact dom_neg hh e W _
  have m3 : Pr G Ax (∼ᶠ(.ex (cl (A2 a a)) (DoV W h)) ≡ᶠ .all (cl (A2 a a)) (∼ᶠ(DoV W h))) := n10_252 (as := A1 (cl (A2 a a))) Ea.rich Ea.cc ⟨q1, trivial⟩ tD
  have m4 : Pr G Ax (∼ᶠ(.ex (cl (A1 a)) h) ≡ᶠ .all (cl (A1 a)) (∼ᶠh)) := n10_252 (as := A1 (cl (A1 a))) Ea.rich Ea.cc ⟨q2, trivial⟩ hh
  have o1 : OK G (.ex (cl (A2 a a)) (DoV W h)) := ⟨q1, tD⟩; have o2 : OK G (.ex (cl (A1 a)) h) := ⟨q2, hh⟩
  exact by5 Ea.cc [m1, m2, m3, m4]
end Gen
variable [cn : Conv11 G Ax a a]
  [w1 : D11 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [k1 : D1 (mD (G := G) (Ax := Ax) (a := a) (b := a))] [w2 : D11 (mI (G := G) (Ax := Ax) (a := a) (b := a))] [k2 : D1 (mI (G := G) (Ax := Ax) (a := a) (b := a))]
  [w3 : D11 (mC (G := G) (Ax := Ax) (a := a))] [k3 : D1 (mC (G := G) (Ax := Ax) (a := a))] {f : RF} (hf : TY G (rpush (cl (A1 a)) rnil) f)
include hf
omit cn in
/-- **∗35·93**: (R) . φ(D‘R) .≡. (α) . φα. "φα" is [φ!ẑ] . f{ẑ(φ!z)}, f any function of functions (∗20·01·07). -/
theorem p35_93 : Pr G Ax (.all (cl (A2 a a)) (DoV (mD (G := G) (Ax := Ax) (a := a) (b := a)) (fV (A1 a) f)) ≡ᶠ .all (cl (A1 a)) (fV (A1 a) f)) := l93 (mD (G := G) (Ax := Ax) (a := a) (b := a)) (fun α _ => f9D α) (ty_fV hf) (ext_fV hf)
omit cn in
/-- **∗35·931**: (R) . φ(ᗡ‘R) .≡. (α) . φα. "Proof as in ∗35·93." -/
theorem p35_931 : Pr G Ax (.all (cl (A2 a a)) (DoV (mI (G := G) (Ax := Ax) (a := a) (b := a)) (fV (A1 a) f)) ≡ᶠ .all (cl (A1 a)) (fV (A1 a) f)) := l93 (mI (G := G) (Ax := Ax) (a := a) (b := a)) (fun α _ => f9I α) (ty_fV hf) (ext_fV hf)
omit cn in
/-- **∗35·932**: (R) . φ(C‘R) .≡. (α) . φα. "Proof as in ∗35·93." -/
theorem p35_932 : Pr G Ax (.all (cl (A2 a a)) (DoV (mC (G := G) (Ax := Ax) (a := a)) (fV (A1 a) f)) ≡ᶠ .all (cl (A1 a)) (fV (A1 a) f)) := l93 (mC (G := G) (Ax := Ax) (a := a)) (fun α _ => f9C α) (ty_fV hf) (ext_fV hf)
omit cn in
/-- **∗35·94** [∗35·93 . Transp]: (∃R) . φ(D‘R) .≡. (∃α) . φα. -/
theorem p35_94 : Pr G Ax (.ex (cl (A2 a a)) (DoV (mD (G := G) (Ax := Ax) (a := a) (b := a)) (fV (A1 a) f)) ≡ᶠ .ex (cl (A1 a)) (fV (A1 a) f)) := l94 (mD (G := G) (Ax := Ax) (a := a) (b := a)) (fun α _ => f9D α) (ty_fV hf) (ext_fV hf)
omit cn in
/-- **∗35·941** [∗35·931 . Transp]: (∃R) . φ(ᗡ‘R) .≡. (∃α) . φα. -/
theorem p35_941 : Pr G Ax (.ex (cl (A2 a a)) (DoV (mI (G := G) (Ax := Ax) (a := a) (b := a)) (fV (A1 a) f)) ≡ᶠ .ex (cl (A1 a)) (fV (A1 a) f)) := l94 (mI (G := G) (Ax := Ax) (a := a) (b := a)) (fun α _ => f9I α) (ty_fV hf) (ext_fV hf)
omit cn in
/-- **∗35·942** [∗35·932 . Transp]: (∃R) . φ(C‘R) .≡. (∃α) . φα. -/
theorem p35_942 : Pr G Ax (.ex (cl (A2 a a)) (DoV (mC (G := G) (Ax := Ax) (a := a)) (fV (A1 a) f)) ≡ᶠ .ex (cl (A1 a)) (fV (A1 a) f)) := l94 (mC (G := G) (Ax := Ax) (a := a)) (fun α _ => f9C α) (ty_fV hf) (ext_fV hf)
end Every2
end M3

#print axioms M3.star35_01
#print axioms M3.eq3
#print axioms M3.eqF
#print axioms M3.ofEqF
#print axioms M3.p35_1
#print axioms M3.p35_101
#print axioms M3.p35_102
#print axioms M3.p35_103
#print axioms M3.f35_1
#print axioms M3.f35_101
#print axioms M3.f35_102
#print axioms M3.f35_103
#print axioms M3.p35_11
#print axioms M3.p35_12
#print axioms M3.p35_13
#print axioms M3.p35_14
#print axioms M3.p35_15
#print axioms M3.p35_16
#print axioms M3.p35_17
#print axioms M3.p35_18
#print axioms M3.l21_1
#print axioms M3.l21_2
#print axioms M3.p35_21
#print axioms M3.p35_31
#print axioms M3.p35_32
#print axioms M3.p35_33
#print axioms M3.p35_34
#print axioms M3.p35_41
#print axioms M3.p35_412
#print axioms M3.p35_413
#print axioms M3.p35_42
#print axioms M3.p35_421
#print axioms M3.p35_422
#print axioms M3.p35_43
#print axioms M3.p35_431
#print axioms M3.p35_432
#print axioms M3.p35_44
#print axioms M3.p35_441
#print axioms M3.p35_442
#print axioms M3.p35_46
#print axioms M3.p35_461
#print axioms M3.p35_462
#print axioms M3.p35_76
#print axioms M3.p35_81
#print axioms M3.p35_812
#print axioms M3.p35_82
#print axioms M3.p35_822
#print axioms M3.p35_831
#print axioms M3.p35_832
#print axioms M3.p35_834
#print axioms M3.exPull
#print axioms M3.Th_pull
#print axioms M3.p35_22
#print axioms M3.p35_23
#print axioms M3.star35_24
#print axioms M3.l26
#print axioms M3.p35_26
#print axioms M3.p35_354
#print axioms M3.nullProd
#print axioms M3.p35_471
#print axioms M3.p35_472
#print axioms M3.p35_473
#print axioms M3.p35_474
#print axioms M3.p35_48
#print axioms M3.p35_481
#print axioms M3.cnvEq
#print axioms M3.p35_51
#print axioms M3.p35_52
#print axioms M3.p35_53
#print axioms M3.p35_84
#print axioms M3.xinAll
#print axioms M3.domEq
#print axioms M3.h241
#print axioms M3.sub621
#print axioms M3.eq621
#print axioms M3.okDs
#print axioms M3.okIs
#print axioms M3.p35_35
#print axioms M3.p35_351
#print axioms M3.p35_352
#print axioms M3.p35_451
#print axioms M3.p35_452
#print axioms M3.p35_453
#print axioms M3.p35_454
#print axioms M3.l61
#print axioms M3.f61
#print axioms M3.p35_61
#print axioms M3.l64
#print axioms M3.f64
#print axioms M3.p35_64
#print axioms M3.p35_62
#print axioms M3.p35_65
#print axioms M3.p35_63
#print axioms M3.p35_66
#print axioms M3.h241D
#print axioms M3.h241I
#print axioms M3.p35_641
#print axioms M3.p35_642
#print axioms M3.p35_643
#print axioms M3.p35_644
#print axioms M3.p35_75
#print axioms M3.p35_83
#print axioms M3.p35_85
#print axioms M3.p35_86
#print axioms M3.p35_87
#print axioms M3.p35_88
#print axioms M3.rdRimD
#print axioms M3.rdLimI
#print axioms M3.rdUpD
#print axioms M3.rdUpI
#print axioms M3.p35_671
#print axioms M3.p35_672
#print axioms M3.p35_881
#print axioms M3.p35_882
#print axioms M3.p35_89
#print axioms M3.p35_891
#print axioms M3.p35_7
#print axioms M3.p35_71
#print axioms M3.p35_68
#print axioms M3.p35_892
#print axioms M3.p35_895
#print axioms M3.l9
#print axioms M3.p35_9
#print axioms M3.f9C
#print axioms M3.f9I
#print axioms M3.f9D
#print axioms M3.p35_91
#print axioms M3.ty_eqUp
#print axioms M3.open_eqUp
#print axioms M3.p35_92
#print axioms M3.ty_fV
#print axioms M3.ext_fV
#print axioms M3.ext_neg
#print axioms M3.at_cl
#print axioms M3.dom_put
#print axioms M3.dom_neg
#print axioms M3.ty_dVv
#print axioms M3.open_dVv
#print axioms M3.ty_DoV
#print axioms M3.open_DoV
#print axioms M3.l93_1
#print axioms M3.l93
#print axioms M3.l94
#print axioms M3.p35_93
#print axioms M3.p35_931
#print axioms M3.p35_932
#print axioms M3.p35_94
#print axioms M3.p35_941
#print axioms M3.p35_942
