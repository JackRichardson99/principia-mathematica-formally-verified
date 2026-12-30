import Research.M3.Star24Kit
/-
Assignment "∗24" · The universal class, the null-class, and the existence of classes (pp. 229–240), in printed order.
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

Each proposition is one theorem. Where PM print a Dem., its lines stand in the proof as `have`s, in PM's order: the type of `lₙ` is the
printed line, and the comment after it is what PM cite for it. "≡" and "=" chains are given link by link. What Lean needs between two lines
and PM do not cite is marked `-- uncited: ∗…`. A step by T4.1 of the standard is one of `eqTurn`, `eqJoin`, `carry`, `cCap1`, … of the kit.
Where no comment is made, only ∗1 to ∗5 and detachment are used (`kl`).

`[RdC Ax α]` is ∗12·1 at the letter α, for the route as PM have it. The classes of the routes are in `handover/star24/ROUTE-CLASSES.csv`.
The statements are for any list of arguments, except ·37 and ·63.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {as : Args}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## Definitions -/

/-- **∗24·01** as it stands for classes. -/
theorem star24_01 (a : RTy) [PrA (A1 a)] : (𝐕 : Kls G (A1 a)).f = identT a (bound 0) (bound 0) := rfl
/-- **∗24·02**. -/
theorem star24_02 [PrA as] : (𝚲 : Kls G as) = −ᶜ𝐕 := rfl
/-- **∗24·03**. -/
theorem star24_03 (a : RTy) (α : Kls G (A1 a)) : ∃!ᶜ α = .ex a ∊α := rfl

/-- p ≡ p, which is what is left of a definition once it is unfolded (T2). -/
theorem self {p : RF} (h : OK G p) : Pr G Ax (p ≡ᶠ p) := lin0 (by oks) (by prop)

/-! ## Equations, detached (T4.1) -/

section Eqs
variable [P : PrA as] [E : Cal G Ax as] {α β γ : Kls G as}
theorem tr [RdC Ax α] [RdC Ax β] [RdC Ax γ] (d : Pr G Ax (α ≐ β)) (e : Pr G Ax (β ≐ γ)) : Pr G Ax (α ≐ γ) := kl [d, e, eqJoin α β γ]
theorem eqSy [RdC Ax α] [RdC Ax β] (d : Pr G Ax (α ≐ β)) : Pr G Ax (β ≐ α) := kl [d, eqTurn α β]
theorem n1 (γ : Kls G as) [RdC Ax α] [RdC Ax β] (d : Pr G Ax (α ≐ β)) : Pr G Ax (α ∩ᶜ γ ≐ β ∩ᶜ γ) := kl [d, cCap1 α β γ]
theorem n2 (γ : Kls G as) [RdC Ax α] [RdC Ax β] (d : Pr G Ax (α ≐ β)) : Pr G Ax (γ ∩ᶜ α ≐ γ ∩ᶜ β) := kl [d, cCap2 α β γ]
theorem u1 (γ : Kls G as) [RdC Ax α] [RdC Ax β] (d : Pr G Ax (α ≐ β)) : Pr G Ax (α ∪ᶜ γ ≐ β ∪ᶜ γ) := kl [d, cCup1 α β γ]
theorem u2 (γ : Kls G as) [RdC Ax α] [RdC Ax β] (d : Pr G Ax (α ≐ β)) : Pr G Ax (γ ∪ᶜ α ≐ γ ∪ᶜ β) := kl [d, cCup2 α β γ]
/-- ∗22·68 with the common factor after: (α ∩ γ) ∪ (β ∩ γ) = (α ∪ β) ∩ γ. Uncited where it is used: ∗22·51. -/
theorem m22_68 (α β γ : Kls G as) : Pr G Ax ((α ∩ᶜ γ) ∪ᶜ (β ∩ᶜ γ) ≐ (α ∪ᶜ β) ∩ᶜ γ) :=
  tr (tr (tr (u1 _ (k22_51 α γ)) (u2 _ (k22_51 β γ))) (k22_68 γ α β)) (k22_51 γ (α ∪ᶜ β))
end Eqs

section Props
variable [P : PrA as] [E : Cal G Ax as] (α β γ : Kls G as)

/-! ## ∗24·1 to ∗24·15 (pp. 231–232) -/

omit P E in
/-- "x ∈ α" with α a loose variable. -/
theorem open_VSub (g : Nat) (ψ : RF) : rat g (SubC as (cv as) (lN as ψ)) = SubC as (lett as g) ψ := by
  show rapply _ _ = _
  rw [apply_allN]
  show allN as (.imp (rapply _ _) (rapply _ _)) = _
  rw [apply_inC, apply_inC, open_lN, open_cv]
/-- **∗24·1** [∗22·351 . (∗24·02)]: Λ ≠ V. -/
theorem p24_1 : Pr G Ax (∼ᶠ((𝚲 : Kls G as) ≐ 𝐕)) := k22_351 𝐕
/-- **∗24·101** [∗22·831 . (∗24·02)]: V = − Λ. -/
theorem p24_101 : Pr G Ax ((𝐕 : Kls G as) ≐ −ᶜ𝚲) := by
  have l1 : Pr G Ax ((𝚲 : Kls G as) ≐ −ᶜ𝐕) := k20_2 𝚲 -- (∗24·02); uncited: ∗20·2, for Λ = − V as an assertion
  exact kl [l1, k22_831 (𝚲 : Kls G as) 𝐕] -- ∗22·831
/-- **∗24·102**: (x) . φx .≡. ẑ(φz) = V. -/
theorem p24_102 [RdC Ax α] : Pr G Ax (allN as α.f ≡ᶠ α ≐ 𝐕) := by
  have tI : TY G (pushN as rnil) (idM as) := ty_idM P.pa
  have l1 : Pr G Ax (allN as (α.f ≡ᶠ (α.f ≡ᶠ idM as))) := lnA (fc ⟨tI, E.id15⟩ f0) (by oks) (by tauto5) -- ∗13·15 . ∗5·501
  have l2 : Pr G Ax (allN as α.f ≡ᶠ allN as (α.f ≡ᶠ idM as)) := lnE (fc ⟨by oks, l1⟩ f0) (by oks) (by oks) (by tauto5) -- ∗10·11·271
  have l3 : Pr G Ax (allN as (α.f ≡ᶠ idM as) ≡ᶠ α ≐ 𝐕) := k20_15 α 𝐕 -- ∗20·15 . (∗24·01)
  exact kl [l2, l3]
/-- **∗24·103**: (x) . ∼φx .≡. ẑ(φz) = Λ. -/
theorem p24_103 [RdC Ax α] : Pr G Ax (allN as ∼ᶠα.f ≡ᶠ α ≐ 𝚲) := by
  have l1 : Pr G Ax (allN as ∼ᶠα.f ≡ᶠ α.notF ≐ 𝐕) := p24_102 α.notF -- ∗24·102
  have l2 : Pr G Ax (α.notF ≐ 𝐕 ≡ᶠ −ᶜα ≐ 𝐕) := kl [k22_392 α, cEq1 (−ᶜα) α.notF 𝐕] -- ∗22·392
  have l3 : Pr G Ax (−ᶜα ≐ 𝐕 ≡ᶠ α ≐ −ᶜ𝐕) := kl [k22_831 𝐕 α, eqTurn (−ᶜα) 𝐕] -- ∗22·831
  have l4 : Pr G Ax (α ≐ −ᶜ𝐕 ≡ᶠ α ≐ 𝚲) := self (okE α 𝚲) -- (∗24·02)
  exact kl [l1, l2, l3, l4]
/-- **∗24·104**: (x) . x ∈ V. -/
theorem p24_104 : Pr G Ax (allN as ∊(𝐕 : Kls G as)) := by
  have tI : TY G (pushN as rnil) (idM as) := ty_idM P.pa
  have l1 : Pr G Ax (allN as (∊(𝐕 : Kls G as) ≡ᶠ idM as)) := k20_3 𝐕 -- (1) ∗20·3
  exact lnA (fc ⟨by oks, l1⟩ (fc ⟨tI, E.id15⟩ f0)) (by oks) (by tauto5) -- (1) . ∗13·15 . ∗10·11·271
/-- **∗24·105**: (x) . x ∼∈ Λ. -/
theorem p24_105 : Pr G Ax (allN as ∼ᶠ∊(𝚲 : Kls G as)) := by
  have l1 : Pr G Ax (allN as (∊(𝚲 : Kls G as) ≡ᶠ ∼ᶠ∊(𝐕 : Kls G as))) := (fneg 𝐕).2 -- ∗22·35
  have l2 : Pr G Ax (allN as (∼ᶠ∊(𝚲 : Kls G as) ≡ᶠ ∊(𝐕 : Kls G as))) := lnA (fc ⟨by oks, l1⟩ f0) (by oks) (by tauto5) -- (1) ∗4·12
  exact lnA (fc ⟨by oks, l2⟩ (fc ⟨by oks, p24_104⟩ f0)) (by oks) (by tauto5) -- (1) . ∗10·11·271 . ∗24·104
/-- Line 3 of ∗24·11: α ⊂ V, for any α. -/
theorem p24_11_3 : Pr G Ax (α ⋐ 𝐕) := by
  have l1 : Pr G Ax (allN as ∊(𝐕 : Kls G as)) := p24_104 -- ∗24·104 . ∗10·1
  have l2 : Pr G Ax (allN as (∊α ⊃ᶠ ∊(𝐕 : Kls G as))) := lnA (fc ⟨by oks, l1⟩ f0) (by oks) (by tauto5) -- Simp
  exact l2 -- ∗10·11 . ∗22·1
/-- **∗24·11**: (α) . α ⊂ V. -/
theorem p24_11 : Pr G Ax (.all (cl as) (SubC as (cv as) (lN as (𝐕 : Kls G as).f))) := gen0 E.rich (cl_pred P.pa) fun g hg => by -- ∗10·11
  rw [open_VSub]; exact p24_11_3 (Kls.var as g hg)
/-- Λ ⊂ α, for any α: ∗24·12 before the last ∗10·11. -/
theorem p24_12_2 : Pr G Ax (𝚲 ⋐ α) := by
  have l0 : Pr G Ax (allN as ∼ᶠ∊(𝚲 : Kls G as)) := p24_105 -- ∗24·105 . ∗10·1
  have l1 : Pr G Ax (allN as (∊(𝚲 : Kls G as) ⊃ᶠ ∊α)) := lnA (fc ⟨by oks, l0⟩ f0) (by oks) (by tauto5) -- (1) ∗2·21
  exact l1 -- (1) . ∗10·11 . ∗22·1
/-- **∗24·12**: (α) . Λ ⊂ α. -/
theorem p24_12 : Pr G Ax (.all (cl as) (SubC as (lN as (𝚲 : Kls G as).f) (cv as))) := gen0 E.rich (cl_pred P.pa) fun g hg => by
  rw [open_SubV]; exact p24_12_2 (Kls.var as g hg)
/-- **∗24·13**: α = Λ .≡. α ⊂ Λ. -/
theorem p24_13 [RdC Ax α] : Pr G Ax (α ≐ 𝚲 ≡ᶠ α ⋐ 𝚲) := by
  have l1 : Pr G Ax (α ⋐ 𝚲 ≡ᶠ α ⋐ 𝚲 ⋏ 𝚲 ⋐ α) := kl [p24_12_2 α] -- ∗24·12 . ∗4·73
  have l2 : Pr G Ax (α ⋐ 𝚲 ⋏ 𝚲 ⋐ α ≡ᶠ α ≐ 𝚲) := k22_41 α 𝚲 -- ∗22·41
  exact kl [l1, l2]
/-- **∗24·14**: (x) . x ∈ α .≡. α = V. -/
theorem p24_14 [RdC Ax α] : Pr G Ax (allN as ∊α ≡ᶠ α ≐ 𝐕) := by
  have l1 : Pr G Ax (allN as ∊α ≡ᶠ α.hat ≐ 𝐕) := p24_102 α.hat -- ∗24·102
  have l2 : Pr G Ax (α.hat ≐ 𝐕 ≡ᶠ α ≐ 𝐕) := kl [k20_32 α, cEq1 α.hat α 𝐕] -- ∗20·32
  exact kl [l1, l2]
/-- **∗24·141**: V ⊂ α .≡. V = α. The last line has α = V. -/
theorem p24_141 [RdC Ax α] : Pr G Ax (𝐕 ⋐ α ≡ᶠ 𝐕 ≐ α) := by
  have l1 : Pr G Ax (𝐕 ⋐ α ≡ᶠ α ⋐ 𝐕 ⋏ 𝐕 ⋐ α) := kl [p24_11_3 α] -- ∗24·11 . ∗4·73
  have l2 : Pr G Ax (α ⋐ 𝐕 ⋏ 𝐕 ⋐ α ≡ᶠ α ≐ 𝐕) := k22_41 α 𝐕 -- ∗22·41
  exact kl [l1, l2, eqTurn α 𝐕]
/-- **∗24·15**: (x) . x ∼∈ α .≡. α = Λ. -/
theorem p24_15 [RdC Ax α] : Pr G Ax (allN as ∼ᶠ∊α ≡ᶠ α ≐ 𝚲) := by
  have l1 : Pr G Ax (allN as ∼ᶠ∊α ≡ᶠ α.hat ≐ 𝚲) := p24_103 α.hat -- ∗24·103
  have l2 : Pr G Ax (α.hat ≐ 𝚲 ≡ᶠ α ≐ 𝚲) := kl [k20_32 α, cEq1 α.hat α 𝚲] -- ∗20·32
  exact kl [l1, l2]

/-! ## ∗24·17 to ∗24·313 (pp. 232–233) -/

/-- **∗24·17** [∗22·83 . (∗24·02)]: α = V .≡. − α = Λ. -/
theorem p24_17 [RdC Ax α] : Pr G Ax (α ≐ 𝐕 ≡ᶠ −ᶜα ≐ 𝚲) := k22_83 α 𝐕
/-- **∗24·21** [∗24·103 . ∗22·89]: α ∩ − α = Λ. -/
theorem p24_21 : Pr G Ax (α −ᶜ α ≐ 𝚲) := by
  have t := (α −ᶜ α).ty
  have l1 : Pr G Ax (allN as ∼ᶠ(α −ᶜ α).f ≡ᶠ α −ᶜ α ≐ 𝚲) := p24_103 (α −ᶜ α)
  have l2 : Pr G Ax (allN as ∼ᶠ∊(α −ᶜ α)) := k22_89 α
  have l3 : Pr G Ax (allN as ∼ᶠ(α −ᶜ α).f) := lnA (q := ∼ᶠ(∊α ⋏ ∊(−ᶜα))) (fc ⟨by oks, l2⟩ (fc (fcap α (−ᶜα)) f0)) (by oks) (by tauto5) -- ∗22·33 (T4)
  exact kl [l1, l3]
/-- **∗24·22** [∗22·88 . ∗24·102]: α ∪ − α = V. -/
theorem p24_22 : Pr G Ax (α ∪ᶜ −ᶜα ≐ 𝐕) := by
  have t := (α ∪ᶜ −ᶜα).ty
  have l1 : Pr G Ax (allN as (α ∪ᶜ −ᶜα).f ≡ᶠ α ∪ᶜ −ᶜα ≐ 𝐕) := p24_102 (α ∪ᶜ −ᶜα)
  have l2 : Pr G Ax (allN as ∊(α ∪ᶜ −ᶜα)) := k22_88 α
  have l3 : Pr G Ax (allN as (α ∪ᶜ −ᶜα).f) := lnA (q := ∊α ⋎ ∊(−ᶜα)) (fc ⟨by oks, l2⟩ (fc (fcup α (−ᶜα)) f0)) (by oks) (by tauto5) -- ∗22·34 (T4)
  exact kl [l1, l3]
/-- What ∗24·12 . ∗22·621 give: Λ ∩ α = Λ. -/
theorem p24_23_0 : Pr G Ax (𝚲 ∩ᶜ α ≐ 𝚲) := kl [p24_12_2 α, k22_621 𝚲 α]
/-- **∗24·23** [∗24·12 . ∗22·621]: α ∩ Λ = Λ. -/
theorem p24_23 : Pr G Ax (α ∩ᶜ 𝚲 ≐ 𝚲) := tr (k22_51 α 𝚲) (p24_23_0 α) -- uncited: ∗22·51
/-- What ∗24·12 . ∗22·62 give: Λ ∪ α = α. -/
theorem p24_24_0 [RdC Ax α] : Pr G Ax (𝚲 ∪ᶜ α ≐ α) := kl [p24_12_2 α, k22_62 𝚲 α]
/-- **∗24·24** [∗24·12 . ∗22·62]: α ∪ Λ = α. -/
theorem p24_24 [RdC Ax α] : Pr G Ax (α ∪ᶜ 𝚲 ≐ α) := tr (k22_57 α 𝚲) (p24_24_0 α) -- uncited: ∗22·57
/-- **∗24·26** [∗22·621 . ∗24·11]: α ∩ V = α. -/
theorem p24_26 [RdC Ax α] : Pr G Ax (α ∩ᶜ 𝐕 ≐ α) := kl [k22_621 α 𝐕, p24_11_3 α]
/-- **∗24·27** [∗22·62 . ∗24·11]: α ∪ V = V. -/
theorem p24_27 : Pr G Ax (α ∪ᶜ 𝐕 ≐ 𝐕) := kl [k22_62 α 𝐕, p24_11_3 α]
/-- **∗24·3**: α ⊂ β .≡. α − β = Λ. -/
theorem p24_3 : Pr G Ax (α ⋐ β ≡ᶠ α −ᶜ β ≐ 𝚲) := by
  have a1 : Pr G Ax (allN as ((∊α ⊃ᶠ ∊β) ≡ᶠ ∼ᶠ(∊α ⋏ ∼ᶠ∊β))) := lnA f0 (by oks) (by tauto5) -- ∗4·53·6
  have a2 : Pr G Ax (allN as (∼ᶠ(∊α ⋏ ∼ᶠ∊β) ≡ᶠ ∼ᶠ(∊α ⋏ ∊(−ᶜβ)))) := lnA (fc (fneg β) f0) (by oks) (by tauto5) -- ∗22·35
  have a3 : Pr G Ax (allN as (∼ᶠ(∊α ⋏ ∊(−ᶜβ)) ≡ᶠ ∼ᶠ∊(α −ᶜ β))) := lnA (fc (fcap α (−ᶜβ)) f0) (by oks) (by tauto5) -- (1) ∗22·33
  have l2 : Pr G Ax (α ⋐ β ≡ᶠ allN as ∼ᶠ∊(α −ᶜ β)) := lnE (fc ⟨by oks, a1⟩ (fc ⟨by oks, a2⟩ (fc ⟨by oks, a3⟩ f0))) (p := ∊α ⊃ᶠ ∊β) (by oks) (by oks) (by tauto5) -- (1) . ∗10·11·271
  exact kl [l2, p24_15 (α −ᶜ β)] -- ∗24·15
/-- **∗24·31**: α ⊂ β .≡. − α ∪ β = V. -/
theorem p24_31 : Pr G Ax (α ⋐ β ≡ᶠ −ᶜα ∪ᶜ β ≐ 𝐕) := by
  have l1 : Pr G Ax (allN as ((∊α ⊃ᶠ ∊β) ≡ᶠ (∼ᶠ∊α ⋎ ∊β))) := lnA f0 (by oks) (by tauto5) -- ∗4·6
  have l2 : Pr G Ax (α ⋐ β ≡ᶠ allN as (∼ᶠ∊α ⋎ ∊β)) := lnE (fc ⟨by oks, l1⟩ f0) (p := ∊α ⊃ᶠ ∊β) (by oks) (by oks) fun _ _ => .rfl -- ∗10·11·271
  have l3 : Pr G Ax (allN as (∼ᶠ∊α ⋎ ∊β) ≡ᶠ allN as (∊(−ᶜα) ⋎ ∊β)) := lnE (fc (fneg α) f0) (by oks) (by oks) (by tauto5) -- ∗22·35
  have l4 : Pr G Ax (allN as (∊(−ᶜα) ⋎ ∊β) ≡ᶠ allN as ∊(−ᶜα ∪ᶜ β)) := lnE (fc (fcup (−ᶜα) β) f0) (by oks) (by oks) (by tauto5) -- ∗22·34
  exact kl [l2, l3, l4, p24_14 (−ᶜα ∪ᶜ β)] -- ∗24·14
/-- **∗24·311**: α ⊂ − β .≡. α ∩ β = Λ. -/
theorem p24_311 : Pr G Ax (α ⋐ −ᶜβ ≡ᶠ α ∩ᶜ β ≐ 𝚲) := by
  have a1 : Pr G Ax (allN as ((∊α ⊃ᶠ ∊(−ᶜβ)) ≡ᶠ (∊α ⊃ᶠ ∼ᶠ∊β))) := lnA (fc (fneg β) f0) (by oks) (by tauto5) -- ∗22·35
  have a2 : Pr G Ax (allN as ((∊α ⊃ᶠ ∼ᶠ∊β) ≡ᶠ ∼ᶠ(∊α ⋏ ∊β))) := lnA f0 (by oks) (by tauto5) -- ∗4·51·62
  have a3 : Pr G Ax (allN as (∼ᶠ(∊α ⋏ ∊β) ≡ᶠ ∼ᶠ∊(α ∩ᶜ β))) := lnA (fc (fcap α β) f0) (by oks) (by tauto5) -- (1) ∗22·33
  have l2 : Pr G Ax (α ⋐ −ᶜβ ≡ᶠ allN as ∼ᶠ∊(α ∩ᶜ β)) := lnE (fc ⟨by oks, a1⟩ (fc ⟨by oks, a2⟩ (fc ⟨by oks, a3⟩ f0))) (p := ∊α ⊃ᶠ ∊(−ᶜβ)) (by oks) (by oks) (by tauto5) -- (1) . ∗10·11·271
  exact kl [l2, p24_15 (α ∩ᶜ β)] -- ∗24·15
/-- **∗24·312**: − α ⊂ β .≡. α ∪ β = V. -/
theorem p24_312 : Pr G Ax (−ᶜα ⋐ β ≡ᶠ α ∪ᶜ β ≐ 𝐕) := by
  have l1 : Pr G Ax (−ᶜα ⋐ β ≡ᶠ allN as (∼ᶠ∊α ⊃ᶠ ∊β)) := lnE (fc (fneg α) f0) (p := ∊(−ᶜα) ⊃ᶠ ∊β) (by oks) (by oks) (by tauto5) -- ∗22·35
  have l2 : Pr G Ax (allN as (∼ᶠ∊α ⊃ᶠ ∊β) ≡ᶠ allN as (∊α ⋎ ∊β)) := lnE f0 (by oks) (by oks) (by tauto5) -- ∗4·64
  have l3 : Pr G Ax (allN as (∊α ⋎ ∊β) ≡ᶠ allN as ∊(α ∪ᶜ β)) := lnE (fc (fcup α β) f0) (by oks) (by oks) (by tauto5) -- ∗22·34
  exact kl [l1, l2, l3, p24_14 (α ∪ᶜ β)] -- ∗24·14
/-- **∗24·313** [∗24·311 . ∗22·621]: α ∩ β = Λ .≡. α = α − β. -/
theorem p24_313 [RdC Ax α] : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ≡ᶠ α ≐ α −ᶜ β) := kl [p24_311 α β, k22_621 α (−ᶜβ), eqTurn α (α −ᶜ β)]

/-! ## ∗24·32 to ∗24·36 (p. 233) -/

/-- **∗24·32**: α ∪ β = Λ .≡. α = Λ . β = Λ. -/
theorem p24_32 [RdC Ax α] [RdC Ax β] : Pr G Ax (α ∪ᶜ β ≐ 𝚲 ≡ᶠ α ≐ 𝚲 ⋏ β ≐ 𝚲) := by
  have l1 : Pr G Ax (α ∪ᶜ β ≐ 𝚲 ≡ᶠ α ∪ᶜ β ⋐ 𝚲) := p24_13 (α ∪ᶜ β) -- ∗24·13
  have l2 : Pr G Ax (α ∪ᶜ β ⋐ 𝚲 ≡ᶠ α ⋐ 𝚲 ⋏ β ⋐ 𝚲) := kl [k22_59 α β 𝚲] -- ∗22·59
  have l3 : Pr G Ax (α ⋐ 𝚲 ⋏ β ⋐ 𝚲 ≡ᶠ α ≐ 𝚲 ⋏ β ≐ 𝚲) := kl [p24_13 α, p24_13 β] -- ∗24·13
  exact kl [l1, l2, l3]
/-- **∗24·33**: α = V .⊃. α ∪ β = V. -/
theorem p24_33 [RdC Ax α] : Pr G Ax (α ≐ 𝐕 ⊃ᶠ α ∪ᶜ β ≐ 𝐕) := by
  have l1 : Pr G Ax (α ≐ 𝐕 ⊃ᶠ α ∪ᶜ β ≐ 𝐕 ∪ᶜ β) := k22_551 α 𝐕 β -- ∗22·551
  have l2 : Pr G Ax (𝐕 ∪ᶜ β ≐ 𝐕) := tr (k22_57 𝐕 β) (p24_27 β) -- ∗24·27 . ∗22·57
  exact kl [l1, l2, eqJoin (α ∪ᶜ β) (𝐕 ∪ᶜ β) 𝐕]
/-- **∗24·34** [∗22·481 . ∗24·23]: α = Λ .⊃. α ∩ β = Λ. -/
theorem p24_34 [RdC Ax α] : Pr G Ax (α ≐ 𝚲 ⊃ᶠ α ∩ᶜ β ≐ 𝚲) := by
  have l2 : Pr G Ax (𝚲 ∩ᶜ β ≐ 𝚲) := tr (k22_51 𝚲 β) (p24_23 β) -- uncited: ∗22·51
  exact kl [k22_481 α 𝚲 β, l2, eqJoin (α ∩ᶜ β) (𝚲 ∩ᶜ β) 𝚲]
/-- **∗24·35** [∗22·481 . ∗24·26]: α = V .⊃. α ∩ β = β. -/
theorem p24_35 [RdC Ax α] [RdC Ax β] : Pr G Ax (α ≐ 𝐕 ⊃ᶠ α ∩ᶜ β ≐ β) := by
  have l2 : Pr G Ax (𝐕 ∩ᶜ β ≐ β) := tr (k22_51 𝐕 β) (p24_26 β) -- uncited: ∗22·51
  exact kl [k22_481 α 𝐕 β, l2, eqJoin (α ∩ᶜ β) (𝐕 ∩ᶜ β) β]
/-- **∗24·36** [∗22·551 . ∗24·24]: α = Λ .⊃. α ∪ β = β. -/
theorem p24_36 [RdC Ax α] [RdC Ax β] : Pr G Ax (α ≐ 𝚲 ⊃ᶠ α ∪ᶜ β ≐ β) := by
  have l2 : Pr G Ax (𝚲 ∪ᶜ β ≐ β) := tr (k22_57 𝚲 β) (p24_24 β) -- uncited: ∗22·57
  exact kl [k22_551 α 𝚲 β, l2, eqJoin (α ∪ᶜ β) (𝚲 ∪ᶜ β) β]
end Props

/-! ## ∗24·37 (p. 234), for classes -/

section Members
variable {a : RTy} [P : PrA (A1 a)] [E : Cal G Ax (A1 a)] (α β : Kls G (A1 a))
omit P E in
/-- "x ∈ α" at a name. -/
theorem mem_at (x : Nat) : rat x ∊α = Cl0 (A1 a) α.f (.atom (app (bound 0) (free x))) := by
  rw [show ∊α = Cl0 (A1 a) (lN (A1 a) α.f) (.atom (app (bound 0) (bound 1))) from p20_1 _ _ _]
  exact (apply_Cl0 _ _ _ _).trans (by rw [open_lN]; rfl)
/-- ∗13·101 at the function "x ∈ α": x = y .⊃: x ∈ α .⊃. y ∈ α, by ∗13·01 at the function φ!x of ∗20·02. No ∗12·1 is used. -/
theorem mem_subs : HSubs G Ax a ∊α := fun {x y} hx hy => by
  have pa : Predicative a := P.pa.1
  have tx : ∀ {z}, G z = some a → TY G (rpush (cl (A1 a)) rnil) (.atom (app (bound 0) (free z))) := fun hz => ⟨_, .ap (.idx rfl) (.var hz)⟩
  have oy : OK G (Cl0 (A1 a) α.f (.atom (app (bound 0) (free y)))) := q_Cl0 P.pa α.ty (tx hy)
  have oI : OK G (ident' a x y) := q_ident pa (.var hx) (.var hy)
  refine qtrace_predicative.mp ?_
  show Pr G Ax (.imp (ident' a x y) (.imp (rat x ∊α) (rat y ∊α)))
  rw [mem_at, mem_at]
  have k : Pr G Ax (.imp (Cl0 (A1 a) α.f (.atom (app (bound 0) (free x)))) (.imp (ident' a x y) (Cl0 (A1 a) α.f (.atom (app (bound 0) (free y)))))) :=
    cl_E E.rich P.pa ⟨oI, oy⟩ α.ty (tx hx) fun g hg => by
      have hg' : G g = some (P1 a) := by rw [← cl_P1]; exact hg
      have c := qtrace_predicative.mpr (cite101p (Ax := Ax) pa hg' hx hy)
      have c : Pr G Ax (.imp (ident' a x y) (.imp (.atom (app (free g) (free x))) (.atom (app (free g) (free y))))) := c
      have i : Pr G Ax (.imp (.conj (Coex (A1 a) (lett (A1 a) g) α.f) (.atom (app (free g) (free y)))) (Cl0 (A1 a) α.f (.atom (app (bound 0) (free y))))) := cl_I P.pa α.ty (tx hy) hg
      have o1 := ok_same (G := G) P.pa (q_lett (as := A1 a) hg) α.ty
      have o2 : OK G (.atom (app (free g) (free x))) := ⟨_, .ap (.var hg) (.var hx)⟩
      show Pr G Ax (.imp (.conj (Coex (A1 a) (lett (A1 a) g) α.f) (.atom (app (free g) (free x)))) _)
      exact kl [c, i]
  have ox : OK G (Cl0 (A1 a) α.f (.atom (app (bound 0) (free x)))) := q_Cl0 P.pa α.ty (tx hx)
  generalize Cl0 (A1 a) α.f _ = A at *
  generalize Cl0 (A1 a) α.f _ = B at *
  exact kl [k]
/-- "x = y", with x and y the loose variables. -/
def idXY (a : RTy) : RF := identT a (bound 1) (bound 0)
/-- "x ∈ α . y ∈ β". -/
def twoIn (α β : Kls G (A1 a)) : RF := .conj (rshift ∊α) (lift1 ∊β)
/-- **∗24·37**: α ∩ β = Λ .≡: x ∈ α . y ∈ β .⊃ₓ,ᵧ. x ≠ y. `sy` is ∗13·16 at the type of x: PM have "x = y" where ∗13·191 has "y = x". -/
theorem p24_37 (sy : HSymm G Ax a) : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ≡ᶠ .all a (.all a (twoIn α β ⊃ᶠ ∼ᶠ(idXY a)))) := by
  have pa : Predicative a := P.pa.1
  have t2 : TY G (rpush a (rpush a rnil)) (twoIn α β) := ⟨q_shift (tyM α) a, q_lift (tyM β) a⟩
  have tI : TY G (rpush a (rpush a rnil)) (idXY a) := q_ident pa (.idx rfl) (.idx rfl)
  have oL3 : OK G (.all a (.all a (idXY a ⊃ᶠ ∼ᶠ(twoIn α β)))) := ⟨pa, pa, tI, t2⟩
  have l1 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ≡ᶠ allN (A1 a) ∼ᶠ∊(α ∩ᶜ β)) := kl [p24_15 (α ∩ᶜ β)] -- ∗24·15
  have l2 : Pr G Ax (allN (A1 a) ∼ᶠ∊(α ∩ᶜ β) ≡ᶠ allN (A1 a) ∼ᶠ(∊α ⋏ ∊β)) := lnE (fc (fcap α β) f0) (by oks) (by oks) (by tauto5) -- ∗22·33
  have l3 : Pr G Ax (allN (A1 a) ∼ᶠ(∊α ⋏ ∊β) ≡ᶠ .all a (.all a (idXY a ⊃ᶠ ∼ᶠ(twoIn α β)))) := -- ∗13·191; uncited: ∗13·16
    all_iff E.rich E.cc pa (u := ∼ᶠ(∊α ⋏ ∊β)) (w := .all a (idXY a ⊃ᶠ ∼ᶠ(twoIn α β))) ⟨tyM α, tyM β⟩ ⟨pa, tI, t2⟩ fun x hx => by
      have ox : OK G (rat x ∊α) := qrat_ok hx (tyM α)
      have oxb : OK G (rat x ∊β) := qrat_ok hx (tyM β)
      -- θy: ∼(x ∈ α . y ∈ β)
      have tθ : TY G (rpush a rnil) (∼ᶠ(rshift (rat x ∊α) ⋏ ∊β)) := ⟨q_shift ox a, tyM β⟩
      have sθ : HSubs G Ax a (∼ᶠ(rshift (rat x ∊α) ⋏ ∊β)) := fun {y z} hy hz => by
        have oy := qrat_ok hy (tyM β); have oz := qrat_ok hz (tyM β)
        have m : Pr G Ax (.imp (ident' a z y) (.imp (rat z ∊β) (rat y ∊β))) := qtrace_predicative.mpr (mem_subs β hz hy)
        refine qtrace_predicative.mp ?_
        show Pr G Ax (.imp (ident' a y z) (.imp (∼ᶠ(rat y (rshift (rat x ∊α)) ⋏ rat y ∊β)) (∼ᶠ(rat z (rshift (rat x ∊α)) ⋏ rat z ∊β))))
        rw [ratShift, ratShift]
        have oi : OK G (ident' a y z) := q_ident pa (.var hy) (.var hz)
        exact kl [m, qtrace_predicative.mpr (sy hy hz)]
      have c := cite191 (Ax := Ax) E.rich E.cc pa sy tθ sθ hx
      have c : Pr G Ax (.iff (.all a (.imp (identT a (bound 0) (free x)) (∼ᶠ(rshift (rat x ∊α) ⋏ ∊β)))) (∼ᶠ(rat x (rshift (rat x ∊α)) ⋏ rat x ∊β))) := c
      rw [ratShift] at c
      have t1 : TY G (rpush a rnil) (identT a (bound 0) (free x)) := q_ident pa (.idx rfl) (.var hx)
      have t1' : TY G (rpush a rnil) (identT a (free x) (bound 0)) := q_ident pa (.var hx) (.idx rfl)
      have s : Pr G Ax (.iff (.all a (.imp (identT a (bound 0) (free x)) (∼ᶠ(rshift (rat x ∊α) ⋏ ∊β)))) (.all a (.imp (identT a (free x) (bound 0)) (∼ᶠ(rshift (rat x ∊α) ⋏ ∊β))))) :=
        all_iff E.rich E.cc pa ⟨t1, tθ⟩ ⟨t1', tθ⟩ fun y hy => by
          have oq := qrat_ok hy tθ
          show Pr G Ax (.iff (.imp (rat y (identT a (bound 0) (free x))) _) (.imp (rat y (identT a (free x) (bound 0))) _))
          rw [show rat y (identT a (bound 0) (free x)) = ident' a y x from r_ident _ _ _ _, show rat y (identT a (free x) (bound 0)) = ident' a x y from r_ident _ _ _ _]
          have o1 : OK G (ident' a y x) := q_ident pa (.var hy) (.var hx)
          have o2 : OK G (ident' a x y) := q_ident pa (.var hx) (.var hy)
          exact kl [cite16 E.cc sy hy hx]
      show Pr G Ax (.iff (∼ᶠ(rat x ∊α ⋏ rat x ∊β)) (.all a (.imp (rapply (under (openA (free x))) (identT a (bound 1) (bound 0))) (∼ᶠ(rapply (under (openA (free x))) (rshift ∊α) ⋏ rapply (under (openA (free x))) (lift1 ∊β))))))
      rw [r_ident, open_lift1, under_shift]
      exact kl [c, s]
  have l4 : Pr G Ax (.all a (.all a (idXY a ⊃ᶠ ∼ᶠ(twoIn α β))) ≡ᶠ .all a (.all a (twoIn α β ⊃ᶠ ∼ᶠ(idXY a)))) := -- Transp; T3-07 twice
    lines_iff (as := A2 a a) E.rich E.cc ⟨pa, pa, trivial⟩ f0 (p := idXY a ⊃ᶠ ∼ᶠ(twoIn α β)) (q := twoIn α β ⊃ᶠ ∼ᶠ(idXY a)) ⟨tI, t2⟩ ⟨t2, tI⟩ (by tauto5)
  exact kl [l1, l2, l3, l4]
end Members

section Props
variable [P : PrA as] [E : Cal G Ax as] (α β γ : Kls G as)

/-- **∗24·38**: α ∩ β = Λ .⊃: α ≠ β .∨. α = Λ . β = Λ. -/
theorem p24_38 [RdC Ax α] [RdC Ax β] : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⊃ᶠ ∼ᶠ(α ≐ β) ⋎ (α ≐ 𝚲 ⋏ β ≐ 𝚲)) := by
  have l1 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⋏ α ≐ β ⊃ᶠ α ∩ᶜ α ≐ 𝚲) := kl [cCap2 α β α, eqJoin (α ∩ᶜ α) (α ∩ᶜ β) 𝚲] -- ∗22·481, with the common factor before (T4.1)
  have l2 : Pr G Ax (α ∩ᶜ α ≐ 𝚲 ⊃ᶠ α ≐ 𝚲) := kl [k22_5 α, cEq1 (α ∩ᶜ α) α 𝚲] -- ∗22·5
  have l3 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⋏ α ≐ β ⊃ᶠ α ≐ 𝚲 ⋏ β ≐ 𝚲) := kl [l1, l2, k20_23 α β 𝚲] -- (1) ∗20·23
  have l4 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (α ≐ β ⊃ᶠ α ≐ 𝚲 ⋏ β ≐ 𝚲)) := kl [l3] -- (1) . Exp
  exact kl [l4] -- ∗4·6
/-- **∗24·39** [∗24·311 . ∗22·35]: α ∩ β = Λ .≡: x ∈ α .⊃ₓ. x ∼∈ β. -/
theorem p24_39 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ≡ᶠ allN as (∊α ⊃ᶠ ∼ᶠ∊β)) := by
  have l1 : Pr G Ax (α ⋐ −ᶜβ ≡ᶠ allN as (∊α ⊃ᶠ ∼ᶠ∊β)) := lnE (fc (fneg β) f0) (p := ∊α ⊃ᶠ ∊(−ᶜβ)) (by oks) (by oks) (by tauto5)
  exact kl [p24_311 α β, l1]
/-- ∗24·311 as it is cited in ∗24·4·47·481·494: α ∩ β = Λ .≡. β ⊂ − α. Uncited there: ∗22·51. -/
theorem m24_311 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ≡ᶠ β ⋐ −ᶜα) := kl [p24_311 β α, k22_51 α β, cEq1 (α ∩ᶜ β) (β ∩ᶜ α) 𝚲]
/-- (1) of ∗24·4: α ∩ β = Λ .≡. (α ∪ β) − α = β. -/
theorem p24_4_1 [RdC Ax β] : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ≡ᶠ (α ∪ᶜ β) −ᶜ α ≐ β) := by
  have l1 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ≡ᶠ β ⋐ −ᶜα) := m24_311 α β -- ∗24·311; uncited: ∗22·51
  have l2 : Pr G Ax (β ⋐ −ᶜα ≡ᶠ β −ᶜ α ≐ β) := k22_621 β (−ᶜα) -- ∗22·621
  have e : Pr G Ax ((α ∪ᶜ β) −ᶜ α ≐ β −ᶜ α) := tr (n1 _ (k22_57 α β)) (k22_9 β α) -- uncited here: ∗22·57
  have l3 : Pr G Ax (β −ᶜ α ≐ β ≡ᶠ (α ∪ᶜ β) −ᶜ α ≐ β) := kl [e, cEq1 ((α ∪ᶜ β) −ᶜ α) (β −ᶜ α) β] -- ∗22·9
  exact kl [l1, l2, l3]
/-- (2) of ∗24·4: α ∩ β = Λ .≡. (α ∪ β) − β = α. -/
theorem p24_4_2 [RdC Ax α] : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ≡ᶠ (α ∪ᶜ β) −ᶜ β ≐ α) := by
  have l1 : Pr G Ax (β ∩ᶜ α ≐ 𝚲 ≡ᶠ (β ∪ᶜ α) −ᶜ β ≐ α) := p24_4_1 β α -- (1) β, α / α, β
  exact kl [l1, k22_51 α β, cEq1 (α ∩ᶜ β) (β ∩ᶜ α) 𝚲, n1 (−ᶜβ) (k22_57 α β), cEq1 ((α ∪ᶜ β) −ᶜ β) ((β ∪ᶜ α) −ᶜ β) α] -- ∗22·51·57
/-- **∗24·4**: α ∩ β = Λ .≡. (α ∪ β) − α = β .≡. (α ∪ β) − β = α. -/
theorem p24_4 [RdC Ax α] [RdC Ax β] : Pr G Ax ((α ∩ᶜ β ≐ 𝚲 ≡ᶠ (α ∪ᶜ β) −ᶜ α ≐ β) ⋏ ((α ∪ᶜ β) −ᶜ α ≐ β ≡ᶠ (α ∪ᶜ β) −ᶜ β ≐ α)) := kl [p24_4_1 α β, p24_4_2 α β] -- (1) . (2)
/-- **∗24·401**: β ⊂ α .⊃. (β ∪ γ) − α = γ − α. -/
theorem p24_401 : Pr G Ax (β ⋐ α ⊃ᶠ (β ∪ᶜ γ) −ᶜ α ≐ γ −ᶜ α) := by
  have l1 : Pr G Ax ((β ∪ᶜ γ) −ᶜ α ≐ (β −ᶜ α) ∪ᶜ (γ −ᶜ α)) := eqSy (m22_68 β γ (−ᶜα)) -- (1) ∗22·68; uncited: ∗22·51
  have l2 : Pr G Ax (β ⋐ α ⊃ᶠ β −ᶜ α ≐ 𝚲) := kl [p24_3 β α] -- (2) ∗24·3
  have l3 : Pr G Ax (β ⋐ α ⊃ᶠ (β ∪ᶜ γ) −ᶜ α ≐ 𝚲 ∪ᶜ (γ −ᶜ α)) := kl [l1, l2, cCup1 (β −ᶜ α) 𝚲 (γ −ᶜ α), eqJoin ((β ∪ᶜ γ) −ᶜ α) ((β −ᶜ α) ∪ᶜ (γ −ᶜ α)) (𝚲 ∪ᶜ (γ −ᶜ α))] -- (1) . (2)
  have l4 : Pr G Ax (𝚲 ∪ᶜ (γ −ᶜ α) ≐ γ −ᶜ α) := tr (k22_57 𝚲 _) (p24_24 (γ −ᶜ α)) -- ∗24·24; uncited: ∗22·57
  exact kl [l3, l4, eqJoin ((β ∪ᶜ γ) −ᶜ α) (𝚲 ∪ᶜ (γ −ᶜ α)) (γ −ᶜ α)]
/-- **∗24·402**: α ∩ β = Λ . ξ ⊂ α . η ⊂ β .⊃. ξ ∩ η = Λ. -/
theorem p24_402 (ξ η : Kls G as) : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⋏ ξ ⋐ α ⋏ η ⋐ β ⊃ᶠ ξ ∩ᶜ η ≐ 𝚲) := by
  have l1 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⋏ ξ ⋐ α ⋏ η ⋐ β ⊃ᶠ ξ ∩ᶜ η ⋐ α ∩ᶜ β) := kl [k22_49 ξ α η β] -- ∗22·49
  have l2 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⋏ ξ ⋐ α ⋏ η ⋐ β ⊃ᶠ ξ ∩ᶜ η ⋐ 𝚲) := kl [l1, k22_55 (α ∩ᶜ β) 𝚲 (ξ ∩ᶜ η)] -- ∗22·55
  exact kl [l2, p24_13 (ξ ∩ᶜ η)] -- ∗24·13

/-! ## ∗24·41 to ∗24·46 (pp. 235–236) -/

/-- **∗24·41**: α = (α ∩ β) ∪ (α − β). -/
theorem p24_41 [RdC Ax α] : Pr G Ax (α ≐ (α ∩ᶜ β) ∪ᶜ (α −ᶜ β)) := by
  have l1 : Pr G Ax ((α ∩ᶜ β) ∪ᶜ (α −ᶜ β) ≐ α ∩ᶜ (β ∪ᶜ −ᶜβ)) := k22_68 α β (−ᶜβ) -- ∗22·68
  have l2 : Pr G Ax (α ∩ᶜ (β ∪ᶜ −ᶜβ) ≐ α ∩ᶜ 𝐕) := n2 α (p24_22 β) -- ∗24·22
  have l3 : Pr G Ax (α ∩ᶜ 𝐕 ≐ α) := p24_26 α -- ∗24·26
  exact eqSy (tr (tr l1 l2) l3)
/-- **∗24·411**: β ⊂ α .⊃. α = β ∪ (α − β). -/
theorem p24_411 [RdC Ax α] [RdC Ax β] : Pr G Ax (β ⋐ α ⊃ᶠ α ≐ β ∪ᶜ (α −ᶜ β)) := by
  have l1 : Pr G Ax (β ⋐ α ⊃ᶠ β ∪ᶜ (α −ᶜ β) ≐ (α ∩ᶜ β) ∪ᶜ (α −ᶜ β)) := kl [k22_633 β α (α −ᶜ β), u1 (α −ᶜ β) (k22_51 β α), -- ∗22·633; uncited: ∗22·51
    eqJoin (β ∪ᶜ (α −ᶜ β)) ((β ∩ᶜ α) ∪ᶜ (α −ᶜ β)) ((α ∩ᶜ β) ∪ᶜ (α −ᶜ β))]
  have l2 : Pr G Ax ((α ∩ᶜ β) ∪ᶜ (α −ᶜ β) ≐ α) := eqSy (p24_41 α β) -- ∗24·41
  exact kl [l1, l2, eqJoin (β ∪ᶜ (α −ᶜ β)) ((α ∩ᶜ β) ∪ᶜ (α −ᶜ β)) α, eqTurn (β ∪ᶜ (α −ᶜ β)) α]
/-- **∗24·412**: β ⊂ α . γ ⊂ β .⊃. (α − β) ∪ (β − γ) = α − γ. -/
theorem p24_412 [RdC Ax α] [RdC Ax β] : Pr G Ax (β ⋐ α ⋏ γ ⋐ β ⊃ᶠ (α −ᶜ β) ∪ᶜ (β −ᶜ γ) ≐ α −ᶜ γ) := by
  have l1 : Pr G Ax ((α −ᶜ β) ∪ᶜ (β −ᶜ γ) ≐ (((α −ᶜ β) ∩ᶜ γ) ∪ᶜ ((α −ᶜ β) −ᶜ γ)) ∪ᶜ (β −ᶜ γ)) := u1 _ (p24_41 (α −ᶜ β) γ) -- ∗24·41
  have e1 : Pr G Ax ((α −ᶜ β) ∩ᶜ γ ≐ α ∩ᶜ (γ −ᶜ β)) := tr (k22_52 α (−ᶜβ) γ) (n2 α (k22_51 (−ᶜβ) γ)) -- uncited: ∗22·52·51
  have e2 : Pr G Ax (β ⋐ α ⋏ γ ⋐ β ⊃ᶠ (α −ᶜ β) ∩ᶜ γ ≐ 𝚲) := kl [p24_3 γ β, cCap2 (γ −ᶜ β) 𝚲 α, e1, p24_23 α, eqJoin ((α −ᶜ β) ∩ᶜ γ) (α ∩ᶜ (γ −ᶜ β)) (α ∩ᶜ 𝚲), eqJoin ((α −ᶜ β) ∩ᶜ γ) (α ∩ᶜ 𝚲) 𝚲]
  have e3 : Pr G Ax (𝚲 ∪ᶜ ((α −ᶜ β) −ᶜ γ) ≐ (α −ᶜ β) −ᶜ γ) := tr (k22_57 𝚲 _) (p24_24 ((α −ᶜ β) −ᶜ γ)) -- uncited: ∗24·24, ∗22·57
  have e4 : Pr G Ax (β ⋐ α ⋏ γ ⋐ β ⊃ᶠ ((α −ᶜ β) ∩ᶜ γ) ∪ᶜ ((α −ᶜ β) −ᶜ γ) ≐ (α −ᶜ β) −ᶜ γ) := kl [e2, e3, cCup1 ((α −ᶜ β) ∩ᶜ γ) 𝚲 ((α −ᶜ β) −ᶜ γ),
    eqJoin (((α −ᶜ β) ∩ᶜ γ) ∪ᶜ ((α −ᶜ β) −ᶜ γ)) (𝚲 ∪ᶜ ((α −ᶜ β) −ᶜ γ)) ((α −ᶜ β) −ᶜ γ)]
  have l2 : Pr G Ax (β ⋐ α ⋏ γ ⋐ β ⊃ᶠ (((α −ᶜ β) ∩ᶜ γ) ∪ᶜ ((α −ᶜ β) −ᶜ γ)) ∪ᶜ (β −ᶜ γ) ≐ ((α −ᶜ β) −ᶜ γ) ∪ᶜ (β −ᶜ γ)) := kl [e4, cCup1 (((α −ᶜ β) ∩ᶜ γ) ∪ᶜ ((α −ᶜ β) −ᶜ γ)) ((α −ᶜ β) −ᶜ γ) (β −ᶜ γ)] -- ∗24·3·23
  have l3 : Pr G Ax (((α −ᶜ β) −ᶜ γ) ∪ᶜ (β −ᶜ γ) ≐ ((α −ᶜ β) ∪ᶜ β) −ᶜ γ) := m22_68 (α −ᶜ β) β (−ᶜγ) -- ∗22·68; uncited: ∗22·51
  have e5 : Pr G Ax (β ⋐ α ⊃ᶠ (α −ᶜ β) ∪ᶜ β ≐ α) := kl [p24_411 α β, k22_57 (α −ᶜ β) β, eqTurn α (β ∪ᶜ (α −ᶜ β)), eqJoin ((α −ᶜ β) ∪ᶜ β) (β ∪ᶜ (α −ᶜ β)) α] -- uncited: ∗22·57
  have l4 : Pr G Ax (β ⋐ α ⋏ γ ⋐ β ⊃ᶠ ((α −ᶜ β) ∪ᶜ β) −ᶜ γ ≐ α −ᶜ γ) := kl [e5, cCap1 ((α −ᶜ β) ∪ᶜ β) α (−ᶜγ)] -- ∗24·411
  exact kl [l1, l2, l3, l4, eqJoin ((α −ᶜ β) ∪ᶜ (β −ᶜ γ)) ((((α −ᶜ β) ∩ᶜ γ) ∪ᶜ ((α −ᶜ β) −ᶜ γ)) ∪ᶜ (β −ᶜ γ)) (((α −ᶜ β) −ᶜ γ) ∪ᶜ (β −ᶜ γ)),
    eqJoin ((α −ᶜ β) ∪ᶜ (β −ᶜ γ)) (((α −ᶜ β) −ᶜ γ) ∪ᶜ (β −ᶜ γ)) (((α −ᶜ β) ∪ᶜ β) −ᶜ γ), eqJoin ((α −ᶜ β) ∪ᶜ (β −ᶜ γ)) (((α −ᶜ β) ∪ᶜ β) −ᶜ γ) (α −ᶜ γ)]
/-- **∗24·42**: α ∩ β ⊂ γ . α − β ⊂ γ .≡. α ⊂ γ. -/
theorem p24_42 [RdC Ax α] : Pr G Ax (α ∩ᶜ β ⋐ γ ⋏ α −ᶜ β ⋐ γ ≡ᶠ α ⋐ γ) := by
  have l1 : Pr G Ax (α ∩ᶜ β ⋐ γ ⋏ α −ᶜ β ⋐ γ ≡ᶠ (α ∩ᶜ β) ∪ᶜ (α −ᶜ β) ⋐ γ) := k22_59 (α ∩ᶜ β) (α −ᶜ β) γ -- ∗22·59
  have l2 : Pr G Ax ((α ∩ᶜ β) ∪ᶜ (α −ᶜ β) ⋐ γ ≡ᶠ α ⋐ γ) := kl [p24_41 α β, cSub1 α ((α ∩ᶜ β) ∪ᶜ (α −ᶜ β)) γ] -- ∗24·41
  exact kl [l1, l2]
/-- **∗24·43**: α − β ⊂ γ .≡. α ⊂ β ∪ γ. -/
theorem p24_43 : Pr G Ax (α −ᶜ β ⋐ γ ≡ᶠ α ⋐ β ∪ᶜ γ) := by
  have a1 : Pr G Ax (allN as ((∊α ⋏ ∼ᶠ∊β ⊃ᶠ ∊γ) ≡ᶠ (∊α ⊃ᶠ ∊β ⋎ ∊γ))) := lnA f0 (by oks) (by tauto5) -- ∗5·6
  have a2 : Pr G Ax (allN as ((∊(α −ᶜ β) ⊃ᶠ ∊γ) ≡ᶠ (∊α ⊃ᶠ ∊β ⋎ ∊γ))) := lnA (fc ⟨by oks, a1⟩ (fc (fneg β) (fc (fcap α (−ᶜβ)) f0))) (by oks) (by tauto5) -- ∗22·35·33
  have a3 : Pr G Ax (allN as ((∊(α −ᶜ β) ⊃ᶠ ∊γ) ≡ᶠ (∊α ⊃ᶠ ∊(β ∪ᶜ γ)))) := lnA (fc ⟨by oks, a2⟩ (fc (fcup β γ) f0)) (by oks) (by tauto5) -- (1) ∗22·34
  exact lnE (fc ⟨by oks, a3⟩ f0) (p := ∊(α −ᶜ β) ⊃ᶠ ∊γ) (q := ∊α ⊃ᶠ ∊(β ∪ᶜ γ)) (by oks) (by oks) (by tauto5) -- (1) . ∗10·11·271
/-- **∗24·431**: (α ∪ γ) ∩ (β ∪ − γ) = (α ∩ β) ∪ (α − γ) ∪ (β ∩ γ). -/
theorem p24_431 : Pr G Ax ((α ∪ᶜ γ) ∩ᶜ (β ∪ᶜ −ᶜγ) ≐ ((α ∩ᶜ β) ∪ᶜ (α −ᶜ γ)) ∪ᶜ (β ∩ᶜ γ)) := by
  have l1 : Pr G Ax ((α ∪ᶜ γ) ∩ᶜ (β ∪ᶜ −ᶜγ) ≐ ((α ∪ᶜ γ) ∩ᶜ β) ∪ᶜ ((α ∪ᶜ γ) −ᶜ γ)) := eqSy (k22_68 (α ∪ᶜ γ) β (−ᶜγ)) -- ∗22·68
  have l2 : Pr G Ax (((α ∪ᶜ γ) ∩ᶜ β) ∪ᶜ ((α ∪ᶜ γ) −ᶜ γ) ≐ (((α ∩ᶜ β) ∪ᶜ (γ ∩ᶜ β)) ∪ᶜ (α −ᶜ γ)) ∪ᶜ (γ −ᶜ γ)) := -- ∗22·68; uncited here: ∗22·51·7
    tr (tr (u1 _ (eqSy (m22_68 α γ β))) (u2 _ (eqSy (m22_68 α γ (−ᶜγ))))) (eqSy (k22_7 ((α ∩ᶜ β) ∪ᶜ (γ ∩ᶜ β)) (α −ᶜ γ) (γ −ᶜ γ)))
  have l3 : Pr G Ax ((((α ∩ᶜ β) ∪ᶜ (γ ∩ᶜ β)) ∪ᶜ (α −ᶜ γ)) ∪ᶜ (γ −ᶜ γ) ≐ (((α ∩ᶜ β) ∪ᶜ (γ ∩ᶜ β)) ∪ᶜ (α −ᶜ γ)) ∪ᶜ 𝚲) := u2 _ (p24_21 γ) -- ∗24·21
  have l4 : Pr G Ax ((((α ∩ᶜ β) ∪ᶜ (γ ∩ᶜ β)) ∪ᶜ (α −ᶜ γ)) ∪ᶜ 𝚲 ≐ ((α ∩ᶜ β) ∪ᶜ (γ ∩ᶜ β)) ∪ᶜ (α −ᶜ γ)) := p24_24 _ -- ∗24·24
  have l5 : Pr G Ax (((α ∩ᶜ β) ∪ᶜ (γ ∩ᶜ β)) ∪ᶜ (α −ᶜ γ) ≐ ((α ∩ᶜ β) ∪ᶜ (α −ᶜ γ)) ∪ᶜ (β ∩ᶜ γ)) := -- ∗22·51·57; uncited: ∗22·7
    tr (tr (tr (u1 _ (u2 _ (k22_51 γ β))) (k22_7 (α ∩ᶜ β) (β ∩ᶜ γ) (α −ᶜ γ))) (u2 _ (k22_57 (β ∩ᶜ γ) (α −ᶜ γ)))) (eqSy (k22_7 (α ∩ᶜ β) (α −ᶜ γ) (β ∩ᶜ γ)))
  exact tr (tr (tr (tr l1 l2) l3) l4) l5
/-- **∗24·432**: (α − γ) ∪ (β ∩ γ) = (α ∩ β) ∪ (α − γ) ∪ (β ∩ γ). -/
theorem p24_432 : Pr G Ax ((α −ᶜ γ) ∪ᶜ (β ∩ᶜ γ) ≐ ((α ∩ᶜ β) ∪ᶜ (α −ᶜ γ)) ∪ᶜ (β ∩ᶜ γ)) := by
  have l1 : Pr G Ax (α ∩ᶜ β ≐ (α ∩ᶜ β) ∩ᶜ (γ ∪ᶜ −ᶜγ)) := -- ∗24·22·35; uncited: ∗22·51
    eqSy (tr (k22_51 (α ∩ᶜ β) (γ ∪ᶜ −ᶜγ)) (kl [p24_22 γ, p24_35 (γ ∪ᶜ −ᶜγ) (α ∩ᶜ β)]))
  have l2 : Pr G Ax ((α ∩ᶜ β) ∩ᶜ (γ ∪ᶜ −ᶜγ) ≐ ((α ∩ᶜ β) ∩ᶜ γ) ∪ᶜ ((α ∩ᶜ β) −ᶜ γ)) := eqSy (k22_68 (α ∩ᶜ β) γ (−ᶜγ)) -- ∗22·68
  have l3 : Pr G Ax (((α ∩ᶜ β) ∩ᶜ γ) ∪ᶜ ((α ∩ᶜ β) −ᶜ γ) ≐ ((α ∩ᶜ β) ∩ᶜ γ) ∪ᶜ ((α −ᶜ γ) ∩ᶜ β)) := -- ∗22·51; uncited: ∗22·52
    u2 _ (tr (tr (k22_52 α β (−ᶜγ)) (n2 α (k22_51 β (−ᶜγ)))) (eqSy (k22_52 α (−ᶜγ) β)))
  have l4 : Pr G Ax ((α ∩ᶜ β) ∪ᶜ (α −ᶜ γ) ≐ (((α ∩ᶜ β) ∩ᶜ γ) ∪ᶜ ((α −ᶜ γ) ∩ᶜ β)) ∪ᶜ (α −ᶜ γ)) := kl [tr (tr l1 l2) l3, k22_551 (α ∩ᶜ β) (((α ∩ᶜ β) ∩ᶜ γ) ∪ᶜ ((α −ᶜ γ) ∩ᶜ β)) (α −ᶜ γ)] -- ∗22·551
  have l5 : Pr G Ax ((((α ∩ᶜ β) ∩ᶜ γ) ∪ᶜ ((α −ᶜ γ) ∩ᶜ β)) ∪ᶜ (α −ᶜ γ) ≐ ((α ∩ᶜ β) ∩ᶜ γ) ∪ᶜ (α −ᶜ γ)) := -- ∗22·63; uncited: ∗22·7·57
    tr (k22_7 ((α ∩ᶜ β) ∩ᶜ γ) ((α −ᶜ γ) ∩ᶜ β) (α −ᶜ γ)) (u2 _ (tr (k22_57 ((α −ᶜ γ) ∩ᶜ β) (α −ᶜ γ)) (k22_63 (α −ᶜ γ) β)))
  have l6 : Pr G Ax (((α ∩ᶜ β) ∩ᶜ γ) ∪ᶜ (α −ᶜ γ) ≐ (α −ᶜ γ) ∪ᶜ ((α ∩ᶜ β) ∩ᶜ γ)) := k22_57 _ _ -- ∗22·57
  have l7 : Pr G Ax (((α ∩ᶜ β) ∪ᶜ (α −ᶜ γ)) ∪ᶜ (β ∩ᶜ γ) ≐ ((α −ᶜ γ) ∪ᶜ ((α ∩ᶜ β) ∩ᶜ γ)) ∪ᶜ (β ∩ᶜ γ)) := kl [tr (tr l4 l5) l6, k22_551 ((α ∩ᶜ β) ∪ᶜ (α −ᶜ γ)) ((α −ᶜ γ) ∪ᶜ ((α ∩ᶜ β) ∩ᶜ γ)) (β ∩ᶜ γ)] -- ∗22·551
  have e : Pr G Ax (((α ∩ᶜ β) ∩ᶜ γ) ∪ᶜ (β ∩ᶜ γ) ≐ β ∩ᶜ γ) := -- uncited: ∗22·52·51·57
    tr (tr (u1 _ (tr (k22_52 α β γ) (k22_51 α (β ∩ᶜ γ)))) (k22_57 ((β ∩ᶜ γ) ∩ᶜ α) (β ∩ᶜ γ))) (k22_63 (β ∩ᶜ γ) α)
  have l8 : Pr G Ax (((α −ᶜ γ) ∪ᶜ ((α ∩ᶜ β) ∩ᶜ γ)) ∪ᶜ (β ∩ᶜ γ) ≐ (α −ᶜ γ) ∪ᶜ (β ∩ᶜ γ)) := tr (k22_7 (α −ᶜ γ) ((α ∩ᶜ β) ∩ᶜ γ) (β ∩ᶜ γ)) (u2 _ e) -- ∗22·63; uncited: ∗22·7
  exact eqSy (tr l7 l8)
/-- **∗24·44** [∗24·431·432]: (α ∪ γ) ∩ (β ∪ − γ) = (α ∩ − γ) ∪ (β ∩ γ). -/
theorem p24_44 : Pr G Ax ((α ∪ᶜ γ) ∩ᶜ (β ∪ᶜ −ᶜγ) ≐ (α ∩ᶜ −ᶜγ) ∪ᶜ (β ∩ᶜ γ)) := tr (p24_431 α β γ) (eqSy (p24_432 α β γ))
/-- **∗24·45**: (α ∩ γ) ∪ (β − γ) = Λ .≡. β ⊂ γ . γ ⊂ − α. -/
theorem p24_45 : Pr G Ax ((α ∩ᶜ γ) ∪ᶜ (β −ᶜ γ) ≐ 𝚲 ≡ᶠ β ⋐ γ ⋏ γ ⋐ −ᶜα) := by
  have l1 : Pr G Ax ((α ∩ᶜ γ) ∪ᶜ (β −ᶜ γ) ≐ 𝚲 ≡ᶠ α ∩ᶜ γ ≐ 𝚲 ⋏ β −ᶜ γ ≐ 𝚲) := p24_32 (α ∩ᶜ γ) (β −ᶜ γ) -- ∗24·32
  have l2 : Pr G Ax (α ∩ᶜ γ ≐ 𝚲 ⋏ β −ᶜ γ ≐ 𝚲 ≡ᶠ γ ⋐ −ᶜα ⋏ β ⋐ γ) := kl [p24_3 β γ, m24_311 α γ] -- ∗24·3·311; uncited: ∗22·51
  exact kl [l1, l2]
/-- **∗24·46**: (α ∩ γ) ∪ (β − γ) = Λ .⊃. α ∩ β = Λ. -/
theorem p24_46 [RdC Ax β] : Pr G Ax ((α ∩ᶜ γ) ∪ᶜ (β −ᶜ γ) ≐ 𝚲 ⊃ᶠ α ∩ᶜ β ≐ 𝚲) := by
  have l1 : Pr G Ax ((α ∩ᶜ γ) ∪ᶜ (β −ᶜ γ) ≐ 𝚲 ⊃ᶠ β ⋐ −ᶜα) := kl [p24_45 α β γ, k22_44 β γ (−ᶜα)] -- ∗24·45 . ∗22·44
  have l2 : Pr G Ax (β ⋐ −ᶜα ⊃ᶠ α ⋐ −ᶜβ) := kl [k22_811 α β] -- ∗22·811
  have l3 : Pr G Ax (α ⋐ −ᶜβ ⊃ᶠ α ∩ᶜ β ≐ 𝚲) := kl [p24_311 α β] -- ∗24·311
  exact kl [l1, l2, l3]

/-! ## ∗24·47 to ∗24·495 (pp. 236–239) -/

/-- **∗24·47**: α ∩ β = Λ . α ∪ β = γ .≡. α ⊂ γ . β = γ − α. -/
theorem p24_47 [RdC Ax β] [RdC Ax γ] : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⋏ α ∪ᶜ β ≐ γ ≡ᶠ α ⋐ γ ⋏ β ≐ γ −ᶜ α) := by
  have l1 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ≡ᶠ β ⋐ −ᶜα) := m24_311 α β -- (1) ∗24·311; uncited: ∗22·51
  have l2 : Pr G Ax (α ∪ᶜ β ≐ γ ≡ᶠ α ∪ᶜ β ⋐ γ ⋏ γ ⋐ α ∪ᶜ β) := kl [k22_41 (α ∪ᶜ β) γ] -- ∗22·41
  have l3 : Pr G Ax (α ∪ᶜ β ⋐ γ ⋏ γ ⋐ α ∪ᶜ β ≡ᶠ α ⋐ γ ⋏ β ⋐ γ ⋏ γ −ᶜ α ⋐ β) := kl [k22_59 α β γ, p24_43 γ α β] -- (2) ∗22·59 . ∗24·43
  have l4 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⋏ α ∪ᶜ β ≐ γ ≡ᶠ β ⋐ −ᶜα ⋏ α ⋐ γ ⋏ β ⋐ γ ⋏ γ −ᶜ α ⋐ β) := kl [l1, l2, l3] -- (1) . (2)
  have l5 : Pr G Ax (β ⋐ −ᶜα ⋏ α ⋐ γ ⋏ β ⋐ γ ⋏ γ −ᶜ α ⋐ β ≡ᶠ α ⋐ γ ⋏ β ⋐ γ ⋏ β ⋐ −ᶜα ⋏ γ −ᶜ α ⋐ β) := kl [] -- ∗4·3
  have l6 : Pr G Ax (α ⋐ γ ⋏ β ⋐ γ ⋏ β ⋐ −ᶜα ⋏ γ −ᶜ α ⋐ β ≡ᶠ α ⋐ γ ⋏ β ⋐ γ −ᶜ α ⋏ γ −ᶜ α ⋐ β) := kl [k22_45 β γ (−ᶜα)] -- ∗22·45
  have l7 : Pr G Ax (α ⋐ γ ⋏ β ⋐ γ −ᶜ α ⋏ γ −ᶜ α ⋐ β ≡ᶠ α ⋐ γ ⋏ β ≐ γ −ᶜ α) := kl [k22_41 β (γ −ᶜ α)] -- ∗22·41
  exact kl [l4, l5, l6, l7]
section
variable (ξ ξ' η η' : Kls G as)
/-- (8) of ∗24·48, with the hypothesis that it uses. "Similarly" (9) is this with β, α, η, η', ξ, ξ' for α, β, ξ, ξ', η, η'. -/
theorem p24_48_8 [RdC Ax ξ] [RdC Ax ξ'] : Pr G Ax (ξ ⋐ α ⋏ ξ' ⋐ α ⋏ η ⋐ β ⋏ η' ⋐ β ⋏ α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (ξ ∪ᶜ η ≐ ξ' ∪ᶜ η' ⊃ᶠ ξ ≐ ξ')) := by
  have l2a : Pr G Ax (ξ ∪ᶜ η ≐ ξ' ∪ᶜ η' ⊃ᶠ (ξ ∪ᶜ η) ∩ᶜ α ≐ (ξ' ∪ᶜ η') ∩ᶜ α) := k22_481 (ξ ∪ᶜ η) (ξ' ∪ᶜ η') α -- ∗22·481
  have l2 : Pr G Ax (ξ ∪ᶜ η ≐ ξ' ∪ᶜ η' ⊃ᶠ (ξ ∩ᶜ α) ∪ᶜ (η ∩ᶜ α) ≐ (ξ' ∩ᶜ α) ∪ᶜ (η' ∩ᶜ α)) := kl [l2a, m22_68 ξ η α, eqSy (m22_68 ξ' η' α), -- (2) ∗22·68; uncited: ∗22·51
    eqJoin ((ξ ∩ᶜ α) ∪ᶜ (η ∩ᶜ α)) ((ξ ∪ᶜ η) ∩ᶜ α) ((ξ' ∪ᶜ η') ∩ᶜ α), eqJoin ((ξ ∩ᶜ α) ∪ᶜ (η ∩ᶜ α)) ((ξ' ∪ᶜ η') ∩ᶜ α) ((ξ' ∩ᶜ α) ∪ᶜ (η' ∩ᶜ α))]
  have l3a : Pr G Ax ((ξ ⋐ α ⊃ᶠ ξ ∩ᶜ α ≐ ξ) ⋏ (ξ' ⋐ α ⊃ᶠ ξ' ∩ᶜ α ≐ ξ')) := kl [k22_621 ξ α, k22_621 ξ' α] -- ∗22·621
  have l3 : Pr G Ax (ξ ⋐ α ⋏ ξ' ⋐ α ⊃ᶠ ξ ∩ᶜ α ≐ ξ ⋏ ξ' ∩ᶜ α ≐ ξ') := kl [l3a] -- (3) ∗3·47
  have l4 : ∀ η : Kls G as, Pr G Ax (η ⋐ β ⋏ α ∩ᶜ β ≐ 𝚲 ⊃ᶠ η ∩ᶜ α ≐ 𝚲) := fun η => by -- (4), and "Similarly" (5)
    have a1 : Pr G Ax (η ⋐ β ⊃ᶠ η ∩ᶜ α ⋐ α ∩ᶜ β) := kl [k22_48 η β α, k22_51 β α, cSub2 (β ∩ᶜ α) (α ∩ᶜ β) (η ∩ᶜ α)] -- ∗22·48; uncited: ∗22·51
    have a2 : Pr G Ax (η ⋐ β ⋏ α ∩ᶜ β ≐ 𝚲 ⊃ᶠ η ∩ᶜ α ⋐ 𝚲) := kl [a1, k22_55 (α ∩ᶜ β) 𝚲 (η ∩ᶜ α)] -- ∗22·55
    exact kl [a2, p24_13 (η ∩ᶜ α)] -- ∗24·13
  have l6 : ∀ (ξ η : Kls G as) [RdC Ax ξ], Pr G Ax (ξ ∩ᶜ α ≐ ξ ⋏ η ∩ᶜ α ≐ 𝚲 ⊃ᶠ (ξ ∩ᶜ α) ∪ᶜ (η ∩ᶜ α) ≐ ξ) := fun ξ η _ => by -- (6), and (7)
    have a1 : Pr G Ax (ξ ∩ᶜ α ≐ ξ ⋏ η ∩ᶜ α ≐ 𝚲 ⊃ᶠ (ξ ∩ᶜ α) ∪ᶜ (η ∩ᶜ α) ≐ ξ ∪ᶜ 𝚲) := kl [cCup1 (ξ ∩ᶜ α) ξ (η ∩ᶜ α), cCup2 (η ∩ᶜ α) 𝚲 ξ, eqJoin ((ξ ∩ᶜ α) ∪ᶜ (η ∩ᶜ α)) (ξ ∪ᶜ (η ∩ᶜ α)) (ξ ∪ᶜ 𝚲)] -- (3) . (4)
    exact kl [a1, p24_24 ξ, eqJoin ((ξ ∩ᶜ α) ∪ᶜ (η ∩ᶜ α)) (ξ ∪ᶜ 𝚲) ξ] -- ∗24·24
  exact kl [l2, l3, l4 η, l4 η', l6 ξ η, l6 ξ' η', eqTurn ((ξ ∩ᶜ α) ∪ᶜ (η ∩ᶜ α)) ξ, eqJoin ξ ((ξ ∩ᶜ α) ∪ᶜ (η ∩ᶜ α)) ((ξ' ∩ᶜ α) ∪ᶜ (η' ∩ᶜ α)), eqJoin ξ ((ξ' ∩ᶜ α) ∪ᶜ (η' ∩ᶜ α)) ξ'] -- (8): (2) . (6) . (7)
/-- **∗24·48**: ξ ⊂ α . ξ' ⊂ α . η ⊂ β . η' ⊂ β . α ∩ β = Λ .⊃: ξ ∪ η = ξ' ∪ η' .≡. ξ = ξ' . η = η'. -/
theorem p24_48 [RdC Ax ξ] [RdC Ax ξ'] [RdC Ax η] [RdC Ax η'] :
    Pr G Ax (ξ ⋐ α ⋏ ξ' ⋐ α ⋏ η ⋐ β ⋏ η' ⋐ β ⋏ α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (ξ ∪ᶜ η ≐ ξ' ∪ᶜ η' ≡ᶠ ξ ≐ ξ' ⋏ η ≐ η')) := by
  have l1 : Pr G Ax (ξ ≐ ξ' ⋏ η ≐ η' ⊃ᶠ ξ ∪ᶜ η ≐ ξ' ∪ᶜ η') := k22_73 ξ η ξ' η' -- (1) ∗22·73
  have l9 : Pr G Ax (ξ ⋐ α ⋏ ξ' ⋐ α ⋏ η ⋐ β ⋏ η' ⋐ β ⋏ α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (ξ ∪ᶜ η ≐ ξ' ∪ᶜ η' ⊃ᶠ η ≐ η')) := -- (9) "Similarly"; uncited: ∗22·51·57
    kl [p24_48_8 β α η η' ξ ξ', k22_51 β α, cEq1 (β ∩ᶜ α) (α ∩ᶜ β) 𝚲, k22_57 η ξ, k22_57 ξ' η', eqJoin (η ∪ᶜ ξ) (ξ ∪ᶜ η) (ξ' ∪ᶜ η'), eqJoin (η ∪ᶜ ξ) (ξ' ∪ᶜ η') (η' ∪ᶜ ξ')]
  exact kl [l1, p24_48_8 α β ξ ξ' η η', l9] -- (1) . (8) . (9)
end
/-- **∗24·481**: α ∩ β = Λ . α ∩ γ = Λ .⊃: α ∪ β = α ∪ γ .≡. β = γ. -/
theorem p24_481 [RdC Ax α] [RdC Ax β] [RdC Ax γ] : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⋏ α ∩ᶜ γ ≐ 𝚲 ⊃ᶠ (α ∪ᶜ β ≐ α ∪ᶜ γ ≡ᶠ β ≐ γ)) := by
  have l1 : Pr G Ax (α ⋐ α ⋏ α ⋐ α ⋏ β ⋐ −ᶜα ⋏ γ ⋐ −ᶜα ⋏ α −ᶜ α ≐ 𝚲 ⊃ᶠ (α ∪ᶜ β ≐ α ∪ᶜ γ ≡ᶠ α ≐ α ⋏ β ≐ γ)) := p24_48 α (−ᶜα) α α β γ -- (1) ∗24·48
  have l2a : Pr G Ax (α ⋐ α ⋏ α ⋐ α ⋏ β ⋐ −ᶜα ⋏ γ ⋐ −ᶜα ⋏ α −ᶜ α ≐ 𝚲 ≡ᶠ β ⋐ −ᶜα ⋏ γ ⋐ −ᶜα) := kl [k22_42 α, p24_21 α] -- ∗22·42 . ∗24·21
  have l2 : Pr G Ax (β ⋐ −ᶜα ⋏ γ ⋐ −ᶜα ≡ᶠ α ∩ᶜ β ≐ 𝚲 ⋏ α ∩ᶜ γ ≐ 𝚲) := kl [m24_311 α β, m24_311 α γ] -- (2) ∗24·311; uncited: ∗22·51
  have l3 : Pr G Ax (α ≐ α ⋏ β ≐ γ ≡ᶠ β ≐ γ) := kl [k20_2 α] -- (3) ∗20·2 . ∗4·73
  exact kl [l1, l2a, l2, l3]
/-- **∗24·482** [∗24·48 α, β / ξ', η' . ∗22·42]: ξ ⊂ α . η ⊂ β . α ∩ β = Λ .⊃: ξ ∪ η = α ∪ β .≡. ξ = α . η = β. -/
theorem p24_482 (ξ η : Kls G as) [RdC Ax α] [RdC Ax β] [RdC Ax ξ] [RdC Ax η] : Pr G Ax (ξ ⋐ α ⋏ η ⋐ β ⋏ α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (ξ ∪ᶜ η ≐ α ∪ᶜ β ≡ᶠ ξ ≐ α ⋏ η ≐ β)) :=
  kl [p24_48 α β ξ α η β, k22_42 α, k22_42 β]
/-- **∗24·49**: α ∩ β = Λ .⊃: α ⊂ β ∪ γ .≡. α ⊂ γ. -/
theorem p24_49 [RdC Ax α] : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (α ⋐ β ∪ᶜ γ ≡ᶠ α ⋐ γ)) := by
  have l1a : Pr G Ax (α ⋐ β ∪ᶜ γ ≡ᶠ α ≐ α ∩ᶜ (β ∪ᶜ γ)) := kl [k22_621 α (β ∪ᶜ γ), eqTurn α (α ∩ᶜ (β ∪ᶜ γ))] -- ∗22·621
  have l1 : Pr G Ax (α ⋐ β ∪ᶜ γ ≡ᶠ α ≐ (α ∩ᶜ β) ∪ᶜ (α ∩ᶜ γ)) := kl [l1a, k22_68 α β γ, cEq2 ((α ∩ᶜ β) ∪ᶜ (α ∩ᶜ γ)) (α ∩ᶜ (β ∪ᶜ γ)) α] -- (1) ∗22·68
  have e : Pr G Ax (𝚲 ∪ᶜ (α ∩ᶜ γ) ≐ α ∩ᶜ γ) := tr (k22_57 𝚲 _) (p24_24 (α ∩ᶜ γ)) -- uncited: ∗22·57
  have l2 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (α ∩ᶜ β) ∪ᶜ (α ∩ᶜ γ) ≐ α ∩ᶜ γ) := kl [cCup1 (α ∩ᶜ β) 𝚲 (α ∩ᶜ γ), e, eqJoin ((α ∩ᶜ β) ∪ᶜ (α ∩ᶜ γ)) (𝚲 ∪ᶜ (α ∩ᶜ γ)) (α ∩ᶜ γ)] -- (2) ∗24·24
  have l3 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (α ⋐ β ∪ᶜ γ ≡ᶠ α ≐ α ∩ᶜ γ)) := kl [l1, l2, cEq2 ((α ∩ᶜ β) ∪ᶜ (α ∩ᶜ γ)) (α ∩ᶜ γ) α] -- (1) . (2)
  have l4 : Pr G Ax (α ≐ α ∩ᶜ γ ≡ᶠ α ⋐ γ) := kl [k22_621 α γ, eqTurn α (α ∩ᶜ γ)] -- ∗22·621
  exact kl [l3, l4]
/-- **∗24·491**: β ∩ γ = Λ . α ⊂ β ∪ γ .⊃. α − β = α ∩ γ . α − γ = α ∩ β . α = (α − β) ∪ (α − γ). -/
theorem p24_491 [RdC Ax α] [RdC Ax β] [RdC Ax γ] : Pr G Ax (β ∩ᶜ γ ≐ 𝚲 ⋏ α ⋐ β ∪ᶜ γ ⊃ᶠ α −ᶜ β ≐ α ∩ᶜ γ ⋏ α −ᶜ γ ≐ α ∩ᶜ β ⋏ α ≐ (α −ᶜ β) ∪ᶜ (α −ᶜ γ)) := by
  have l1a : Pr G Ax (β ∩ᶜ γ ≐ 𝚲 ⋏ α ⋐ β ∪ᶜ γ ⊃ᶠ α ≐ α ∩ᶜ (β ∪ᶜ γ)) := kl [k22_621 α (β ∪ᶜ γ), eqTurn α (α ∩ᶜ (β ∪ᶜ γ))] -- ∗22·621
  -- (1), and "Similarly" (2): δ is γ or β, ε the other
  have l1 : ∀ δ ε : Kls G as, [RdC Ax δ] → [RdC Ax ε] → Pr G Ax (β ∩ᶜ γ ≐ 𝚲 ⊃ᶠ (β ∪ᶜ γ) −ᶜ δ ≐ ε) → Pr G Ax (β ∩ᶜ γ ≐ 𝚲 ⋏ α ⋐ β ∪ᶜ γ ⊃ᶠ α −ᶜ δ ≐ α ∩ᶜ ε) := fun δ ε _ _ d => by
    have a1 : Pr G Ax (β ∩ᶜ γ ≐ 𝚲 ⋏ α ⋐ β ∪ᶜ γ ⊃ᶠ α −ᶜ δ ≐ (α ∩ᶜ (β ∪ᶜ γ)) −ᶜ δ) := kl [l1a, k22_481 α (α ∩ᶜ (β ∪ᶜ γ)) (−ᶜδ)] -- ∗22·481
    have a2 : Pr G Ax (β ∩ᶜ γ ≐ 𝚲 ⊃ᶠ (α ∩ᶜ (β ∪ᶜ γ)) −ᶜ δ ≐ α ∩ᶜ ε) := kl [d, k22_52 α (β ∪ᶜ γ) (−ᶜδ), cCap2 ((β ∪ᶜ γ) −ᶜ δ) ε α, eqJoin ((α ∩ᶜ (β ∪ᶜ γ)) −ᶜ δ) (α ∩ᶜ ((β ∪ᶜ γ) −ᶜ δ)) (α ∩ᶜ ε)] -- ∗24·4; uncited: ∗22·52
    exact kl [a1, a2, eqJoin (α −ᶜ δ) ((α ∩ᶜ (β ∪ᶜ γ)) −ᶜ δ) (α ∩ᶜ ε)]
  have b1 := l1 γ β (kl [p24_4 β γ])
  have b2 := l1 β γ (kl [p24_4 β γ])
  have l3a : Pr G Ax (β ∩ᶜ γ ≐ 𝚲 ⋏ α ⋐ β ∪ᶜ γ ⊃ᶠ (α −ᶜ β) ∪ᶜ (α −ᶜ γ) ≐ (α ∩ᶜ γ) ∪ᶜ (α ∩ᶜ β)) := kl [b1, b2, k22_73 (α −ᶜ β) (α −ᶜ γ) (α ∩ᶜ γ) (α ∩ᶜ β)] -- (1) . (2)
  have l3b : Pr G Ax ((α ∩ᶜ γ) ∪ᶜ (α ∩ᶜ β) ≐ α ∩ᶜ (γ ∪ᶜ β)) := k22_68 α γ β -- ∗22·68
  have l3c : Pr G Ax (β ∩ᶜ γ ≐ 𝚲 ⋏ α ⋐ β ∪ᶜ γ ⊃ᶠ α ∩ᶜ (γ ∪ᶜ β) ≐ α) := kl [k22_621 α (β ∪ᶜ γ), n2 α (k22_57 γ β), eqJoin (α ∩ᶜ (γ ∪ᶜ β)) (α ∩ᶜ (β ∪ᶜ γ)) α] -- (3) ∗22·621; uncited: ∗22·57
  exact kl [b1, b2, l3a, l3b, l3c, eqJoin ((α −ᶜ β) ∪ᶜ (α −ᶜ γ)) ((α ∩ᶜ γ) ∪ᶜ (α ∩ᶜ β)) (α ∩ᶜ (γ ∪ᶜ β)), eqJoin ((α −ᶜ β) ∪ᶜ (α −ᶜ γ)) (α ∩ᶜ (γ ∪ᶜ β)) α, eqTurn α ((α −ᶜ β) ∪ᶜ (α −ᶜ γ))] -- (1) . (2) . (3)
/-- **∗24·492**: β ⊂ α . α − β = γ .⊃. α − γ = β. -/
theorem p24_492 [RdC Ax α] [RdC Ax β] [RdC Ax γ] : Pr G Ax (β ⋐ α ⋏ α −ᶜ β ≐ γ ⊃ᶠ α −ᶜ γ ≐ β) := by
  have l1 : Pr G Ax (β ⋐ α ⋏ α −ᶜ β ≐ γ ⊃ᶠ α −ᶜ γ ≐ α −ᶜ (α −ᶜ β)) := kl [eqTurn (α −ᶜ β) γ, cNeg γ (α −ᶜ β), cCap2 (−ᶜγ) (−ᶜ(α −ᶜ β)) α] -- ∗22·481, with the common factor before (T4.1)
  have l2 : Pr G Ax (α −ᶜ (α −ᶜ β) ≐ α ∩ᶜ (−ᶜα ∪ᶜ β)) := n2 α (tr (kl [n1 (−ᶜβ) (eqSy (k22_8 α)), cNeg (α −ᶜ β) (−ᶜ(−ᶜα) −ᶜ β)]) (k22_86 (−ᶜα) β)) -- ∗22·8·86
  have l3 : Pr G Ax (α ∩ᶜ (−ᶜα ∪ᶜ β) ≐ α ∩ᶜ β) := -- ∗22·8·9; uncited: ∗22·51·57
    tr (tr (tr (tr (n1 _ (eqSy (k22_8 α))) (k22_51 (−ᶜ(−ᶜα)) (−ᶜα ∪ᶜ β))) (n1 _ (k22_57 (−ᶜα) β))) (k22_9 β (−ᶜα))) (tr (n2 β (k22_8 α)) (k22_51 β α))
  have l4 : Pr G Ax (β ⋐ α ⋏ α −ᶜ β ≐ γ ⊃ᶠ α ∩ᶜ β ≐ β) := kl [k22_621 β α, k22_51 α β, eqJoin (α ∩ᶜ β) (β ∩ᶜ α) β] -- ∗22·621; uncited: ∗22·51
  exact kl [l1, l2, l3, l4, eqJoin (α −ᶜ γ) (α −ᶜ (α −ᶜ β)) (α ∩ᶜ (−ᶜα ∪ᶜ β)), eqJoin (α −ᶜ γ) (α ∩ᶜ (−ᶜα ∪ᶜ β)) (α ∩ᶜ β), eqJoin (α −ᶜ γ) (α ∩ᶜ β) β]
/-- **∗24·493**: β ∩ γ = Λ .⊃. α = (α − β) ∪ (α − γ). -/
theorem p24_493 [RdC Ax α] : Pr G Ax (β ∩ᶜ γ ≐ 𝚲 ⊃ᶠ α ≐ (α −ᶜ β) ∪ᶜ (α −ᶜ γ)) := by
  have l1 : Pr G Ax (β ∩ᶜ γ ≐ 𝚲 ⊃ᶠ −ᶜβ ∪ᶜ −ᶜγ ≐ 𝐕) := kl [p24_17 (−ᶜ(β ∩ᶜ γ)), k22_8 (β ∩ᶜ γ), cEq1 (−ᶜ(−ᶜ(β ∩ᶜ γ))) (β ∩ᶜ γ) 𝚲, k22_84 β γ, cEq1 (−ᶜ(β ∩ᶜ γ)) (−ᶜβ ∪ᶜ −ᶜγ) 𝐕] -- ∗22·84 . ∗24·17; uncited: ∗22·8
  have l2 : Pr G Ax (β ∩ᶜ γ ≐ 𝚲 ⊃ᶠ α ≐ α ∩ᶜ (−ᶜβ ∪ᶜ −ᶜγ)) := kl [l1, p24_26 α, cCap2 (−ᶜβ ∪ᶜ −ᶜγ) 𝐕 α, eqJoin (α ∩ᶜ (−ᶜβ ∪ᶜ −ᶜγ)) (α ∩ᶜ 𝐕) α, eqTurn α (α ∩ᶜ (−ᶜβ ∪ᶜ −ᶜγ))] -- ∗24·26
  have l3 : Pr G Ax (α ∩ᶜ (−ᶜβ ∪ᶜ −ᶜγ) ≐ (α −ᶜ β) ∪ᶜ (α −ᶜ γ)) := eqSy (k22_68 α (−ᶜβ) (−ᶜγ)) -- ∗22·68
  exact kl [l2, l3, eqJoin α (α ∩ᶜ (−ᶜβ ∪ᶜ −ᶜγ)) ((α −ᶜ β) ∪ᶜ (α −ᶜ γ))]
/-- (4) of ∗24·494: … ⊃. (ξ ∪ η) − α = η. -/
theorem p24_494_4 (ξ η : Kls G as) [RdC Ax η] : Pr G Ax (ξ ⋐ α ⋏ η ⋐ β ⋏ α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (ξ ∪ᶜ η) −ᶜ α ≐ η) := by
  have l1 : Pr G Ax (ξ ⋐ α ⋏ η ⋐ β ⋏ α ∩ᶜ β ≐ 𝚲 ⊃ᶠ ξ −ᶜ α ≐ 𝚲) := kl [p24_3 ξ α] -- (1) ∗24·3
  have l2a : Pr G Ax (ξ ⋐ α ⋏ η ⋐ β ⋏ α ∩ᶜ β ≐ 𝚲 ⊃ᶠ β ⋐ −ᶜα) := kl [m24_311 α β] -- ∗24·311; uncited: ∗22·51
  have l2b : Pr G Ax (ξ ⋐ α ⋏ η ⋐ β ⋏ α ∩ᶜ β ≐ 𝚲 ⊃ᶠ η ⋐ −ᶜα) := kl [l2a, k22_44 η β (−ᶜα)] -- ∗22·44
  have l2 : Pr G Ax (ξ ⋐ α ⋏ η ⋐ β ⋏ α ∩ᶜ β ≐ 𝚲 ⊃ᶠ η −ᶜ α ≐ η) := kl [l2b, k22_621 η (−ᶜα)] -- (2) ∗22·621
  have l3 : Pr G Ax ((ξ ∪ᶜ η) −ᶜ α ≐ (ξ −ᶜ α) ∪ᶜ (η −ᶜ α)) := eqSy (m22_68 ξ η (−ᶜα)) -- (3) ∗22·68; uncited: ∗22·51
  have e : Pr G Ax (𝚲 ∪ᶜ η ≐ η) := tr (k22_57 𝚲 η) (p24_24 η) -- uncited: ∗22·57
  exact kl [l1, l2, l3, e, cCup1 (ξ −ᶜ α) 𝚲 (η −ᶜ α), cCup2 (η −ᶜ α) η 𝚲, eqJoin ((ξ −ᶜ α) ∪ᶜ (η −ᶜ α)) (𝚲 ∪ᶜ (η −ᶜ α)) (𝚲 ∪ᶜ η), -- (1) . (2) . (3) . ∗24·24
    eqJoin ((ξ ∪ᶜ η) −ᶜ α) ((ξ −ᶜ α) ∪ᶜ (η −ᶜ α)) (𝚲 ∪ᶜ η), eqJoin ((ξ ∪ᶜ η) −ᶜ α) (𝚲 ∪ᶜ η) η]
/-- **∗24·494**: ξ ⊂ α . η ⊂ β . α ∩ β = Λ .⊃. (ξ ∪ η) − α = η . (ξ ∪ η) − β = ξ. -/
theorem p24_494 (ξ η : Kls G as) [RdC Ax ξ] [RdC Ax η] : Pr G Ax (ξ ⋐ α ⋏ η ⋐ β ⋏ α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (ξ ∪ᶜ η) −ᶜ α ≐ η ⋏ (ξ ∪ᶜ η) −ᶜ β ≐ ξ) := by
  have l5 : Pr G Ax (ξ ⋐ α ⋏ η ⋐ β ⋏ α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (ξ ∪ᶜ η) −ᶜ β ≐ ξ) := -- (5) "Similarly"; uncited: ∗22·51·57
    kl [p24_494_4 β α η ξ, k22_51 β α, cEq1 (β ∩ᶜ α) (α ∩ᶜ β) 𝚲, n1 (−ᶜβ) (k22_57 ξ η), eqJoin ((ξ ∪ᶜ η) −ᶜ β) ((η ∪ᶜ ξ) −ᶜ β) ξ]
  exact kl [p24_494_4 α β ξ η, l5] -- (4) . (5)
/-- **∗24·495**: α ∩ γ = Λ .⊃. (α ∪ γ) − (β ∪ γ) = α − β. -/
theorem p24_495 [RdC Ax α] : Pr G Ax (α ∩ᶜ γ ≐ 𝚲 ⊃ᶠ (α ∪ᶜ γ) −ᶜ (β ∪ᶜ γ) ≐ α −ᶜ β) := by
  have l1a : Pr G Ax ((α ∪ᶜ γ) −ᶜ (β ∪ᶜ γ) ≐ ((α −ᶜ β) −ᶜ γ) ∪ᶜ ((γ −ᶜ β) −ᶜ γ)) := -- ∗22·87·68; uncited: ∗22·51·52
    tr (tr (n2 _ (eqSy (k22_87 β γ))) (eqSy (m22_68 α γ (−ᶜβ −ᶜ γ)))) (tr (u1 _ (eqSy (k22_52 α (−ᶜβ) (−ᶜγ)))) (u2 _ (eqSy (k22_52 γ (−ᶜβ) (−ᶜγ)))))
  have e : Pr G Ax ((γ −ᶜ β) −ᶜ γ ≐ 𝚲) := -- uncited: ∗22·51·52, ∗24·23
    tr (tr (tr (n1 _ (k22_51 γ (−ᶜβ))) (k22_52 (−ᶜβ) γ (−ᶜγ))) (n2 _ (p24_21 γ))) (p24_23 (−ᶜβ))
  have l1 : Pr G Ax (((α −ᶜ β) −ᶜ γ) ∪ᶜ ((γ −ᶜ β) −ᶜ γ) ≐ (α −ᶜ β) −ᶜ γ) := tr (u2 _ e) (p24_24 _) -- (1) ∗24·21; uncited: ∗24·24
  have l2 : Pr G Ax (α ∩ᶜ γ ≐ 𝚲 ⊃ᶠ α −ᶜ γ ≐ α) := kl [p24_311 α γ, k22_621 α (−ᶜγ)] -- (2) ∗24·311 . ∗22·621
  have e' : Pr G Ax ((α −ᶜ β) −ᶜ γ ≐ (α −ᶜ γ) −ᶜ β) := tr (tr (k22_52 α (−ᶜβ) (−ᶜγ)) (n2 α (k22_51 (−ᶜβ) (−ᶜγ)))) (eqSy (k22_52 α (−ᶜγ) (−ᶜβ))) -- uncited: ∗22·52·51
  exact kl [tr (tr l1a l1) e', l2, cCap1 (α −ᶜ γ) α (−ᶜβ), eqJoin ((α ∪ᶜ γ) −ᶜ (β ∪ᶜ γ)) ((α −ᶜ γ) −ᶜ β) (α −ᶜ β)] -- (1) . (2)

/-! ## ∗24·5 to ∗24·62 (pp. 239–240) -/

omit E in
/-- **∗24·5** [∗4·2 . (∗24·03)]: ∃!α .≡. (∃x) . x ∈ α. -/
theorem p24_5 : Pr G Ax (∃!ᶜ α ≡ᶠ exN as ∊α) := self (okX α)
/-- **∗24·51**: ∼∃!α .≡. α = Λ. -/
theorem p24_51 [RdC Ax α] : Pr G Ax (∼ᶠ∃!ᶜ α ≡ᶠ α ≐ 𝚲) := by
  have l1 : Pr G Ax (∼ᶠ∃!ᶜ α ≡ᶠ ∼ᶠ(exN as ∊α)) := kl [p24_5 α] -- ∗24·5
  have l2 : Pr G Ax (∼ᶠ(exN as ∊α) ≡ᶠ allN as ∼ᶠ∊α) := n10_252 E.rich E.cc P.pa (tyM α) -- ∗10·252
  exact kl [l1, l2, p24_15 α] -- ∗24·15
/-- **∗24·52** [∗24·51·1 . Transp]: ∃!V. -/
theorem p24_52 : Pr G Ax (∃!ᶜ (𝐕 : Kls G as)) := kl [p24_51 (𝐕 : Kls G as), p24_1 (G := G) (as := as), eqTurn (𝐕 : Kls G as) 𝚲]
/-- **∗24·53** [∗24·51 . ∗20·2]: ∼∃!Λ. -/
theorem p24_53 : Pr G Ax (∼ᶠ∃!ᶜ (𝚲 : Kls G as)) := kl [p24_51 (𝚲 : Kls G as), k20_2 (𝚲 : Kls G as)]
/-- **∗24·54** [∗24·51 . Transp]: ∃!α .≡. α ≠ Λ. -/
theorem p24_54 [RdC Ax α] : Pr G Ax (∃!ᶜ α ≡ᶠ ∼ᶠ(α ≐ 𝚲)) := kl [p24_51 α]
/-- **∗24·55** [∗24·3 . Transp . ∗24·54]: ∼(α ⊂ β) .≡. ∃!α − β. -/
theorem p24_55 : Pr G Ax (∼ᶠ(α ⋐ β) ≡ᶠ ∃!ᶜ (α −ᶜ β)) := kl [p24_3 α β, p24_54 (α −ᶜ β)]
/-- **∗24·56** [∗10·42 . ∗22·34]: ∃!(α ∪ β) .≡: ∃!α .∨. ∃!β. -/
theorem p24_56 : Pr G Ax (∃!ᶜ (α ∪ᶜ β) ≡ᶠ ∃!ᶜ α ⋎ ∃!ᶜ β) := by
  have l1 : Pr G Ax (∃!ᶜ α ⋎ ∃!ᶜ β ≡ᶠ exN as (∊α ⋎ ∊β)) := n10_42 E.rich E.cc P.pa (tyM α) (tyM β) -- ∗10·42
  have l2 : Pr G Ax (∃!ᶜ (α ∪ᶜ β) ≡ᶠ exN as (∊α ⋎ ∊β)) := n10_281 E.rich E.cc P.pa (tyM _) (by oks) (fcup α β).2 -- ∗22·34; T3-09
  exact kl [l1, l2]
/-- **∗24·561** [∗10·5 . ∗22·33]: ∃!(α ∩ β) .⊃. ∃!α . ∃!β. -/
theorem p24_561 : Pr G Ax (∃!ᶜ (α ∩ᶜ β) ⊃ᶠ ∃!ᶜ α ⋏ ∃!ᶜ β) := by
  have l1 : Pr G Ax (exN as (∊α ⋏ ∊β) ⊃ᶠ ∃!ᶜ α ⋏ ∃!ᶜ β) := n10_5 E.rich E.cc P.pa (tyM α) (tyM β) -- ∗10·5
  have l2 : Pr G Ax (∃!ᶜ (α ∩ᶜ β) ≡ᶠ exN as (∊α ⋏ ∊β)) := n10_281 E.rich E.cc P.pa (tyM _) (by oks) (fcap α β).2 -- ∗22·33; T3-09
  exact kl [l1, l2]
/-- **∗24·57**: α ∩ β = Λ .⊃: ∃!α .⊃. α ≠ β. -/
theorem p24_57 [RdC Ax α] [RdC Ax β] : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (∃!ᶜ α ⊃ᶠ ∼ᶠ(α ≐ β))) := by
  have l1 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⋏ α ≐ β ⊃ᶠ α ∩ᶜ α ≐ 𝚲) := kl [cCap2 α β α, eqJoin (α ∩ᶜ α) (α ∩ᶜ β) 𝚲] -- ∗22·481, with the common factor before (T4.1)
  have l2 : Pr G Ax (α ∩ᶜ α ≐ 𝚲 ⊃ᶠ α ≐ 𝚲) := kl [k22_5 α, cEq1 (α ∩ᶜ α) α 𝚲] -- ∗22·5
  have l3 : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⋏ α ≐ β ⊃ᶠ ∼ᶠ∃!ᶜ α) := kl [l1, l2, p24_51 α] -- (1) ∗24·51
  exact kl [l3] -- (1) . Exp . Transp
/-- **∗24·571**: ∃!α . α = β .⊃. ∃!(α ∩ β). -/
theorem p24_571 [RdC Ax α] [RdC Ax β] : Pr G Ax (∃!ᶜ α ⋏ α ≐ β ⊃ᶠ ∃!ᶜ (α ∩ᶜ β)) := by
  have l1 : Pr G Ax (∃!ᶜ α ⊃ᶠ (α ∩ᶜ β ≐ 𝚲 ⊃ᶠ ∼ᶠ(α ≐ β))) := kl [p24_57 α β] -- ∗24·57 . Comm
  have l2 : Pr G Ax (∃!ᶜ α ⊃ᶠ (α ≐ β ⊃ᶠ ∼ᶠ(α ∩ᶜ β ≐ 𝚲))) := kl [l1] -- Transp
  have l3 : Pr G Ax (∃!ᶜ α ⊃ᶠ (α ≐ β ⊃ᶠ ∃!ᶜ (α ∩ᶜ β))) := kl [l2, p24_54 (α ∩ᶜ β)] -- (1) ∗24·54
  exact kl [l3] -- (1) . Imp
/-- **∗24·58** [∗10·28]: α ⊂ β .⊃: ∃!α .⊃. ∃!β. -/
theorem p24_58 : Pr G Ax (α ⋐ β ⊃ᶠ (∃!ᶜ α ⊃ᶠ ∃!ᶜ β)) := n10_28 E.rich E.cc P.pa (tyM α) (tyM β)
/-- **∗24·6**: α ⊂ β .⊃: α ≠ β .≡. ∃!β − α. -/
theorem p24_6 [RdC Ax α] [RdC Ax β] : Pr G Ax (α ⋐ β ⊃ᶠ (∼ᶠ(α ≐ β) ≡ᶠ ∃!ᶜ (β −ᶜ α))) := by
  have l1a : Pr G Ax (α ⋐ β ⊃ᶠ (∼ᶠ(α ≐ β) ⊃ᶠ ∼ᶠ(β ⋐ α))) := kl [k22_41 α β] -- ∗22·41 . Transp
  have l1 : Pr G Ax (α ⋐ β ⊃ᶠ (∼ᶠ(α ≐ β) ⊃ᶠ ∃!ᶜ (β −ᶜ α))) := kl [l1a, p24_55 β α] -- (1) ∗24·55
  have l2 : Pr G Ax (α ≐ β ⊃ᶠ β −ᶜ α ≐ 𝚲) := kl [p24_21 α, cCap1 α β (−ᶜα), cEq1 (α −ᶜ α) (β −ᶜ α) 𝚲] -- (2) ∗24·21 (T4.1)
  have l3 : Pr G Ax (∃!ᶜ (β −ᶜ α) ⊃ᶠ ∼ᶠ(α ≐ β)) := kl [l2, p24_54 (β −ᶜ α)] -- (3) (2) . Transp . ∗24·54
  exact kl [l1, l3] -- (1) . (3)
/-- **∗24·61** [∗24·51·24]: ∼∃!β .⊃. α ∪ β = α. -/
theorem p24_61 [RdC Ax α] [RdC Ax β] : Pr G Ax (∼ᶠ∃!ᶜ β ⊃ᶠ α ∪ᶜ β ≐ α) := kl [p24_51 β, p24_24 α, cCup2 β 𝚲 α, eqJoin (α ∪ᶜ β) (α ∪ᶜ 𝚲) α] -- (T4.1)
/-- **∗24·62** [∗24·51·23]: ∼∃!β .⊃. α ∩ β = Λ. -/
theorem p24_62 [RdC Ax β] : Pr G Ax (∼ᶠ∃!ᶜ β ⊃ᶠ α ∩ᶜ β ≐ 𝚲) := kl [p24_51 β, p24_23 α, cCap2 β 𝚲 α, eqJoin (α ∩ᶜ β) (α ∩ᶜ 𝚲) 𝚲] -- (T4.1)
end Props

/-! ## ∗24·63 (p. 240), for a class of classes -/

section Classes
variable [P : PrA as] [E : Cal G Ax as] (α β : Kls G as) (κ : Kls G (A1 (cl as)))
/-- α ∈ κ, by ∗20·08. -/
def Kls.inK (α : Kls G as) (κ : Kls G (A1 (cl as))) : RF := cel (memUp as α.f κ.f)
/-- "α ∈ κ", with α the loose variable. -/
def inKV (κ : Kls G (A1 (cl as))) : RF := .ex (cl (A1 (cl as))) (.conj (lift1 (CoUp as κ.f)) (Cl0 as (lN as (cv as)) (.atom (app (bound 1) (bound 0)))))
/-- "∃!α", with α the loose variable. -/
def exV (as : Args) : RF := exN as (inC as (cv as))
/-- "α = Λ", with α the loose variable. -/
def nullV (G : RCtx) (as : Args) [PrA as] : RF := cel (eqC as (cv as) (lN as (𝚲 : Kls G as).f))
omit P E in
theorem inK_eq : α.inK κ = .ex (cl (A1 (cl as))) (.conj (CoUp as κ.f) (atF as α.f)) := cel_memUp _ _ _
omit P E in
theorem open_inKV {g : Nat} (hg : G g = some (cl as)) : rat g (inKV κ) = (Kls.var as g hg).inK κ := by
  rw [inK_eq]
  show RF.ex _ (.conj (rapply (under (openA (free g))) (lift1 (CoUp as κ.f))) (rapply (under (openA (free g))) (Cl0 as (lN as (cv as)) _))) = _
  rw [open_lift1, apply_Cl0, apply_lN, open_cv]; rfl
omit P E in
theorem open_exV {g : Nat} (hg : G g = some (cl as)) : rat g (exV as) = ∃!ᶜ (Kls.var as g hg) := by
  show rapply _ (exN as _) = _
  rw [apply_exN, apply_inC, open_cv]; rfl
theorem open_nullV {g : Nat} (hg : G g = some (cl as)) : rat g (nullV G as) = (Kls.var as g hg ≐ 𝚲) := open_eqV as g _
theorem ty_atF : TY G (rpush (cl (A1 (cl as))) rnil) (atF as α.f) := q_Cl0 P.pa (q_lN α.ty _) ⟨_, .ap (.idx rfl) (.idx rfl)⟩
theorem ok_inK : OK G (α.inK κ) := by
  rw [inK_eq]; exact ⟨cl_pred (pa1 (cl_pred P.pa)), CoUp_typed P.pa κ.ty, ty_atF α⟩
theorem ty_inKV : TY G (rpush (cl as) rnil) (inKV κ) :=
  ⟨cl_pred (pa1 (cl_pred P.pa)), q_lift (CoUp_typed P.pa κ.ty) _, q_Cl0 P.pa (q_lN (cv_typed as rnil) _) ⟨_, .ap (.idx rfl) (.idx rfl)⟩⟩
theorem ty_exV : TY G (rpush (cl as) rnil) (exV as) := exN_typed P.pa (in_typed (ψ := cv as) P.pa (cv_typed as rnil))
theorem ty_nullV : TY G (rpush (cl as) rnil) (nullV G as) := cel_typed (t_eqC P.pa (cv_typed as _) (q_lN (𝚲 : Kls G as).ty _))
/-- ∗20·18 at "α ∈ κ": α = β .⊃: α ∈ κ .≡. β ∈ κ. No ∗12·1 is used. -/
theorem inK_congr : Pr G Ax (α ≐ β ⊃ᶠ (α.inK κ ≡ᶠ β.inK κ)) := by
  have pP := cl_pred (pa1 (cl_pred P.pa))
  have tC := CoUp_typed (G := G) P.pa κ.ty
  rw [inK_eq, inK_eq]
  refine ex_iffC E.rich E.cc pP (okE α β) ⟨tC, ty_atF α⟩ ⟨tC, ty_atF β⟩ fun F hF => ?_
  show Pr G Ax (.imp _ (.iff (.conj (rat F (CoUp as κ.f)) (rat F (atF as α.f))) (.conj (rat F (CoUp as κ.f)) (rat F (atF as β.f)))))
  have o1 := qrat_ok hF tC
  rw [open_atF, open_atF]
  have tF : TY G (rpush (cl as) rnil) (.atom (app (free F) (bound 0))) := ⟨_, .ap (.var hF) (.idx rfl)⟩
  have k : Pr G Ax (α ≐ β ⊃ᶠ (Cl0 as α.f (.atom (app (free F) (bound 0))) ≡ᶠ Cl0 as β.f (.atom (app (free F) (bound 0))))) := p20_18 E.rich E.cc P.pa α.ty β.ty (leib_subs E.rich E.cc P.pa α.ty E.mm) tF
  have o2 : OK G (Cl0 as α.f (.atom (app (free F) (bound 0)))) := q_Cl0 P.pa α.ty tF
  have o3 : OK G (Cl0 as β.f (.atom (app (free F) (bound 0)))) := q_Cl0 P.pa β.ty tF
  generalize Cl0 as α.f _ = A at *
  generalize Cl0 as β.f _ = B at *
  generalize rat F _ = C at *
  exact kl [k]
/-- **∗24·63**: Λ ∼∈ κ .≡: α ∈ κ .⊃_α. ∃!α. -/
theorem p24_63 : Pr G Ax (∼ᶠ((𝚲 : Kls G as).inK κ) ≡ᶠ .all (cl as) (inKV κ ⊃ᶠ exV as)) := by
  have pc := cl_pred P.pa
  have tK := ty_inKV κ; have tX := ty_exV (G := G) (as := as); have tN := ty_nullV (G := G) (as := as)
  have oL := ok_inK (𝚲 : Kls G as) κ
  have o1 : OK G (.all (cl as) (nullV G as ⊃ᶠ ∼ᶠ(inKV κ))) := ⟨pc, tN, tK⟩
  have l1 : Pr G Ax (∼ᶠ((𝚲 : Kls G as).inK κ) ≡ᶠ .all (cl as) (nullV G as ⊃ᶠ ∼ᶠ(inKV κ))) := by -- ∗13·191, for classes (p. 209); proved as ∗20·53 is
    have a1 : Pr G Ax (∼ᶠ((𝚲 : Kls G as).inK κ) ⊃ᶠ .all (cl as) (nullV G as ⊃ᶠ ∼ᶠ(inKV κ))) := genC E.rich pc oL (u := nullV G as ⊃ᶠ ∼ᶠ(inKV κ)) ⟨tN, tK⟩ fun g hg => by
      show Pr G Ax (_ ⊃ᶠ (rat g (nullV G as) ⊃ᶠ ∼ᶠ(rat g (inKV κ))))
      rw [open_nullV hg, open_inKV κ hg]
      have o := ok_inK (Kls.var as g hg) κ
      exact kl [inK_congr (Kls.var as g hg) 𝚲 κ]
    have a2 : Pr G Ax (.all (cl as) (nullV G as ⊃ᶠ ∼ᶠ(inKV κ)) ⊃ᶠ ∼ᶠ((𝚲 : Kls G as).inK κ)) := red_some E.rich E.cc P.pa (𝚲 : Kls G as).ty (E.neg 𝐕) ⟨o1, oL⟩ fun g hg => by
      have k := QTrace.inst (Ax := Ax) hg (u := nullV G as ⊃ᶠ ∼ᶠ(inKV κ)) ⟨tN, tK⟩ pc
      have k : Pr G Ax (.all (cl as) (nullV G as ⊃ᶠ ∼ᶠ(inKV κ)) ⊃ᶠ (rat g (nullV G as) ⊃ᶠ ∼ᶠ(rat g (inKV κ)))) := k
      rw [open_nullV hg, open_inKV κ hg] at k
      have o := ok_inK (Kls.var as g hg) κ
      have r : RdC Ax (Kls.var as g hg) := rdVar P E hg
      have e : Pr G Ax (Coex as (lett as g) (𝚲 : Kls G as).f ≡ᶠ Kls.var as g hg ≐ 𝚲) := k20_15 (Kls.var as g hg) (𝚲 : Kls G as)
      have o2 := ok_same (G := G) P.pa (q_lett hg) (𝚲 : Kls G as).ty
      exact kl [k, e, inK_congr (Kls.var as g hg) 𝚲 κ]
    exact kl [a1, a2]
  have o2 : OK G (.all (cl as) (inKV κ ⊃ᶠ ∼ᶠ(nullV G as))) := ⟨pc, tK, tN⟩
  have o3 : OK G (.all (cl as) (inKV κ ⊃ᶠ exV as)) := ⟨pc, tK, tX⟩
  have l2 : Pr G Ax (.all (cl as) (nullV G as ⊃ᶠ ∼ᶠ(inKV κ)) ≡ᶠ .all (cl as) (inKV κ ⊃ᶠ ∼ᶠ(nullV G as))) := -- Transp; T3-07
    all_iff E.rich E.cc pc (u := nullV G as ⊃ᶠ ∼ᶠ(inKV κ)) (w := inKV κ ⊃ᶠ ∼ᶠ(nullV G as)) ⟨tN, tK⟩ ⟨tK, tN⟩ fun g hg => by
      show Pr G Ax ((rat g (nullV G as) ⊃ᶠ ∼ᶠ(rat g (inKV κ))) ≡ᶠ (rat g (inKV κ) ⊃ᶠ ∼ᶠ(rat g (nullV G as))))
      rw [open_nullV hg, open_inKV κ hg]
      have o := ok_inK (Kls.var as g hg) κ
      exact kl []
  have l3 : Pr G Ax (.all (cl as) (inKV κ ⊃ᶠ ∼ᶠ(nullV G as)) ≡ᶠ .all (cl as) (inKV κ ⊃ᶠ exV as)) := -- ∗24·54; T3-07
    all_iff E.rich E.cc pc (u := inKV κ ⊃ᶠ ∼ᶠ(nullV G as)) (w := inKV κ ⊃ᶠ exV as) ⟨tK, tN⟩ ⟨tK, tX⟩ fun g hg => by
      show Pr G Ax ((rat g (inKV κ) ⊃ᶠ ∼ᶠ(rat g (nullV G as))) ≡ᶠ (rat g (inKV κ) ⊃ᶠ rat g (exV as)))
      rw [open_nullV hg, open_inKV κ hg, open_exV hg]
      have o := ok_inK (Kls.var as g hg) κ
      have r : RdC Ax (Kls.var as g hg) := rdVar P E hg
      exact kl [p24_54 (Kls.var as g hg)]
  exact kl [l1, l2, l3]
end Classes
end M3

#print axioms M3.star24_01
#print axioms M3.star24_02
#print axioms M3.star24_03
#print axioms M3.self
#print axioms M3.tr
#print axioms M3.eqSy
#print axioms M3.n1
#print axioms M3.n2
#print axioms M3.u1
#print axioms M3.u2
#print axioms M3.m22_68
#print axioms M3.open_VSub
#print axioms M3.p24_1
#print axioms M3.p24_101
#print axioms M3.p24_102
#print axioms M3.p24_103
#print axioms M3.p24_104
#print axioms M3.p24_105
#print axioms M3.p24_11_3
#print axioms M3.p24_11
#print axioms M3.p24_12_2
#print axioms M3.p24_12
#print axioms M3.p24_13
#print axioms M3.p24_14
#print axioms M3.p24_141
#print axioms M3.p24_15
#print axioms M3.p24_17
#print axioms M3.p24_21
#print axioms M3.p24_22
#print axioms M3.p24_23_0
#print axioms M3.p24_23
#print axioms M3.p24_24_0
#print axioms M3.p24_24
#print axioms M3.p24_26
#print axioms M3.p24_27
#print axioms M3.p24_3
#print axioms M3.p24_31
#print axioms M3.p24_311
#print axioms M3.p24_312
#print axioms M3.p24_313
#print axioms M3.p24_32
#print axioms M3.p24_33
#print axioms M3.p24_34
#print axioms M3.p24_35
#print axioms M3.p24_36
#print axioms M3.mem_at
#print axioms M3.mem_subs
#print axioms M3.p24_37
#print axioms M3.p24_38
#print axioms M3.p24_39
#print axioms M3.m24_311
#print axioms M3.p24_4_1
#print axioms M3.p24_4_2
#print axioms M3.p24_4
#print axioms M3.p24_401
#print axioms M3.p24_402
#print axioms M3.p24_41
#print axioms M3.p24_411
#print axioms M3.p24_412
#print axioms M3.p24_42
#print axioms M3.p24_43
#print axioms M3.p24_431
#print axioms M3.p24_432
#print axioms M3.p24_44
#print axioms M3.p24_45
#print axioms M3.p24_46
#print axioms M3.p24_47
#print axioms M3.p24_48_8
#print axioms M3.p24_48
#print axioms M3.p24_481
#print axioms M3.p24_482
#print axioms M3.p24_49
#print axioms M3.p24_491
#print axioms M3.p24_492
#print axioms M3.p24_493
#print axioms M3.p24_494_4
#print axioms M3.p24_494
#print axioms M3.p24_495
#print axioms M3.p24_5
#print axioms M3.p24_51
#print axioms M3.p24_52
#print axioms M3.p24_53
#print axioms M3.p24_54
#print axioms M3.p24_55
#print axioms M3.p24_56
#print axioms M3.p24_561
#print axioms M3.p24_57
#print axioms M3.p24_571
#print axioms M3.p24_58
#print axioms M3.p24_6
#print axioms M3.p24_61
#print axioms M3.p24_62
#print axioms M3.inK_eq
#print axioms M3.open_inKV
#print axioms M3.open_exV
#print axioms M3.open_nullV
#print axioms M3.ty_atF
#print axioms M3.ok_inK
#print axioms M3.ty_inKV
#print axioms M3.ty_exV
#print axioms M3.ty_nullV
#print axioms M3.inK_congr
#print axioms M3.p24_63
