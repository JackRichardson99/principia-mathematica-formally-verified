import Research.M3.Star35
import Research.M3.Star34Premisses
/-
What ∗35 rests on. Experimental, AI-drafted, provisional. Codex's review of 30 December 2026 read this file and the records of ∗35, without running Lean; nothing here is independently verified. No existing file is changed.

  §1  ∗12·11 at "x ∈ α" and at "y ∈ β", each as a function of x and y (`Cyl11`). It holds for every α and β, both from ∗12·11 for expressions and from comprehension by order,
      with no condition on the orders of x and y
  §2  the propositions with the premisses put in: all 97 from ∗12·1 and ∗12·11 (`RB`); and from comprehension by order without them (`OB`), under the conditions stated at each group
  §3  what cannot be spared: ∗12·11 at R for ·76
  §4  the citations of ∗35 that are discharged by definition

The conditions on orders are sufficient. That they are necessary is not shown. Not settled: whether strict comprehension gives any of ∗35.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. ∗12·11 at x ∈ α, as a function of x and y -/

section Cyl
variable [Pa : PrA (A1 a)] [Pb : PrA (A1 b)]
theorem cyl11_red (pa : Predicative a) (pb : Predicative b) {m : CompMode} {ks : List Nat} (k2 : 2 ∈ ks) : Cyl11 G (Hist G m .expressions ks) a b :=
  ⟨fun α => red_expressions (as := A2 a b) (pa2 pa pb) (q_shift (tyM α) b) k2, fun β => red_expressions (as := A2 a b) (pa2 pa pb) (q_more (tyM β) _) k2⟩
variable [P0 : PrA (A2 a b)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)]
omit Pb Eb in
/-- "x ∈ α" for a function g!x̂ that determines α, as a function of x and y; -/
theorem cyl_carryL {g : Nat} (hg : G g = some (cl (A1 a))) (α : Kls G (A1 a)) : Pr G Ax (Coex (A1 a) (lett (A1 a) g) ∊α ⊃ᶠ allN (A2 a b) (rshift (lett (A1 a) g) ≡ᶠ rshift ∊α)) := by
  have tl := q_lett (G := G) (as := A1 a) hg; have t := tyM α
  have oC : OK G (Coex (A1 a) (lett (A1 a) g) ∊α) := ok_same Pa.pa tl t
  refine genC2 Ea.rich P0.pa.1 P0.pa.2.1 (u := rshift (lett (A1 a) g) ≡ᶠ rshift ∊α) (tyI (as := A2 a b) (q_shift tl b) (q_shift t b)) oC fun x y hx hy => ?_
  show Pr G Ax (_ ⊃ᶠ (rat2 x y (rshift (lett (A1 a) g)) ≡ᶠ rat2 x y (rshift ∊α)))
  rw [name1, name1]
  exact QTrace.inst (Ax := Ax) hx (u := lett (A1 a) g ≡ᶠ ∊α) (tyI (as := A1 a) tl t) P0.pa.1
omit Pa Ea in
/-- and "y ∈ β". -/
theorem cyl_carryR {g : Nat} (hg : G g = some (cl (A1 b))) (β : Kls G (A1 b)) : Pr G Ax (Coex (A1 b) (lett (A1 b) g) ∊β ⊃ᶠ allN (A2 a b) (lett (A1 b) g ≡ᶠ ∊β)) := by
  have tl := q_lett (G := G) (as := A1 b) hg; have t := tyM β
  have oC : OK G (Coex (A1 b) (lett (A1 b) g) ∊β) := ok_same Pb.pa tl t
  refine genC2 Eb.rich P0.pa.1 P0.pa.2.1 (u := lett (A1 b) g ≡ᶠ ∊β) (tyI (as := A2 a b) (q_more tl _) (q_more t _)) oC fun x y hx hy => ?_
  show Pr G Ax (_ ⊃ᶠ (rat2 x y (lett (A1 b) g) ≡ᶠ rat2 x y ∊β))
  rw [name2 tl, name2 t]
  exact QTrace.inst (Ax := Ax) hy (u := lett (A1 b) g ≡ᶠ ∊β) (tyI (as := A1 b) tl t) P0.pa.2.1
end Cyl
/-- Comprehension by order gives both, whatever the orders of x and y: x̂(x ∈ α) has a predicative function g!x̂, by ∗20 (`Cal.hat`), and "g!x, for every y" is of the order of x and y taken together. -/
theorem cyl11_order (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {r : RedMode} {ks : List Nat} :
    letI := prA1 pa; letI := prA1 pb; Cyl11 G (Hist G .order r ks) a b := by
  letI Pa := prA1 pa; letI Pb := prA1 pb; letI P0 := prA2 pa pb
  haveI Ea := cal_1_order hG rich pa (r := r) (ks := ks); haveI Eb := cal_1_order hG rich pb (r := r) (ks := ks)
  have m : maxOrder (A2 a b) = max (order a) (max (order b) 0) := rfl
  refine ⟨fun α => red_from (as := A1 a) (bs := A2 a b) (fun g => rshift (lett (A1 a) g)) (tyM α) (q_shift (tyM α) b) (fun g hg => q_shift (q_lett (as := A1 a) hg) b) (Ea.hat α) (fun g hg => ?_) fun g hg => cyl_carryL hg α,
    fun β => red_from (as := A1 b) (bs := A2 a b) (fun g => lett (A1 b) g) (tyM β) (q_more (tyM β) _) (fun g hg => q_more (q_lett (as := A1 b) hg) _) (Eb.hat β) (fun g hg => ?_) fun g hg => cyl_carryR hg β⟩
  · have t := qtyped_predicative.mp (q_shift (q_lett (as := A1 a) hg) b)
    have hg' : look G g = max (order a) 0 + 1 := by simp only [look, hg]; rfl
    exact .ax (.inl (.mk ⟨⟨predicativeA_wf _ P0.pa, Nat.lt_succ_self _⟩, t.1, by show max (look G g) (order a) ≤ _; omega⟩ P0.pa t.2))
  · have t := qtyped_predicative.mp (q_more (q_lett (as := A1 b) hg) (rpush a rnil))
    have hg' : look G g = max (order b) 0 + 1 := by simp only [look, hg]; rfl
    exact .ax (.inl (.mk ⟨⟨predicativeA_wf _ P0.pa, Nat.lt_succ_self _⟩, t.1, by show max (look G g) (order b) ≤ _; omega⟩ P0.pa t.2))
section Inst
variable {m : CompMode} {r : RedMode} {ks : List Nat}
instance [B : RB G ks] [p : Prd a] [q : Prd b] : Cyl11 G (Hist G m .expressions ks) a b := cyl11_red p.pr q.pr B.k2
instance [B : OB G] [p : Prd a] [q : Prd b] : Cyl11 G (Hist G .order r ks) a b := cyl11_order B.wf B.rich p.pr q.pr
instance [B : RB G ks] [p : Prd a] [q : Prd b] : Conv11 G (Hist G m .expressions ks) a b := (inferInstance : Cnv11 G _ a b).toConv11
instance [B : OB G] [p : Prd a] [q : Prd b] : Conv11 G (Hist G .order r ks) a b := (inferInstance : Cnv11 G _ a b).toConv11
end Inst

/-! ## 2. With the premisses put in -/

section In
variable [Prd a] [Prd b] [Prd c] {m : CompMode} {r : RedMode} {ks : List Nat}
/-- **From ∗12·1 and ∗12·11**, whatever the comprehension and the orders: the 84 in which x, y and z may be of different types, but for ·71. -/
theorem star35_red [RB G ks] (α α' : Kls G (A1 a)) (β β' : Kls G (A1 b)) (γ : Kls G (A1 c)) (R R' : Rl G a b) (S : Rl G b c) :
    (∀ x y (hx : G x = some a) (hy : G y = some b), type_of% (p35_1 (Ax := Hist G m .expressions ks) α R hx hy)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some b), type_of% (p35_101 (Ax := Hist G m .expressions ks) R β hx hy)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some b), type_of% (p35_102 (Ax := Hist G m .expressions ks) α R β hx hy)) ∧
    (∀ x y (hx : G x = some a) (hy : G y = some b), type_of% (p35_103 (Ax := Hist G m .expressions ks) α β hx hy)) ∧ (type_of% (p35_11 (Ax := Hist G m .expressions ks) α R β)) ∧ (type_of% (p35_12 (Ax := Hist G m .expressions ks) α R R' β)) ∧
    (type_of% (p35_13 (Ax := Hist G m .expressions ks) α α' R R')) ∧ (type_of% (p35_14 (Ax := Hist G m .expressions ks) R R' β β')) ∧ (type_of% (p35_15 (Ax := Hist G m .expressions ks) α α' R R' β β')) ∧
    (type_of% (p35_16 (Ax := Hist G m .expressions ks) α R R')) ∧ (type_of% (p35_17 (Ax := Hist G m .expressions ks) R R' β)) ∧ (type_of% (p35_18 (Ax := Hist G m .expressions ks) α R R' β)) ∧
    (type_of% (p35_21 (Ax := Hist G m .expressions ks) α R β)) ∧ (type_of% (p35_31 (Ax := Hist G m .expressions ks) R β β')) ∧ (type_of% (p35_32 (Ax := Hist G m .expressions ks) α α' R)) ∧
    (type_of% (p35_33 (Ax := Hist G m .expressions ks) α R β β')) ∧ (type_of% (p35_34 (Ax := Hist G m .expressions ks) α α' R β)) ∧ (type_of% (p35_41 (Ax := Hist G m .expressions ks) α α' R)) ∧
    (type_of% (p35_412 (Ax := Hist G m .expressions ks) R β β')) ∧ (type_of% (p35_413 (Ax := Hist G m .expressions ks) α α' R β β')) ∧ (type_of% (p35_42 (Ax := Hist G m .expressions ks) α R R')) ∧
    (type_of% (p35_421 (Ax := Hist G m .expressions ks) R R' β)) ∧ (type_of% (p35_422 (Ax := Hist G m .expressions ks) α R R' β)) ∧ (type_of% (p35_43 (Ax := Hist G m .expressions ks) α α' R)) ∧
    (type_of% (p35_431 (Ax := Hist G m .expressions ks) R β β')) ∧ (type_of% (p35_432 (Ax := Hist G m .expressions ks) α α' R β β')) ∧ (type_of% (p35_44 (Ax := Hist G m .expressions ks) α R)) ∧
    (type_of% (p35_441 (Ax := Hist G m .expressions ks) R β)) ∧ (type_of% (p35_442 (Ax := Hist G m .expressions ks) α R β)) ∧ (type_of% (p35_46 (Ax := Hist G m .expressions ks) α R R')) ∧
    (type_of% (p35_461 (Ax := Hist G m .expressions ks) R R' β)) ∧ (type_of% (p35_462 (Ax := Hist G m .expressions ks) α R R' β)) ∧ (type_of% (p35_51 (Ax := Hist G m .expressions ks) α R)) ∧
    (type_of% (p35_52 (Ax := Hist G m .expressions ks) β R)) ∧ (type_of% (p35_53 (Ax := Hist G m .expressions ks) α β R)) ∧ (type_of% (p35_76 (Ax := Hist G m .expressions ks) R)) ∧
    (∀ x y (hx : G x = some a) (hy : G y = some b), type_of% (p35_81 (Ax := Hist G m .expressions ks) α hx hy)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some b), type_of% (p35_812 (Ax := Hist G m .expressions ks) β hx hy)) ∧ (type_of% (p35_82 (Ax := Hist G m .expressions ks) α β)) ∧
    (type_of% (p35_822 (Ax := Hist G m .expressions ks) α R β)) ∧ (type_of% (p35_831 (Ax := Hist G m .expressions ks) α β)) ∧ (type_of% (p35_832 (Ax := Hist G m .expressions ks) α R β)) ∧
    (type_of% (p35_834 (Ax := Hist G m .expressions ks) α α' β β')) ∧ (type_of% (p35_84 (Ax := Hist G m .expressions ks) α β)) ∧ (type_of% (p35_87 (Ax := Hist G m .expressions ks) α β)) ∧
    (type_of% (p35_88 (Ax := Hist G m .expressions ks) α β)) ∧ (type_of% (p35_22 (Ax := Hist G m .expressions ks) α R S)) ∧ (type_of% (p35_23 (Ax := Hist G m .expressions ks) γ R S)) ∧
    (type_of% (p35_26 (Ax := Hist G m .expressions ks) α γ R S)) ∧ (type_of% (p35_354 (Ax := Hist G m .expressions ks) β R S)) ∧ (type_of% (p35_89 (Ax := Hist G m .expressions ks) α β γ)) ∧
    (type_of% (p35_61 (Ax := Hist G m .expressions ks) α R)) ∧ (type_of% (p35_62 (Ax := Hist G m .expressions ks) α R)) ∧ (type_of% (p35_641 (Ax := Hist G m .expressions ks) α R)) ∧
    (type_of% (p35_643 (Ax := Hist G m .expressions ks) α R R')) ∧ (type_of% (p35_85 (Ax := Hist G m .expressions ks) α β)) ∧ (type_of% (p35_64 (Ax := Hist G m .expressions ks) R β)) ∧
    (type_of% (p35_642 (Ax := Hist G m .expressions ks) R β)) ∧ (type_of% (p35_644 (Ax := Hist G m .expressions ks) R R' β)) ∧ (type_of% (p35_65 (Ax := Hist G m .expressions ks) R β)) ∧
    (type_of% (p35_86 (Ax := Hist G m .expressions ks) α β)) ∧ (type_of% (p35_35 (Ax := Hist G m .expressions ks) α R)) ∧ (type_of% (p35_351 (Ax := Hist G m .expressions ks) R β)) ∧
    (type_of% (p35_352 (Ax := Hist G m .expressions ks) α R β)) ∧ (type_of% (p35_451 (Ax := Hist G m .expressions ks) α R)) ∧ (type_of% (p35_452 (Ax := Hist G m .expressions ks) R β)) ∧
    (type_of% (p35_453 (Ax := Hist G m .expressions ks) α R β)) ∧ (type_of% (p35_454 (Ax := Hist G m .expressions ks) α R β)) ∧ (type_of% (p35_471 (Ax := Hist G m .expressions ks) β R S)) ∧
    (type_of% (p35_472 (Ax := Hist G m .expressions ks) β R S)) ∧ (type_of% (p35_473 (Ax := Hist G m .expressions ks) β γ R S)) ∧ (type_of% (p35_474 (Ax := Hist G m .expressions ks) α β R S)) ∧
    (type_of% (p35_48 (Ax := Hist G m .expressions ks) β R S)) ∧ (type_of% (p35_481 (Ax := Hist G m .expressions ks) β R S)) ∧ (type_of% (p35_63 (Ax := Hist G m .expressions ks) α R)) ∧
    (type_of% (p35_66 (Ax := Hist G m .expressions ks) R β)) ∧ (type_of% (p35_671 (Ax := Hist G m .expressions ks) R S)) ∧ (type_of% (p35_672 (Ax := Hist G m .expressions ks) R S)) ∧
    (∀ y (hy : G y = some b) φ (hφ : TY G (rpush a rnil) φ), type_of% (p35_7 (Ax := Hist G m .expressions ks) β R hy hφ)) ∧ (type_of% (p35_75 (Ax := Hist G m .expressions ks) α R β)) ∧ (type_of% (p35_83 (Ax := Hist G m .expressions ks) α R β)) ∧
    (type_of% (p35_881 (Ax := Hist G m .expressions ks) β γ R)) ∧ (type_of% (p35_882 (Ax := Hist G m .expressions ks) α β S)) ∧ (type_of% (p35_891 (Ax := Hist G m .expressions ks) α β)) :=
  ⟨fun _ _ hx hy => p35_1 (Ax := Hist G m .expressions ks) α R hx hy, fun _ _ hx hy => p35_101 (Ax := Hist G m .expressions ks) R β hx hy, fun _ _ hx hy => p35_102 (Ax := Hist G m .expressions ks) α R β hx hy, fun _ _ hx hy => p35_103 (Ax := Hist G m .expressions ks) α β hx hy, p35_11 (Ax := Hist G m .expressions ks) α R β, p35_12 (Ax := Hist G m .expressions ks) α R R' β, p35_13 (Ax := Hist G m .expressions ks) α α' R R', p35_14 (Ax := Hist G m .expressions ks) R R' β β', p35_15 (Ax := Hist G m .expressions ks) α α' R R' β β', p35_16 (Ax := Hist G m .expressions ks) α R R', p35_17 (Ax := Hist G m .expressions ks) R R' β, p35_18 (Ax := Hist G m .expressions ks) α R R' β, p35_21 (Ax := Hist G m .expressions ks) α R β, p35_31 (Ax := Hist G m .expressions ks) R β β', p35_32 (Ax := Hist G m .expressions ks) α α' R, p35_33 (Ax := Hist G m .expressions ks) α R β β', p35_34 (Ax := Hist G m .expressions ks) α α' R β, p35_41 (Ax := Hist G m .expressions ks) α α' R, p35_412 (Ax := Hist G m .expressions ks) R β β', p35_413 (Ax := Hist G m .expressions ks) α α' R β β', p35_42 (Ax := Hist G m .expressions ks) α R R', p35_421 (Ax := Hist G m .expressions ks) R R' β, p35_422 (Ax := Hist G m .expressions ks) α R R' β, p35_43 (Ax := Hist G m .expressions ks) α α' R, p35_431 (Ax := Hist G m .expressions ks) R β β', p35_432 (Ax := Hist G m .expressions ks) α α' R β β', p35_44 (Ax := Hist G m .expressions ks) α R, p35_441 (Ax := Hist G m .expressions ks) R β, p35_442 (Ax := Hist G m .expressions ks) α R β, p35_46 (Ax := Hist G m .expressions ks) α R R', p35_461 (Ax := Hist G m .expressions ks) R R' β, p35_462 (Ax := Hist G m .expressions ks) α R R' β, p35_51 (Ax := Hist G m .expressions ks) α R, p35_52 (Ax := Hist G m .expressions ks) β R, p35_53 (Ax := Hist G m .expressions ks) α β R, p35_76 (Ax := Hist G m .expressions ks) R, fun _ _ hx hy => p35_81 (Ax := Hist G m .expressions ks) α hx hy, fun _ _ hx hy => p35_812 (Ax := Hist G m .expressions ks) β hx hy, p35_82 (Ax := Hist G m .expressions ks) α β, p35_822 (Ax := Hist G m .expressions ks) α R β, p35_831 (Ax := Hist G m .expressions ks) α β, p35_832 (Ax := Hist G m .expressions ks) α R β, p35_834 (Ax := Hist G m .expressions ks) α α' β β', p35_84 (Ax := Hist G m .expressions ks) α β, p35_87 (Ax := Hist G m .expressions ks) α β, p35_88 (Ax := Hist G m .expressions ks) α β, p35_22 (Ax := Hist G m .expressions ks) α R S, p35_23 (Ax := Hist G m .expressions ks) γ R S, p35_26 (Ax := Hist G m .expressions ks) α γ R S, p35_354 (Ax := Hist G m .expressions ks) β R S, p35_89 (Ax := Hist G m .expressions ks) α β γ, p35_61 (Ax := Hist G m .expressions ks) α R, p35_62 (Ax := Hist G m .expressions ks) α R, p35_641 (Ax := Hist G m .expressions ks) α R, p35_643 (Ax := Hist G m .expressions ks) α R R', p35_85 (Ax := Hist G m .expressions ks) α β, p35_64 (Ax := Hist G m .expressions ks) R β, p35_642 (Ax := Hist G m .expressions ks) R β, p35_644 (Ax := Hist G m .expressions ks) R R' β, p35_65 (Ax := Hist G m .expressions ks) R β, p35_86 (Ax := Hist G m .expressions ks) α β, p35_35 (Ax := Hist G m .expressions ks) α R, p35_351 (Ax := Hist G m .expressions ks) R β, p35_352 (Ax := Hist G m .expressions ks) α R β, p35_451 (Ax := Hist G m .expressions ks) α R, p35_452 (Ax := Hist G m .expressions ks) R β, p35_453 (Ax := Hist G m .expressions ks) α R β, p35_454 (Ax := Hist G m .expressions ks) α R β, p35_471 (Ax := Hist G m .expressions ks) β R S, p35_472 (Ax := Hist G m .expressions ks) β R S, p35_473 (Ax := Hist G m .expressions ks) β γ R S, p35_474 (Ax := Hist G m .expressions ks) α β R S, p35_48 (Ax := Hist G m .expressions ks) β R S, p35_481 (Ax := Hist G m .expressions ks) β R S, p35_63 (Ax := Hist G m .expressions ks) α R, p35_66 (Ax := Hist G m .expressions ks) R β, p35_671 (Ax := Hist G m .expressions ks) R S, p35_672 (Ax := Hist G m .expressions ks) R S, fun _ hy _ hφ => p35_7 (Ax := Hist G m .expressions ks) β R hy hφ, p35_75 (Ax := Hist G m .expressions ks) α R β, p35_83 (Ax := Hist G m .expressions ks) α R β, p35_881 (Ax := Hist G m .expressions ks) β γ R, p35_882 (Ax := Hist G m .expressions ks) α β S, p35_891 (Ax := Hist G m .expressions ks) α β⟩
/-- The 12 about relations between terms of one type. -/
theorem star35_redC [RB G ks] (α α' : Kls G (A1 a)) (P P' : Rl G a a) :
    (type_of% (p35_68 (Ax := Hist G m .expressions ks) α α' P)) ∧ (type_of% (p35_892 (Ax := Hist G m .expressions ks) α)) ∧ (type_of% (p35_895 (Ax := Hist G m .expressions ks) α α')) ∧
    (type_of% (p35_9 (Ax := Hist G m .expressions ks) α)) ∧ (type_of% (p35_91 (Ax := Hist G m .expressions ks) P α)) ∧ (type_of% (p35_92 (Ax := Hist G m .expressions ks) P P')) ∧
    (∀ f (hf : TY G (rpush (cl (A1 a)) rnil) f), type_of% (p35_93 (Ax := Hist G m .expressions ks) hf)) ∧ (∀ f (hf : TY G (rpush (cl (A1 a)) rnil) f), type_of% (p35_931 (Ax := Hist G m .expressions ks) hf)) ∧ (∀ f (hf : TY G (rpush (cl (A1 a)) rnil) f), type_of% (p35_932 (Ax := Hist G m .expressions ks) hf)) ∧
    (∀ f (hf : TY G (rpush (cl (A1 a)) rnil) f), type_of% (p35_94 (Ax := Hist G m .expressions ks) hf)) ∧ (∀ f (hf : TY G (rpush (cl (A1 a)) rnil) f), type_of% (p35_941 (Ax := Hist G m .expressions ks) hf)) ∧ (∀ f (hf : TY G (rpush (cl (A1 a)) rnil) f), type_of% (p35_942 (Ax := Hist G m .expressions ks) hf)) :=
  ⟨p35_68 (Ax := Hist G m .expressions ks) α α' P, p35_892 (Ax := Hist G m .expressions ks) α, p35_895 (Ax := Hist G m .expressions ks) α α', p35_9 (Ax := Hist G m .expressions ks) α, p35_91 (Ax := Hist G m .expressions ks) P α, p35_92 (Ax := Hist G m .expressions ks) P P', fun _ hf => p35_93 (Ax := Hist G m .expressions ks) hf, fun _ hf => p35_931 (Ax := Hist G m .expressions ks) hf, fun _ hf => p35_932 (Ax := Hist G m .expressions ks) hf, fun _ hf => p35_94 (Ax := Hist G m .expressions ks) hf, fun _ hf => p35_941 (Ax := Hist G m .expressions ks) hf, fun _ hf => p35_942 (Ax := Hist G m .expressions ks) hf⟩
/-- ·71; ∗13·16 and ∗13·101 come from ∗12·1. -/
theorem star35_redE [B : RB G ks] (β : Kls G (A1 b)) (R R' : Rl G a b) : Pr G (Hist G m .expressions ks) (allN (A1 b) (∊β ⊃ᶠ ddF R R') ⊃ᶠ R ↾ β ≐ R' ↾ β) := by
  have pa : Predicative a := Prd.pr; have pb : Predicative b := Prd.pr
  have sy : HSymm G (Hist G m .expressions ks) a := expressions_symm (c := m) B.wf B.rich pa B.k1
  exact p35_71 β R R' sy fun y hy => isThe_subs B.rich (hist_closed B.wf _ _ _) pa sy (ty_yat (R' ↾ β) hy)
/-- **From comprehension by order, with no reducibility and no condition on orders**: the 46 that ask only for the four relations, their converses and the logical operations. R need have a predicative function only at ·76, and α and β only at ·88. -/
theorem star35_order [OB G] (α α' : Kls G (A1 a)) (β β' : Kls G (A1 b)) (R R' : Rl G a b) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) α] [RdC (Hist G .order r ks) β] :
    (∀ x y (hx : G x = some a) (hy : G y = some b), type_of% (p35_1 (Ax := Hist G .order r ks) α R hx hy)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some b), type_of% (p35_101 (Ax := Hist G .order r ks) R β hx hy)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some b), type_of% (p35_102 (Ax := Hist G .order r ks) α R β hx hy)) ∧
    (∀ x y (hx : G x = some a) (hy : G y = some b), type_of% (p35_103 (Ax := Hist G .order r ks) α β hx hy)) ∧ (type_of% (p35_11 (Ax := Hist G .order r ks) α R β)) ∧ (type_of% (p35_12 (Ax := Hist G .order r ks) α R R' β)) ∧
    (type_of% (p35_13 (Ax := Hist G .order r ks) α α' R R')) ∧ (type_of% (p35_14 (Ax := Hist G .order r ks) R R' β β')) ∧ (type_of% (p35_15 (Ax := Hist G .order r ks) α α' R R' β β')) ∧
    (type_of% (p35_16 (Ax := Hist G .order r ks) α R R')) ∧ (type_of% (p35_17 (Ax := Hist G .order r ks) R R' β)) ∧ (type_of% (p35_18 (Ax := Hist G .order r ks) α R R' β)) ∧
    (type_of% (p35_21 (Ax := Hist G .order r ks) α R β)) ∧ (type_of% (p35_31 (Ax := Hist G .order r ks) R β β')) ∧ (type_of% (p35_32 (Ax := Hist G .order r ks) α α' R)) ∧
    (type_of% (p35_33 (Ax := Hist G .order r ks) α R β β')) ∧ (type_of% (p35_34 (Ax := Hist G .order r ks) α α' R β)) ∧ (type_of% (p35_41 (Ax := Hist G .order r ks) α α' R)) ∧
    (type_of% (p35_412 (Ax := Hist G .order r ks) R β β')) ∧ (type_of% (p35_413 (Ax := Hist G .order r ks) α α' R β β')) ∧ (type_of% (p35_42 (Ax := Hist G .order r ks) α R R')) ∧
    (type_of% (p35_421 (Ax := Hist G .order r ks) R R' β)) ∧ (type_of% (p35_422 (Ax := Hist G .order r ks) α R R' β)) ∧ (type_of% (p35_43 (Ax := Hist G .order r ks) α α' R)) ∧
    (type_of% (p35_431 (Ax := Hist G .order r ks) R β β')) ∧ (type_of% (p35_432 (Ax := Hist G .order r ks) α α' R β β')) ∧ (type_of% (p35_44 (Ax := Hist G .order r ks) α R)) ∧
    (type_of% (p35_441 (Ax := Hist G .order r ks) R β)) ∧ (type_of% (p35_442 (Ax := Hist G .order r ks) α R β)) ∧ (type_of% (p35_46 (Ax := Hist G .order r ks) α R R')) ∧
    (type_of% (p35_461 (Ax := Hist G .order r ks) R R' β)) ∧ (type_of% (p35_462 (Ax := Hist G .order r ks) α R R' β)) ∧ (type_of% (p35_51 (Ax := Hist G .order r ks) α R)) ∧
    (type_of% (p35_52 (Ax := Hist G .order r ks) β R)) ∧ (type_of% (p35_53 (Ax := Hist G .order r ks) α β R)) ∧ (type_of% (p35_76 (Ax := Hist G .order r ks) R)) ∧
    (∀ x y (hx : G x = some a) (hy : G y = some b), type_of% (p35_81 (Ax := Hist G .order r ks) α hx hy)) ∧ (∀ x y (hx : G x = some a) (hy : G y = some b), type_of% (p35_812 (Ax := Hist G .order r ks) β hx hy)) ∧ (type_of% (p35_82 (Ax := Hist G .order r ks) α β)) ∧
    (type_of% (p35_822 (Ax := Hist G .order r ks) α R β)) ∧ (type_of% (p35_831 (Ax := Hist G .order r ks) α β)) ∧ (type_of% (p35_832 (Ax := Hist G .order r ks) α R β)) ∧
    (type_of% (p35_834 (Ax := Hist G .order r ks) α α' β β')) ∧ (type_of% (p35_84 (Ax := Hist G .order r ks) α β)) ∧ (type_of% (p35_87 (Ax := Hist G .order r ks) α β)) ∧
    (type_of% (p35_88 (Ax := Hist G .order r ks) α β)) :=
  ⟨fun _ _ hx hy => p35_1 (Ax := Hist G .order r ks) α R hx hy, fun _ _ hx hy => p35_101 (Ax := Hist G .order r ks) R β hx hy, fun _ _ hx hy => p35_102 (Ax := Hist G .order r ks) α R β hx hy, fun _ _ hx hy => p35_103 (Ax := Hist G .order r ks) α β hx hy, p35_11 (Ax := Hist G .order r ks) α R β, p35_12 (Ax := Hist G .order r ks) α R R' β, p35_13 (Ax := Hist G .order r ks) α α' R R', p35_14 (Ax := Hist G .order r ks) R R' β β', p35_15 (Ax := Hist G .order r ks) α α' R R' β β', p35_16 (Ax := Hist G .order r ks) α R R', p35_17 (Ax := Hist G .order r ks) R R' β, p35_18 (Ax := Hist G .order r ks) α R R' β, p35_21 (Ax := Hist G .order r ks) α R β, p35_31 (Ax := Hist G .order r ks) R β β', p35_32 (Ax := Hist G .order r ks) α α' R, p35_33 (Ax := Hist G .order r ks) α R β β', p35_34 (Ax := Hist G .order r ks) α α' R β, p35_41 (Ax := Hist G .order r ks) α α' R, p35_412 (Ax := Hist G .order r ks) R β β', p35_413 (Ax := Hist G .order r ks) α α' R β β', p35_42 (Ax := Hist G .order r ks) α R R', p35_421 (Ax := Hist G .order r ks) R R' β, p35_422 (Ax := Hist G .order r ks) α R R' β, p35_43 (Ax := Hist G .order r ks) α α' R, p35_431 (Ax := Hist G .order r ks) R β β', p35_432 (Ax := Hist G .order r ks) α α' R β β', p35_44 (Ax := Hist G .order r ks) α R, p35_441 (Ax := Hist G .order r ks) R β, p35_442 (Ax := Hist G .order r ks) α R β, p35_46 (Ax := Hist G .order r ks) α R R', p35_461 (Ax := Hist G .order r ks) R R' β, p35_462 (Ax := Hist G .order r ks) α R R' β, p35_51 (Ax := Hist G .order r ks) α R, p35_52 (Ax := Hist G .order r ks) β R, p35_53 (Ax := Hist G .order r ks) α β R, p35_76 (Ax := Hist G .order r ks) R, fun _ _ hx hy => p35_81 (Ax := Hist G .order r ks) α hx hy, fun _ _ hx hy => p35_812 (Ax := Hist G .order r ks) β hx hy, p35_82 (Ax := Hist G .order r ks) α β, p35_822 (Ax := Hist G .order r ks) α R β, p35_831 (Ax := Hist G .order r ks) α β, p35_832 (Ax := Hist G .order r ks) α R β, p35_834 (Ax := Hist G .order r ks) α α' β β', p35_84 (Ax := Hist G .order r ks) α β, p35_87 (Ax := Hist G .order r ks) α β, p35_88 (Ax := Hist G .order r ks) α β⟩
/-- The 5 that ask for a relative product besides, if the middle variable is of no higher order than one of its neighbours. -/
theorem star35_orderP [OB G] [Mid a b c] (α : Kls G (A1 a)) (β : Kls G (A1 b)) (γ : Kls G (A1 c)) (R : Rl G a b) (S : Rl G b c) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) S] :
    (type_of% (p35_22 (Ax := Hist G .order r ks) α R S)) ∧ (type_of% (p35_23 (Ax := Hist G .order r ks) γ R S)) ∧ (type_of% (p35_26 (Ax := Hist G .order r ks) α γ R S)) ∧
    (type_of% (p35_354 (Ax := Hist G .order r ks) β R S)) ∧ (type_of% (p35_89 (Ax := Hist G .order r ks) α β γ)) :=
  ⟨p35_22 (Ax := Hist G .order r ks) α R S, p35_23 (Ax := Hist G .order r ks) γ R S, p35_26 (Ax := Hist G .order r ks) α γ R S, p35_354 (Ax := Hist G .order r ks) β R S, p35_89 (Ax := Hist G .order r ks) α β γ⟩
/-- The 5 that ask for D‘R, if y is of no higher order than x. -/
theorem star35_orderD [OB G] [Low a b] (α : Kls G (A1 a)) (β : Kls G (A1 b)) (R R' : Rl G a b) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) α] :
    (type_of% (p35_61 (Ax := Hist G .order r ks) α R)) ∧ (type_of% (p35_62 (Ax := Hist G .order r ks) α R)) ∧ (type_of% (p35_641 (Ax := Hist G .order r ks) α R)) ∧
    (type_of% (p35_643 (Ax := Hist G .order r ks) α R R')) ∧ (type_of% (p35_85 (Ax := Hist G .order r ks) α β)) :=
  ⟨p35_61 (Ax := Hist G .order r ks) α R, p35_62 (Ax := Hist G .order r ks) α R, p35_641 (Ax := Hist G .order r ks) α R, p35_643 (Ax := Hist G .order r ks) α R R', p35_85 (Ax := Hist G .order r ks) α β⟩
/-- The 5 that ask for ᗡ‘R, if x is of no higher order than y. -/
theorem star35_orderI [OB G] [Low b a] (α : Kls G (A1 a)) (β : Kls G (A1 b)) (R R' : Rl G a b) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) β] :
    (type_of% (p35_64 (Ax := Hist G .order r ks) R β)) ∧ (type_of% (p35_642 (Ax := Hist G .order r ks) R β)) ∧ (type_of% (p35_644 (Ax := Hist G .order r ks) R R' β)) ∧
    (type_of% (p35_65 (Ax := Hist G .order r ks) R β)) ∧ (type_of% (p35_86 (Ax := Hist G .order r ks) α β)) :=
  ⟨p35_64 (Ax := Hist G .order r ks) R β, p35_642 (Ax := Hist G .order r ks) R β, p35_644 (Ax := Hist G .order r ks) R R' β, p35_65 (Ax := Hist G .order r ks) R β, p35_86 (Ax := Hist G .order r ks) α β⟩
/-- The other 23, if all the types are of one order. -/
theorem star35_order_same [OB G] {n : Nat} [Ord a n] [Ord b n] [Ord c n] (α : Kls G (A1 a)) (β : Kls G (A1 b)) (γ : Kls G (A1 c)) (R : Rl G a b) (S : Rl G b c) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) S] [RdC (Hist G .order r ks) α] :
    (type_of% (p35_35 (Ax := Hist G .order r ks) α R)) ∧ (type_of% (p35_351 (Ax := Hist G .order r ks) R β)) ∧ (type_of% (p35_352 (Ax := Hist G .order r ks) α R β)) ∧
    (type_of% (p35_451 (Ax := Hist G .order r ks) α R)) ∧ (type_of% (p35_452 (Ax := Hist G .order r ks) R β)) ∧ (type_of% (p35_453 (Ax := Hist G .order r ks) α R β)) ∧
    (type_of% (p35_454 (Ax := Hist G .order r ks) α R β)) ∧ (type_of% (p35_471 (Ax := Hist G .order r ks) β R S)) ∧ (type_of% (p35_472 (Ax := Hist G .order r ks) β R S)) ∧
    (type_of% (p35_473 (Ax := Hist G .order r ks) β γ R S)) ∧ (type_of% (p35_474 (Ax := Hist G .order r ks) α β R S)) ∧ (type_of% (p35_48 (Ax := Hist G .order r ks) β R S)) ∧
    (type_of% (p35_481 (Ax := Hist G .order r ks) β R S)) ∧ (type_of% (p35_63 (Ax := Hist G .order r ks) α R)) ∧ (type_of% (p35_66 (Ax := Hist G .order r ks) R β)) ∧
    (type_of% (p35_671 (Ax := Hist G .order r ks) R S)) ∧ (type_of% (p35_672 (Ax := Hist G .order r ks) R S)) ∧ (∀ y (hy : G y = some b) φ (hφ : TY G (rpush a rnil) φ), type_of% (p35_7 (Ax := Hist G .order r ks) β R hy hφ)) ∧
    (type_of% (p35_75 (Ax := Hist G .order r ks) α R β)) ∧ (type_of% (p35_83 (Ax := Hist G .order r ks) α R β)) ∧ (type_of% (p35_881 (Ax := Hist G .order r ks) β γ R)) ∧
    (type_of% (p35_882 (Ax := Hist G .order r ks) α β S)) ∧ (type_of% (p35_891 (Ax := Hist G .order r ks) α β)) :=
  ⟨p35_35 (Ax := Hist G .order r ks) α R, p35_351 (Ax := Hist G .order r ks) R β, p35_352 (Ax := Hist G .order r ks) α R β, p35_451 (Ax := Hist G .order r ks) α R, p35_452 (Ax := Hist G .order r ks) R β, p35_453 (Ax := Hist G .order r ks) α R β, p35_454 (Ax := Hist G .order r ks) α R β, p35_471 (Ax := Hist G .order r ks) β R S, p35_472 (Ax := Hist G .order r ks) β R S, p35_473 (Ax := Hist G .order r ks) β γ R S, p35_474 (Ax := Hist G .order r ks) α β R S, p35_48 (Ax := Hist G .order r ks) β R S, p35_481 (Ax := Hist G .order r ks) β R S, p35_63 (Ax := Hist G .order r ks) α R, p35_66 (Ax := Hist G .order r ks) R β, p35_671 (Ax := Hist G .order r ks) R S, p35_672 (Ax := Hist G .order r ks) R S, fun _ hy _ hφ => p35_7 (Ax := Hist G .order r ks) β R hy hφ, p35_75 (Ax := Hist G .order r ks) α R β, p35_83 (Ax := Hist G .order r ks) α R β, p35_881 (Ax := Hist G .order r ks) β γ R, p35_882 (Ax := Hist G .order r ks) α β S, p35_891 (Ax := Hist G .order r ks) α β⟩
/-- The 12 about relations between terms of one type, on no condition on orders. -/
theorem star35_orderC [OB G] (α α' : Kls G (A1 a)) (P P' : Rl G a a) [RdC (Hist G .order r ks) P] [RdC (Hist G .order r ks) P'] [RdC (Hist G .order r ks) α] :
    (type_of% (p35_68 (Ax := Hist G .order r ks) α α' P)) ∧ (type_of% (p35_892 (Ax := Hist G .order r ks) α)) ∧ (type_of% (p35_895 (Ax := Hist G .order r ks) α α')) ∧
    (type_of% (p35_9 (Ax := Hist G .order r ks) α)) ∧ (type_of% (p35_91 (Ax := Hist G .order r ks) P α)) ∧ (type_of% (p35_92 (Ax := Hist G .order r ks) P P')) ∧
    (∀ f (hf : TY G (rpush (cl (A1 a)) rnil) f), type_of% (p35_93 (Ax := Hist G .order r ks) hf)) ∧ (∀ f (hf : TY G (rpush (cl (A1 a)) rnil) f), type_of% (p35_931 (Ax := Hist G .order r ks) hf)) ∧ (∀ f (hf : TY G (rpush (cl (A1 a)) rnil) f), type_of% (p35_932 (Ax := Hist G .order r ks) hf)) ∧
    (∀ f (hf : TY G (rpush (cl (A1 a)) rnil) f), type_of% (p35_94 (Ax := Hist G .order r ks) hf)) ∧ (∀ f (hf : TY G (rpush (cl (A1 a)) rnil) f), type_of% (p35_941 (Ax := Hist G .order r ks) hf)) ∧ (∀ f (hf : TY G (rpush (cl (A1 a)) rnil) f), type_of% (p35_942 (Ax := Hist G .order r ks) hf)) :=
  ⟨p35_68 (Ax := Hist G .order r ks) α α' P, p35_892 (Ax := Hist G .order r ks) α, p35_895 (Ax := Hist G .order r ks) α α', p35_9 (Ax := Hist G .order r ks) α, p35_91 (Ax := Hist G .order r ks) P α, p35_92 (Ax := Hist G .order r ks) P P', fun _ hf => p35_93 (Ax := Hist G .order r ks) hf, fun _ hf => p35_931 (Ax := Hist G .order r ks) hf, fun _ hf => p35_932 (Ax := Hist G .order r ks) hf, fun _ hf => p35_94 (Ax := Hist G .order r ks) hf, fun _ hf => p35_941 (Ax := Hist G .order r ks) hf, fun _ hf => p35_942 (Ax := Hist G .order r ks) hf⟩
/-- ·71, if x and y are of one order. -/
theorem star35_orderE [B : OB G] {n : Nat} [Ord a n] [Ord b n] (β : Kls G (A1 b)) (R R' : Rl G a b) [RdC (Hist G .order r ks) R] [RdC (Hist G .order r ks) R'] :
    Pr G (Hist G .order r ks) (allN (A1 b) (∊β ⊃ᶠ ddF R R') ⊃ᶠ R ↾ β ≐ R' ↾ β) := by
  have pa : Predicative a := Prd.pr; have pb : Predicative b := Prd.pr
  have sy : HSymm G (Hist G .order r ks) a := order_symm (r := r) (ks := ks) B.wf B.rich pa
  exact p35_71 β R R' sy fun y hy => isThe_subs B.rich (hist_closed B.wf _ _ _) pa sy (ty_yat (R' ↾ β) hy)
end In

/-! ## 3. Where ∗12·11 cannot be spared -/

/-- An equation gives a predicative function to its second side too. -/
theorem phi_right [PrA (A2 a b)] (rich : Rich G) (cc : Closed Predicative G Ax) (P : PredicativeA (A2 a b)) (V w : Rl G a b) : Pr G Ax (V ≐ w ⊃ᶠ hasPhi w) := by
  have oP := ok_hasPhi w
  refine eq_E (as := A2 a b) rich cc P V.ty w.ty oP fun g h hg hh => ?_
  have i := QTrace.exI (Ax := Ax) hh (oP).2 (cl_pred P)
  have e : rat h (allN (A2 a b) (.iff (lN (A2 a b) w.f) (cv (A2 a b)))) = Coex (A2 a b) w.f (lett (A2 a b) h) := by
    show rapply _ (allN _ _) = _
    rw [apply_allN]
    show allN _ (.iff (rapply _ (lN _ w.f)) (rapply _ (cv _))) = _
    rw [open_cv, open_lN]
  have i : Pr G Ax (.imp (rat h (allN (A2 a b) (.iff (lN (A2 a b) w.f) (cv (A2 a b))))) (hasPhi w)) := i
  rw [e] at i
  have s := sm_symm (Ax := Ax) rich cc P (q_lett (as := A2 a b) hh) w.ty
  have o1 := ok_same P (q_lett (as := A2 a b) hg) V.ty; have o2 := ok_same P (q_lett (as := A2 a b) hh) w.ty
  have o3 : OK G (ident' (cl (A2 a b)) g h) := q_ident (cl_pred P) (.var hg) (.var hh)
  exact lin1 cc i fun _ => lin1 cc s fun _ => lin0 (by sig) (by prop)

/-- **∗35·76 has instances that need ∗12·11.** w is x̂ŷ y!(x,y), for a function name y of order 2 or more, of two individuals. Whatever the comprehension, and with ∗12·1 if it is wanted,
    V↿w↾V = w is not derivable, and with it not ·76: it says that w has a predicative function. -/
theorem star35_not_free (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} (l : ∀ i ∈ ks, i ≤ 1) {y n : Nat} (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) :
    let w : Rl G .ind .ind := rlAt G hy
    ¬ HTrace G (Hist G c r ks) (bim 𝐕 w 𝐕 ≐ w) := by
  haveI : OB G := ⟨hG, rich⟩
  intro w d
  let H := Hist G .order r ks
  have up : ∀ {u}, HTrace G (Hist G c r ks) u → Pr G H u := fun d => qtrace_predicative.mpr <| d.mono fun w h => by
    rcases h with h | h
    · cases c with
      | off => exact h.elim
      | strict => exact .ax (.inl (hmat_order h))
      | order => exact .ax (.inl h)
    · exact .ax (.inr h)
  have no : ¬ RedAt G H (A2 .ind .ind) w.f := fun d => arity_survives (k := 1) hG rich l hy hn ((red_lett (A2 .ind .ind) y).mp d)
  have cc := hist_closed (G := G) hG .order r ks
  exact no (red_of_phi w (.mp (up d) (phi_right rich cc (pa2 (a := .ind) (b := .ind) trivial trivial) _ w)))

/-! ## 4. Discharged by definition -/

section Discharged
variable [PrA (A2 a b)] [PrA (A1 a)] [PrA (A1 b)] (α : Kls G (A1 a)) (R : Rl G a b) (β : Kls G (A1 b))
/-- ∗35·01 to ·04: "x(α↿R)y" is x[x̂ŷ(x ∈ α . xRy)]y, and so on; -/
theorem dis35_01 : (α ↿ R).f = (rshift ∊α ⋏ ∊R) ∧ (R ↾ β).f = (∊R ⋏ ∊β) ∧ (bim α R β).f = ((rshift ∊α ⋏ ∊R) ⋏ ∊β) ∧ (α ⇑ β).f = (rshift ∊α ⋏ ∊β) := ⟨rfl, rfl, rfl, rfl⟩
/-- ∗34·02 at ·68 ·892 ·895: (α↑β)² is (α↑β) | (α↑β). -/
theorem dis35_sq [PrA (A2 a a)] (α' : Kls G (A1 a)) : (α ⇑ α').sq = (α ⇑ α').prod (α ⇑ α') := rfl
omit [PrA (A1 b)] in
/-- ∗30·01 with ∗21·072: "Cnv‘(α↿R) = …", the scope being the smallest. -/
theorem dis35_51 [PrA (A2 b a)] (h : RF) : CnvD (α ↿ R) h = Iota (A2 b a) (cnvV (α ↿ R)) h := rfl
end Discharged
end M3

#print axioms M3.cyl11_red
#print axioms M3.cyl_carryL
#print axioms M3.cyl_carryR
#print axioms M3.cyl11_order
#print axioms M3.star35_red
#print axioms M3.star35_redC
#print axioms M3.star35_redE
#print axioms M3.star35_order
#print axioms M3.star35_orderP
#print axioms M3.star35_orderD
#print axioms M3.star35_orderI
#print axioms M3.star35_order_same
#print axioms M3.star35_orderC
#print axioms M3.star35_orderE
#print axioms M3.phi_right
#print axioms M3.star35_not_free
#print axioms M3.dis35_01
#print axioms M3.dis35_sq
#print axioms M3.dis35_51
