import Research.M3.Star22Rest
import Research.M3.Star22Premisses
/-
CC-142 (continued) · What ∗22·54 to ·95 need, as against what PM's route to them uses.
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

`Star22Premisses` showed that ∗12·1 at a product, sum or negation of classes is had from strict
comprehension (`BoolAt`), whatever the classes. What is left are its uses at α, β, γ themselves.

  `eq_in`                      α = β gives x ∈ α ≡ₓ x ∈ β from `Leib` alone, for any α, β
  `s22_54` … `s22_73`          so ∗22·54 ·55 need ∗12·1 nowhere, nor ·551 ·632 ·633 ·73 given `BoolAt`
  `s22_68` … `s22_811`         nor do the laws that have a compound on both sides
  `s22_94`, `s22_95`           nor the two with a variable class, for whatever f
  `red_of_eq`                  an equation α = … gives ∗12·1 at α back
  `need_…`                     so ∗22·56 ·62 ·621 ·63 ·631 ·8 ·83 ·831 ·92 are not free of it

These are ALTERNATIVE proofs. `eq_in` and `red_of_eq` go by the completeness theorem.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

theorem iff_mpr' (cc : Closed Predicative G Ax) {p q : RF} (k : Pr G Ax p) (h : Pr G Ax (.iff p q)) : Pr G Ax q := by
  have o := pr_ok cc h
  have o1 : OK G p := o.1.1; have o2 : OK G q := o.1.2
  exact line [k, h]

section
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ χ θ η f : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ) (hθ : TY G (pushN as rnil) θ) (hη : TY G (pushN as rnil) η) (hf : TY G (rpush (cl as) rnil) f)
include rich cc pa hψ hχ
/-- **α = β .⊃: x ∈ α .≡ₓ. x ∈ β**, for any α and β, without ∗12·1. -/
theorem eq_in (mm : Leib G Ax as) : Pr G Ax (.imp (Eq0 as ψ χ) (Coex as (inC as ψ) (inC as χ))) := by
  have k : CThm G Ax (.imp (eqC as ψ χ) (.base (Coex as (inC as ψ) (inC as χ)))) := by
    refine c_valid rich cc ⟨t_eqC pa hψ hχ, ok_same pa (in_typed pa hψ) (in_typed pa hχ)⟩ fun M v σ m ρ => ?_
    have E := fun {u w} => @same_co G Ax M as mm v σ m u w
    csem
    rintro ⟨g, sg, a, h, sh, b, s⟩
    have a := agS_coS a (E sg sh s)
    exact (allS_list as ρ).mpr fun l hl => ((in_iff hl ⟨h, sh, a⟩).trans ((agS_args as h ρ).mp a l hl)).trans ((in_iff hl ⟨h, sh, b⟩).trans ((agS_args as h ρ).mp b l hl)).symm
  have k : HTrace G Ax (.imp (cel (eqC as ψ χ)) (Coex as (inC as ψ) (inC as χ))) := k
  rw [cel_eqC] at k
  exact qtrace_predicative.mpr k
/-- **An asserted equation gives ∗12·1 at each side.** -/
theorem red_of_eq (d : Pr G Ax (Eq0 as ψ χ)) : RedAt G Ax as ψ ∧ RedAt G Ax as χ := by
  have k : CThm G Ax (eqC as ψ χ) := by
    show HTrace G Ax (cel _); rw [cel_eqC]; exact qtrace_predicative.mp d
  constructor
  · refine c_valid (c := .base (compN as (maxOrder as + 1) ψ)) rich cc (red_typed pa hψ) fun M v σ m ρ => (tru_compN σ ρ).mpr ?_
    obtain ⟨g, sg, e, _⟩ := (sem_eqC as σ ρ _ _).mp (c_sound k (fun w a => v w (.ax a)) m ρ)
    exact ⟨g, sg, e⟩
  · refine c_valid (c := .base (compN as (maxOrder as + 1) χ)) rich cc (red_typed pa hχ) fun M v σ m ρ => (tru_compN σ ρ).mpr ?_
    obtain ⟨_, _, _, h, sh, e, _⟩ := (sem_eqC as σ ρ _ _).mp (c_sound k (fun w a => v w (.ax a)) m ρ)
    exact ⟨h, sh, e⟩

/-! ## 1. ∗12·1 not needed at α, β, γ -/

variable (mm : Leib G Ax as)
include mm hθ
/-- ∗22·54 and ·55 for any α, β, γ. -/
theorem s22_54 : Pr G Ax (.imp (Eq0 as ψ χ) (.iff (SubC as ψ θ) (SubC as χ θ))) := by
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ
  have o1 := ok_Eq0 pa hψ hχ; have o2 := ok_sub (G := G) pa hψ hθ; have o3 := ok_sub (G := G) pa hχ hθ; have o4 := ok_same pa i j
  exact line [eq_in (Ax := Ax) rich cc pa hψ hχ mm, lines_two (Ax := Ax) rich cc pa f0 (p := .iff (inC as ψ) (inC as χ)) (q := .imp (inC as ψ) (inC as θ)) (r := .imp (inC as χ) (inC as θ)) (by ty) (by ty) (by ty) (by tauto5),
    lines_two (Ax := Ax) rich cc pa f0 (p := .iff (inC as ψ) (inC as χ)) (q := .imp (inC as χ) (inC as θ)) (r := .imp (inC as ψ) (inC as θ)) (by ty) (by ty) (by ty) (by tauto5)]
theorem s22_55 : Pr G Ax (.imp (Eq0 as ψ χ) (.iff (SubC as θ ψ) (SubC as θ χ))) := by
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ
  have o1 := ok_Eq0 pa hψ hχ; have o2 := ok_sub (G := G) pa hθ hψ; have o3 := ok_sub (G := G) pa hθ hχ; have o4 := ok_same pa i j
  exact line [eq_in (Ax := Ax) rich cc pa hψ hχ mm, lines_two (Ax := Ax) rich cc pa f0 (p := .iff (inC as ψ) (inC as χ)) (q := .imp (inC as θ) (inC as ψ)) (r := .imp (inC as θ) (inC as χ)) (by ty) (by ty) (by ty) (by tauto5),
    lines_two (Ax := Ax) rich cc pa f0 (p := .iff (inC as ψ) (inC as χ)) (q := .imp (inC as θ) (inC as χ)) (r := .imp (inC as θ) (inC as ψ)) (by ty) (by ty) (by ty) (by tauto5)]
variable (bo : BoolAt G Ax as) (three : Three G Ax as)
include bo three
omit hθ in
/-- ∗22·632. The hypothesis itself gives what the equation α = α ∩ β wants of α. -/
theorem s22_632 : Pr G Ax (.imp (Eq0 as ψ χ) (Eq0 as ψ (capM as ψ χ))) := by
  have t := ty_cap (G := G) pa hψ hχ
  have rc := red_cap rich cc pa bo hψ hχ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have n := in_typed pa t
  have k : CThm G Ax (.imp (eqC as ψ χ) (.imp (.base (Coex as (inC as ψ) (inC as (capM as ψ χ)))) (eqC as ψ (capM as ψ χ)))) := by
    refine c_valid rich cc ⟨t_eqC pa hψ hχ, ok_same pa i n, t_eqC pa hψ t⟩ fun M v σ m ρ => ?_
    obtain ⟨u, su, d⟩ := red_sem rc v m ρ
    csem
    rintro ⟨g, sg, a, _⟩ e
    refine ⟨g, sg, a, g, sg, ?_, same_refl g⟩
    refine (agS_args as g ρ).mpr fun l hl => ?_
    exact ((in_iff hl ⟨u, su, d⟩).symm.trans ((allS_list as ρ).mp e l hl).symm).trans ((in_iff hl ⟨g, sg, a⟩).trans ((agS_args as g ρ).mp a l hl))
  have k : HTrace G Ax (.imp (cel (eqC as ψ χ)) (.imp (Coex as (inC as ψ) (inC as (capM as ψ χ))) (cel (eqC as ψ (capM as ψ χ))))) := k
  rw [cel_eqC, cel_eqC] at k
  have o1 := ok_Eq0 pa hψ hχ; have o2 := ok_same pa i j; have o3 := ok_same pa i n; have o4 := ok_Eq0 pa hψ t
  exact line [eq_in (Ax := Ax) rich cc pa hψ hχ mm, lines_imp (Ax := Ax) rich cc pa (fc (f_cap pa three hψ hχ rc) f0) (p := .iff (inC as ψ) (inC as χ)) (q := .iff (inC as ψ) (inC as (capM as ψ χ))) (by ty) (by ty) (by tauto5), qtrace_predicative.mpr k]
/-- ∗22·633, by ∗20·43 at the two sums, and not by ∗22·551. -/
theorem s22_633 : Pr G Ax (.imp (SubC as ψ χ) (Eq0 as (cupM as ψ θ) (cupM as (capM as ψ χ) θ))) := by
  have t := ty_cap (G := G) pa hψ hχ; have t1 := ty_cup (G := G) pa hψ hθ; have t2 := ty_cup (G := G) pa t hθ
  have r := red_cap rich cc pa bo hψ hχ; have r1 := red_cup rich cc pa bo hψ hθ; have r2 := red_cup rich cc pa bo t hθ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ; have n := in_typed pa t; have n1 := in_typed pa t1; have n2 := in_typed pa t2
  have o1 := ok_sub (G := G) pa hψ hχ; have o2 := ok_same pa n1 n2; have o3 := ok_Eq0 pa t1 t2
  exact line [lines_imp (Ax := Ax) rich cc pa (fc (f_cap pa three hψ hχ r) (fc (f_cup pa three hψ hθ r1) (fc (f_cup pa three t hθ r2) f0))) (p := .imp (inC as ψ) (inC as χ)) (q := .iff (inC as (cupM as ψ θ)) (inC as (cupM as (capM as ψ χ) θ))) (by ty) (by ty) (by tauto5),
    c20_43 (Ax := Ax) rich cc pa three mm t1 t2 r1 r2]
/-- ∗22·551. -/
theorem s22_551 : Pr G Ax (.imp (Eq0 as ψ χ) (Eq0 as (cupM as ψ θ) (cupM as χ θ))) := by
  have t := ty_cup (G := G) pa hψ hθ; have t' := ty_cup (G := G) pa hχ hθ
  have r := red_cup rich cc pa bo hψ hθ; have r' := red_cup rich cc pa bo hχ hθ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ; have n := in_typed pa t; have n' := in_typed pa t'
  have o1 := ok_Eq0 pa hψ hχ; have o3 := ok_same pa i j; have o4 := ok_same pa n n'; have o5 := ok_Eq0 pa t t'
  exact line [eq_in (Ax := Ax) rich cc pa hψ hχ mm, lines_imp (Ax := Ax) rich cc pa (fc (f_cup pa three hψ hθ r) (fc (f_cup pa three hχ hθ r') f0)) (p := .iff (inC as ψ) (inC as χ)) (q := .iff (inC as (cupM as ψ θ)) (inC as (cupM as χ θ))) (by ty) (by ty) (by tauto5),
    c20_43 (Ax := Ax) rich cc pa three mm t t' r r']
include hη in
/-- ∗22·73. -/
theorem s22_73 : Pr G Ax (.imp (.conj (Eq0 as ψ θ) (Eq0 as χ η)) (Eq0 as (cupM as ψ χ) (cupM as θ η))) := by
  have t := ty_cup (G := G) pa hψ hχ; have t' := ty_cup (G := G) pa hθ hη
  have r := red_cup rich cc pa bo hψ hχ; have r' := red_cup rich cc pa bo hθ hη
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ; have m := in_typed pa hη; have n := in_typed pa t; have n' := in_typed pa t'
  have o1 := ok_same pa i l; have o2 := ok_Eq0 pa hχ hη; have o3 := ok_same pa j m; have o4 := ok_same pa n n'; have o5 := ok_Eq0 pa t t'; have o6 := ok_Eq0 pa hψ hθ
  exact line [eq_in (Ax := Ax) rich cc pa hψ hθ mm, eq_in (Ax := Ax) rich cc pa hχ hη mm, lines_two (Ax := Ax) rich cc pa (fc (f_cup pa three hψ hχ r) (fc (f_cup pa three hθ hη r') f0)) (p := .iff (inC as ψ) (inC as θ)) (q := .iff (inC as χ) (inC as η)) (r := .iff (inC as (cupM as ψ χ)) (inC as (cupM as θ η))) (by ty) (by ty) (by ty) (by tauto5),
    c20_43 (Ax := Ax) rich cc pa three mm t t' r r']
/-- The distributive, associative and De Morgan laws for any α, β, γ. -/
theorem s22_68 : Pr G Ax (Eq0 as (cupM as (capM as ψ χ) (capM as ψ θ)) (capM as ψ (cupM as χ θ))) :=
  have t1 := ty_cap (G := G) pa hψ hχ; have t2 := ty_cap (G := G) pa hψ hθ; have t3 := ty_cup (G := G) pa hχ hθ
  qtrace_predicative.mpr (p22_68 rich cc pa three mm hψ hχ hθ (red_cap rich cc pa bo hψ hχ) (red_cap rich cc pa bo hψ hθ) (red_cup rich cc pa bo hχ hθ) (red_cup rich cc pa bo t1 t2) (red_cap rich cc pa bo hψ t3)).prop
theorem s22_69 : Pr G Ax (Eq0 as (capM as (cupM as ψ χ) (cupM as ψ θ)) (cupM as ψ (capM as χ θ))) :=
  have t1 := ty_cup (G := G) pa hψ hχ; have t2 := ty_cup (G := G) pa hψ hθ; have t3 := ty_cap (G := G) pa hχ hθ
  qtrace_predicative.mpr (p22_69 rich cc pa three mm hψ hχ hθ (red_cup rich cc pa bo hψ hχ) (red_cup rich cc pa bo hψ hθ) (red_cap rich cc pa bo hχ hθ) (red_cap rich cc pa bo t1 t2) (red_cup rich cc pa bo hψ t3)).prop
theorem s22_7 : Pr G Ax (Eq0 as (cupM as (cupM as ψ χ) θ) (cupM as ψ (cupM as χ θ))) :=
  p22_7 rich cc pa three mm hψ hχ hθ (red_cup rich cc pa bo hψ hχ) (red_cup rich cc pa bo hχ hθ) (red_cup rich cc pa bo (ty_cup pa hψ hχ) hθ) (red_cup rich cc pa bo hψ (ty_cup pa hχ hθ))
omit hθ
theorem s22_84 : Pr G Ax (Eq0 as (negM as (capM as ψ χ)) (cupM as (negM as ψ) (negM as χ))) :=
  p22_84 rich cc pa three mm hψ hχ (red_cap rich cc pa bo hψ hχ) (red_neg rich cc pa bo hψ) (red_neg rich cc pa bo hχ) (red_neg rich cc pa bo (ty_cap pa hψ hχ)) (red_cup rich cc pa bo (ty_neg pa hψ) (ty_neg pa hχ))
theorem s22_86 : Pr G Ax (Eq0 as (negM as (capM as (negM as ψ) (negM as χ))) (cupM as ψ χ)) :=
  have t := ty_cap (G := G) pa (ty_neg pa hψ) (ty_neg pa hχ)
  p22_86 rich cc pa three mm hψ hχ (red_cup rich cc pa bo hψ hχ) (red_neg rich cc pa bo hψ) (red_neg rich cc pa bo hχ) (red_cap rich cc pa bo (ty_neg pa hψ) (ty_neg pa hχ)) (red_neg rich cc pa bo t)
omit mm in
/-- ∗22·811, by ∗4·1 and ∗4·13 at the propositions and not by ∗22·8. -/
theorem s22_811 : Pr G Ax (.iff (SubC as ψ (negM as χ)) (SubC as χ (negM as ψ))) := by
  have i := in_typed pa hψ; have j := in_typed pa hχ; have n := in_typed pa (ty_neg (G := G) pa hψ); have n' := in_typed pa (ty_neg (G := G) pa hχ)
  exact lines_iff rich cc pa (fc (f_neg pa three hψ (red_neg rich cc pa bo hψ)) (fc (f_neg pa three hχ (red_neg rich cc pa bo hχ)) f0)) (p := .imp _ _) (q := .imp _ _) (by ty) (by ty) (by tauto5)
omit hψ hχ
include hf in
/-- **∗22·94 and ·95, for any f**, with no axiom of reducibility if comprehension is strict. -/
theorem s22_94 (b : Bool) : Pr G Ax (.iff (.all (cl as) (sgn b (fV as f))) (.all (cl as) (sgn b (fNegV as f)))) :=
  qtrace_predicative.mpr (p22_94 rich cc pa three mm hf b (fun _ hg => red_neg rich cc pa bo (q_lett hg)) fun _ hg => red_neg rich cc pa bo (ty_neg pa (q_lett hg))).prop
include hf in
theorem s22_95 : Pr G Ax (.iff (.ex (cl as) (fV as f)) (.ex (cl as) (fNegV as f))) :=
  qtrace_predicative.mpr (p22_95 rich cc pa three mm hf (fun _ hg => red_neg rich cc pa bo (q_lett hg)) fun _ hg => red_neg rich cc pa bo (ty_neg pa (q_lett hg))).prop
omit mm in
include hψ hχ in
/-- ∗22·6. -/
theorem s22_6 {U : RF → RF} (u : AtNames G Ax as U) : Pr G Ax (.iff (U (inC as (cupM as ψ χ))) (.all (cl as) (upF as U ψ χ))) :=
  qtrace_predicative.mpr (p22_6 rich cc pa three hψ hχ u (red_cup rich cc pa bo hψ hχ)).prop

/-! ## 2. ∗12·1 needed at α -/

omit mm bo three
include hψ
/-- ∗22·56, ·63, ·631 and ·8 each say that some class is α, so each gives ∗12·1 at α. -/
theorem need_22_56 (d : Pr G Ax (Eq0 as (cupM as ψ ψ) ψ)) : RedAt G Ax as ψ := (red_of_eq rich cc pa (ty_cup pa hψ hψ) hψ d).2
theorem need_22_8 (d : Pr G Ax (Eq0 as (negM as (negM as ψ)) ψ)) : RedAt G Ax as ψ := (red_of_eq rich cc pa (ty_neg pa (ty_neg pa hψ)) hψ d).2
section
include hχ
theorem need_22_63 (d : Pr G Ax (Eq0 as (cupM as ψ (capM as ψ χ)) ψ)) : RedAt G Ax as ψ := (red_of_eq rich cc pa (ty_cup pa hψ (ty_cap pa hψ hχ)) hψ d).2
theorem need_22_631 (d : Pr G Ax (Eq0 as (capM as ψ (cupM as ψ χ)) ψ)) : RedAt G Ax as ψ := (red_of_eq rich cc pa (ty_cap pa hψ (ty_cup pa hψ hχ)) hψ d).2
end
/-- ∗22·62, ·621 and ·92 at α, α: since α ⊂ α. -/
theorem need_22_62 (d : Pr G Ax (.iff (SubC as ψ ψ) (Eq0 as (cupM as ψ ψ) ψ))) : RedAt G Ax as ψ := need_22_56 rich cc pa hψ (iff_mpr' cc (p22_42 rich pa hψ) d)
theorem need_22_621 (d : Pr G Ax (.iff (SubC as ψ ψ) (Eq0 as (capM as ψ ψ) ψ))) : RedAt G Ax as ψ := (red_of_eq rich cc pa (ty_cap pa hψ hψ) hψ (iff_mpr' cc (p22_42 rich pa hψ) d)).2
theorem need_22_92 (d : Pr G Ax (.imp (SubC as ψ ψ) (Eq0 as ψ (cupM as ψ (difM as ψ ψ))))) : RedAt G Ax as ψ := (red_of_eq rich cc pa hψ (ty_cup pa hψ (ty_dif pa hψ hψ)) (.mp (p22_42 rich pa hψ) d)).1
include mm bo
/-- ∗22·83 at α, α, and ∗22·831 at α, − α: since − α = − α wants nothing. -/
theorem need_22_83 (d : Pr G Ax (.iff (Eq0 as ψ ψ) (Eq0 as (negM as ψ) (negM as ψ)))) : RedAt G Ax as ψ :=
  (red_of_eq rich cc pa hψ hψ (iff_mp' cc (c20_2 rich cc pa mm (ty_neg pa hψ) (red_neg rich cc pa bo hψ)) d)).1
theorem need_22_831 (d : Pr G Ax (.iff (Eq0 as ψ (negM as (negM as ψ))) (Eq0 as (negM as ψ) (negM as ψ)))) : RedAt G Ax as ψ :=
  (red_of_eq rich cc pa hψ (ty_neg pa (ty_neg pa hψ)) (iff_mp' cc (c20_2 rich cc pa mm (ty_neg pa hψ) (red_neg rich cc pa bo hψ)) d)).1
end
end M3

#print axioms M3.iff_mpr'
#print axioms M3.eq_in
#print axioms M3.red_of_eq
#print axioms M3.s22_54
#print axioms M3.s22_55
#print axioms M3.s22_632
#print axioms M3.s22_633
#print axioms M3.s22_551
#print axioms M3.s22_73
#print axioms M3.s22_68
#print axioms M3.s22_69
#print axioms M3.s22_7
#print axioms M3.s22_84
#print axioms M3.s22_86
#print axioms M3.s22_811
#print axioms M3.s22_94
#print axioms M3.s22_95
#print axioms M3.s22_6
#print axioms M3.need_22_56
#print axioms M3.need_22_8
#print axioms M3.need_22_63
#print axioms M3.need_22_631
#print axioms M3.need_22_62
#print axioms M3.need_22_621
#print axioms M3.need_22_92
#print axioms M3.need_22_83
#print axioms M3.need_22_831
