import Research.M3.Star23
import Research.M3.Star22RestPremisses
/-
CC-166 · What ∗23 needs: ∗12·1, ∗12·11, comprehension, descriptions and identity.
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

  `star23`             all 72 from ∗12·1 and ∗12·11 for expressions, with no comprehension
  `star23_binary`      all 72 from strict comprehension and ∗12·11, without ∗12·1
  `star23_strict`      58 of them from strict comprehension with *no* axiom of reducibility
  `star23_not_free`    the other 14 are not derivable without ∗12·11, for a relation given by a
                       function of order 2 or more, whatever the comprehension, ∗12·1 included
  `binary_not_enough`  ∗12·11 with neither comprehension nor ∗12·1 does not give ∗23·41

∗23·81 is taken as emended and the others as printed. New for ∗22 too, since they are proved for any list of
arguments: `red_isCls`, that ∗22·36·37·38 need no reducibility if comprehension is strict; and ∗22·351 and ·481
likewise, while ∗22·39·391·392·41 give ∗12·1 back. The audit of ∗22 (PR #201) has these as "not studied".

The shorter ways are ALTERNATIVE: they are ours, not PM's, and go by the completeness theorem.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. For any list of arguments -/

section Any
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ χ θ : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ) (hθ : TY G (pushN as rnil) θ)
include rich cc pa
/-- **∗12·1 at "(∃φ) . α = ẑ(φ!z)"**, the function that defines Cls (Rel, for two arguments), from comprehension: it
    is true of every φ!ẑ, taking φ itself. -/
theorem red_isCls (bo : BoolAt G Ax (A1 (cl as))) : RedAt G Ax (A1 (cl as)) (isCls as) := by
  have p1 : PredicativeA (A1 (cl as)) := pa1 (cl_pred pa)
  refine c_valid (c := .base (compN (A1 (cl as)) (maxOrder (A1 (cl as)) + 1) (isCls as))) rich cc (red_typed p1 (isCls_typed pa rnil)) fun M v σ m ρ => (tru_compN σ ρ).mpr ?_
  obtain ⟨c, d⟩ := bool_sem rich p1 bo v m
  obtain ⟨y, _, hy⟩ := rich (cl (A1 (cl as))) (predicative_wf _ (cl_pred p1)) 0
  obtain ⟨g', sg', e'⟩ := d (σ y) (m y _ hy)
  obtain ⟨u, su, e⟩ := c (σ y) g' (m y _ hy) sg'
  obtain ⟨k, sk, ek⟩ := d u su
  refine ⟨k, sk, (agS_args (A1 (cl as)) k ρ).mpr fun l hl => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · refine (ek l hl).mp fun q => ?_
    have q := (e l hl).mpr q
    exact (e' l hl).mpr q.2 q.1
  · match l, hl with
    | [g], hl =>
      have sg : M.S (cl as) g := hl.1
      refine (cel_true _ _ _).mpr ⟨g, sg, g, sg, ?_, ?_⟩
      · exact (agS_cv as σ _ g g).mpr (co_refl _ _)
      · exact (tru_identT _ _ _ _).mpr (same_refl g)
include hψ hχ
omit hψ in
/-- Functions with one extension have ∗12·1 together. -/
theorem red_congr (h : ∀ (M : Str) (σ ρ : Nat → M.D), M.tru σ ψ ρ ↔ M.tru σ χ ρ) (r : RedAt G Ax as ψ) : RedAt G Ax as χ := by
  refine c_valid (c := .base (compN as (maxOrder as + 1) χ)) rich cc (red_typed pa hχ) fun M v σ m ρ => (tru_compN σ ρ).mpr ?_
  obtain ⟨g, sg, e⟩ := red_sem r v m ρ
  exact ⟨g, sg, (agS_args as g ρ).mpr fun l hl => (h M σ _).symm.trans ((agS_args as g ρ).mp e l hl)⟩
omit hχ in
/-- ∗12·1 at ∼ψ gives it at ψ. -/
theorem red_of_neg (bo : BoolAt G Ax as) (r : RedAt G Ax as (.neg ψ)) : RedAt G Ax as ψ := by
  refine c_valid (c := .base (compN as (maxOrder as + 1) ψ)) rich cc (red_typed pa hψ) fun M v σ m ρ => (tru_compN σ ρ).mpr ?_
  exact neg_sem rich pa bo.2 v m ρ (red_sem r v m ρ)
variable (bo : BoolAt G Ax as) (three : Three G Ax as) (mm : Leib G Ax as)
include mm bo three
omit hχ in
/-- ∗22·351, for any α. -/
theorem s22_351 : Pr G Ax (.neg (Eq0 as (negM as ψ) ψ)) := by
  have tn := ty_neg (G := G) pa hψ
  have i := in_typed pa hψ; have n := in_typed pa tn
  have t : TY G (pushN as rnil) (.iff (inC as (negM as ψ)) (inC as ψ)) := ⟨⟨n, i⟩, i, n⟩
  have o3 := ok_same pa n i; have o4 := ok_Eq0 pa tn hψ
  have o2 : OK G (allN as (.neg (.iff (inC as (negM as ψ)) (inC as ψ)))) := allN_q pa (p := .neg _) t
  exact line [eq_in (Ax := Ax) rich cc pa tn hψ mm, n10_251 (Ax := Ax) rich cc pa t,
    lines (Ax := Ax) rich cc pa (fc (f_neg pa three hψ (red_neg rich cc pa bo hψ)) f0) (q := .neg (.iff (inC as (negM as ψ)) (inC as ψ))) t (by tauto5)]
include hθ in
/-- ∗22·481, for any α, β, γ. -/
theorem s22_481 : Pr G Ax (.imp (Eq0 as ψ χ) (Eq0 as (capM as ψ θ) (capM as χ θ))) := by
  have t := ty_cap (G := G) pa hψ hθ; have t' := ty_cap (G := G) pa hχ hθ
  have r := red_cap rich cc pa bo hψ hθ; have r' := red_cap rich cc pa bo hχ hθ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ; have n := in_typed pa t; have n' := in_typed pa t'
  have o1 := ok_Eq0 pa hψ hχ; have o3 := ok_same pa i j; have o4 := ok_same pa n n'; have o5 := ok_Eq0 pa t t'
  exact line [eq_in (Ax := Ax) rich cc pa hψ hχ mm, lines_imp (Ax := Ax) rich cc pa (fc (f_cap pa three hψ hθ r) (fc (f_cap pa three hχ hθ r') f0)) (p := .iff (inC as ψ) (inC as χ)) (q := .iff (inC as (capM as ψ θ)) (inC as (capM as χ θ))) (by ty) (by ty) (by tauto5),
    c20_43 (Ax := Ax) rich cc pa three mm t t' r r']
omit hχ bo three mm
/-- ∗22·39 at φ, φ gives ∗12·1 at φ. -/
theorem need_22_39 (d : Pr G Ax (Eq0 as (capM as ψ ψ) (.conj ψ ψ))) : RedAt G Ax as ψ :=
  red_congr rich cc pa (ψ := .conj ψ ψ) hψ (fun _ _ _ => (tru_conj _ _ _ _).trans and_self_iff) (red_of_eq rich cc pa (ty_cap pa hψ hψ) (χ := .conj ψ ψ) ⟨hψ, hψ⟩ d).2
/-- ∗22·391 at φ, φ. -/
theorem need_22_391 (d : Pr G Ax (Eq0 as (cupM as ψ ψ) (.disj ψ ψ))) : RedAt G Ax as ψ :=
  red_congr rich cc pa (ψ := .disj ψ ψ) hψ (fun _ _ _ => or_self_iff) (red_of_eq rich cc pa (ty_cup pa hψ hψ) (χ := .disj ψ ψ) ⟨hψ, hψ⟩ d).2
/-- ∗22·392. -/
theorem need_22_392 (bo : BoolAt G Ax as) (d : Pr G Ax (Eq0 as (negM as ψ) (.neg ψ))) : RedAt G Ax as ψ :=
  red_of_neg rich cc pa hψ bo (red_of_eq rich cc pa (ty_neg pa hψ) (χ := .neg ψ) hψ d).2
/-- ∗22·41 at α, α. -/
theorem need_22_41 (d : Pr G Ax (.iff (.conj (SubC as ψ ψ) (SubC as ψ ψ)) (Eq0 as ψ ψ))) : RedAt G Ax as ψ := by
  have o := ok_sub (G := G) pa hψ hψ; have o2 := ok_Eq0 pa hψ hψ
  have k : Pr G Ax (Eq0 as ψ ψ) := line [p22_42 (Ax := Ax) rich pa hψ, d]
  exact (red_of_eq rich cc pa hψ hψ k).1
end Any
/-- `BoolAt` in the order reading of comprehension too. -/
theorem bool_order {as : Args} (pa : PredicativeA as) {r : RedMode} {ks : List Nat} : BoolAt G (Hist G .order r ks) as := by
  have up : ∀ {u}, HTrace G (Hist G .strict r ks) u → HTrace G (Hist G .order r ks) u := fun d => d.mono fun w h => .ax (h.imp hmat_order id)
  have b := bool_strict (G := G) pa (r := r) (ks := ks)
  exact ⟨fun y z hy hz => up (b.1 y z hy hz), fun y hy => up (b.2 y hy)⟩

/-! ## 2. All 72 -/

/-- The 72 propositions of ∗23 for relations of types a and b: ∗23·81 as emended, the others as printed. -/
structure Star23 (G : RCtx) (Ax : RF → Prop) (a b : RTy) : Prop where
  n1 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.iff (SubR a b ψ χ) (allN (A2 a b) (.imp (inR a b ψ) (inR a b χ))))
  n2 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (capR a b ψ χ) (.conj (inR a b ψ) (inR a b χ)))
  n3 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (cupR a b ψ χ) (.disj (inR a b ψ) (inR a b χ)))
  n31 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (EqR a b (negR a b ψ) (.neg (inR a b ψ)))
  n32 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (difR a b ψ χ) (.conj (inR a b ψ) (.neg (inR a b χ))))
  n33 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (CoexR a b (inR a b (capR a b ψ χ)) (.conj (inR a b ψ) (inR a b χ)))
  n34 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (CoexR a b (inR a b (cupR a b ψ χ)) (.disj (inR a b ψ) (inR a b χ)))
  n35 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (CoexR a b (inR a b (negR a b ψ)) (.neg (inR a b ψ)))
  n351 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (.neg (EqR a b (negR a b ψ) ψ))
  n36 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (cel (memUp (A2 a b) (capR a b ψ χ) (isCls (A2 a b))))
  n37 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (cel (memUp (A2 a b) (cupR a b ψ χ) (isCls (A2 a b))))
  n38 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (cel (memUp (A2 a b) (negR a b ψ) (isCls (A2 a b))))
  n39 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (capR a b ψ χ) (.conj ψ χ))
  n391 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (cupR a b ψ χ) (.disj ψ χ))
  n392 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (EqR a b (negR a b ψ) (.neg ψ))
  n4 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.iff (.conj (SubR a b ψ χ) (SubR a b χ ψ)) (CoexR a b (inR a b ψ) (inR a b χ)))
  n41 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.iff (.conj (SubR a b ψ χ) (SubR a b χ ψ)) (EqR a b ψ χ))
  n42 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (SubR a b ψ ψ)
  n43 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (SubR a b (capR a b ψ χ) ψ)
  n44 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (.conj (SubR a b ψ χ) (SubR a b χ θ)) (SubR a b ψ θ))
  n441 : ∀ {ψ} {χ} {x} {y}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → G x = some a → G y = some b → Pr G Ax (.imp (.conj (SubR a b ψ χ) (rat2 x y (inR a b ψ))) (rat2 x y (inR a b χ)))
  n45 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (.conj (SubR a b ψ χ) (SubR a b ψ θ)) (SubR a b ψ (capR a b χ θ)))
  n46 : ∀ {ψ} {χ} {x} {y}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → G x = some a → G y = some b → Pr G Ax (.imp (.conj (rat2 x y (inR a b ψ)) (SubR a b ψ χ)) (rat2 x y (inR a b χ)))
  n47 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (SubR a b ψ θ) (SubR a b (capR a b ψ χ) θ))
  n48 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (SubR a b ψ χ) (SubR a b (capR a b ψ θ) (capR a b χ θ)))
  n481 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (EqR a b ψ χ) (EqR a b (capR a b ψ θ) (capR a b χ θ)))
  n49 : ∀ {ψ} {χ} {θ} {η}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → TY G (rpush b (rpush a rnil)) η → Pr G Ax (.imp (.conj (SubR a b ψ χ) (SubR a b θ η)) (SubR a b (capR a b ψ θ) (capR a b χ η)))
  n5 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (EqR a b (capR a b ψ ψ) ψ)
  n51 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (capR a b ψ χ) (capR a b χ ψ))
  n52 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (EqR a b (capR a b (capR a b ψ χ) θ) (capR a b ψ (capR a b χ θ)))
  n54 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (EqR a b ψ χ) (.iff (SubR a b ψ θ) (SubR a b χ θ)))
  n55 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (EqR a b ψ χ) (.iff (SubR a b θ ψ) (SubR a b θ χ)))
  n551 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (EqR a b ψ χ) (EqR a b (cupR a b ψ θ) (cupR a b χ θ)))
  n56 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (EqR a b (cupR a b ψ ψ) ψ)
  n57 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (cupR a b ψ χ) (cupR a b χ ψ))
  n58 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.conj (SubR a b ψ (cupR a b ψ χ)) (SubR a b χ (cupR a b ψ χ)))
  n59 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.iff (.conj (SubR a b ψ θ) (SubR a b χ θ)) (SubR a b (cupR a b ψ χ) θ))
  n6 : ∀ {ψ} {χ} {x} {y}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → G x = some a → G y = some b → Pr G Ax (.iff (rat2 x y (inR a b (cupR a b ψ χ))) (.all (cl (A2 a b)) (upF (A2 a b) (rat2 x y) ψ χ)))
  n61 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (SubR a b ψ χ) (SubR a b ψ (cupR a b χ θ)))
  n62 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.iff (SubR a b ψ χ) (EqR a b (cupR a b ψ χ) χ))
  n621 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.iff (SubR a b ψ χ) (EqR a b (capR a b ψ χ) ψ))
  n63 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (cupR a b ψ (capR a b ψ χ)) ψ)
  n631 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (capR a b ψ (cupR a b ψ χ)) ψ)
  n632 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.imp (EqR a b ψ χ) (EqR a b ψ (capR a b ψ χ)))
  n633 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (SubR a b ψ χ) (EqR a b (cupR a b ψ θ) (cupR a b (capR a b ψ χ) θ)))
  n64 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (.disj (SubR a b ψ θ) (SubR a b χ θ)) (SubR a b (capR a b ψ χ) θ))
  n65 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (.disj (SubR a b ψ χ) (SubR a b ψ θ)) (SubR a b ψ (cupR a b χ θ)))
  n66 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (SubR a b ψ χ) (SubR a b (cupR a b ψ θ) (cupR a b χ θ)))
  n68 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (EqR a b (cupR a b (capR a b ψ χ) (capR a b ψ θ)) (capR a b ψ (cupR a b χ θ)))
  n69 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (EqR a b (capR a b (cupR a b ψ χ) (cupR a b ψ θ)) (cupR a b ψ (capR a b χ θ)))
  n7 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (EqR a b (cupR a b (cupR a b ψ χ) θ) (cupR a b ψ (cupR a b χ θ)))
  n72 : ∀ {ψ} {χ} {θ} {η}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → TY G (rpush b (rpush a rnil)) η → Pr G Ax (.imp (.conj (SubR a b ψ θ) (SubR a b χ η)) (SubR a b (cupR a b ψ χ) (cupR a b θ η)))
  n73 : ∀ {ψ} {χ} {θ} {η}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → TY G (rpush b (rpush a rnil)) η → Pr G Ax (.imp (.conj (EqR a b ψ θ) (EqR a b χ η)) (EqR a b (cupR a b ψ χ) (cupR a b θ η)))
  n74 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.iff (.conj (SubR a b (capR a b ψ χ) θ) (SubR a b (capR a b ψ θ) χ)) (EqR a b (capR a b ψ χ) (capR a b ψ θ)))
  n8 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (EqR a b (negR a b (negR a b ψ)) ψ)
  n81 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.iff (SubR a b ψ χ) (SubR a b (negR a b χ) (negR a b ψ)))
  n811 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.iff (SubR a b ψ (negR a b χ)) (SubR a b χ (negR a b ψ)))
  n82 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.iff (SubR a b (capR a b ψ χ) θ) (SubR a b (difR a b ψ θ) (negR a b χ)))
  n83 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.iff (EqR a b ψ χ) (EqR a b (negR a b ψ) (negR a b χ)))
  n831 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.iff (EqR a b ψ (negR a b χ)) (EqR a b χ (negR a b ψ)))
  n84 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (negR a b (capR a b ψ χ)) (cupR a b (negR a b ψ) (negR a b χ)))
  n85 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (capR a b ψ χ) (negR a b (cupR a b (negR a b ψ) (negR a b χ))))
  n86 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (negR a b (capR a b (negR a b ψ) (negR a b χ))) (cupR a b ψ χ))
  n87 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (capR a b (negR a b ψ) (negR a b χ)) (negR a b (cupR a b ψ χ)))
  n88 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (allN (A2 a b) (inR a b (cupR a b ψ (negR a b ψ))))
  n89 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (allN (A2 a b) (.neg (inR a b (difR a b ψ ψ))))
  n9 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (difR a b (cupR a b ψ χ) χ) (difR a b ψ χ))
  n91 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (cupR a b ψ χ) (cupR a b ψ (difR a b χ ψ)))
  n92 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.imp (SubR a b ψ χ) (EqR a b χ (cupR a b ψ (difR a b χ ψ))))
  n93 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (difR a b ψ χ) (difR a b ψ (capR a b ψ χ)))
  n94 : ∀ {f}, TY G (rpush (cl (A2 a b)) rnil) f → Pr G Ax (.iff (.all (cl (A2 a b)) (fV (A2 a b) f)) (.all (cl (A2 a b)) (fNegV (A2 a b) f)))
  n95 : ∀ {f}, TY G (rpush (cl (A2 a b)) rnil) f → Pr G Ax (.iff (.ex (cl (A2 a b)) (fV (A2 a b) f)) (.ex (cl (A2 a b)) (fNegV (A2 a b) f)))

section Of
variable {a b : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) (mm : Leib G Ax (A2 a b))
include rich cc pa pb mm
theorem star23_of (re : ∀ {p}, TY G (rpush b (rpush a rnil)) p → RedAt G Ax (A2 a b) p) (ri : RedAt G Ax (A1 (cl (A2 a b))) (isCls (A2 a b))) : Star23 G Ax a b :=
  have q : PredicativeA (A2 a b) := pa2 pa pb
  {
  n1 := fun hψ hχ => p23_1 pa pb hψ hχ
  n2 := fun hψ hχ => p23_2 rich cc pa pb mm hψ hχ (re (ty_cap q hψ hχ))
  n3 := fun hψ hχ => p23_3 rich cc pa pb mm hψ hχ (re (ty_cup q hψ hχ))
  n31 := fun hψ => p23_31 rich cc pa pb mm hψ (re (ty_neg q hψ))
  n32 := fun hψ hχ => p23_32 rich cc pa pb hψ hχ (re (ty_neg q hχ)) (re (ty_dif q hψ hχ))
  n33 := fun hψ hχ => p23_33 rich cc pa pb hψ hχ (re (ty_cap q hψ hχ))
  n34 := fun hψ hχ => p23_34 rich cc pa pb hψ hχ (re (ty_cup q hψ hχ))
  n35 := fun hψ => p23_35 rich cc pa pb hψ (re (ty_neg q hψ))
  n351 := fun hψ => p23_351 rich cc pa pb mm hψ (re hψ) (re (ty_neg q hψ))
  n36 := fun hψ hχ => p23_36 rich cc pa pb hψ hχ (re (ty_cap q hψ hχ)) ri
  n37 := fun hψ hχ => p23_37 rich cc pa pb hψ hχ (re (ty_cup q hψ hχ)) ri
  n38 := fun hψ => p23_38 rich cc pa pb hψ (re (ty_neg q hψ)) ri
  n39 := fun hψ hχ => p23_39 rich cc pa pb mm hψ hχ (re hψ) (re hχ) (re (ty_cap q hψ hχ))
  n391 := fun hψ hχ => p23_391 rich cc pa pb mm hψ hχ (re hψ) (re hχ) (re (ty_cup q hψ hχ))
  n392 := fun hψ => p23_392 rich cc pa pb mm hψ (re hψ) (re (ty_neg q hψ))
  n4 := fun hψ hχ => p23_4 rich cc pa pb hψ hχ
  n41 := fun hψ hχ => p23_41 rich cc pa pb mm hψ hχ (re hψ) (re hχ)
  n42 := fun hψ => p23_42 rich pa pb hψ
  n43 := fun hψ hχ => p23_43 rich cc pa pb hψ hχ (re (ty_cap q hψ hχ))
  n44 := fun hψ hχ hθ => p23_44 rich cc pa pb hψ hχ hθ
  n441 := fun hψ hχ hx hy => p23_441 cc pa pb hψ hχ hx hy
  n45 := fun hψ hχ hθ => p23_45 rich cc pa pb hψ hχ hθ (re (ty_cap q hχ hθ))
  n46 := fun hψ hχ hx hy => p23_46 cc pa pb hψ hχ hx hy
  n47 := fun hψ hχ hθ => p23_47 rich cc pa pb hψ hχ hθ (re (ty_cap q hψ hχ))
  n48 := fun hψ hχ hθ => p23_48 rich cc pa pb hψ hχ hθ (re (ty_cap q hψ hθ)) (re (ty_cap q hχ hθ))
  n481 := fun hψ hχ hθ => p23_481 rich cc pa pb mm hψ hχ hθ (re hψ) (re hχ) (re (ty_cap q hψ hθ)) (re (ty_cap q hχ hθ))
  n49 := fun hψ hχ hθ hη => p23_49 rich cc pa pb hψ hχ hθ hη (re (ty_cap q hψ hθ)) (re (ty_cap q hχ hη))
  n5 := fun hψ => p23_5 rich cc pa pb mm hψ (re hψ) (re (ty_cap q hψ hψ))
  n51 := fun hψ hχ => p23_51 rich cc pa pb mm hψ hχ (re (ty_cap q hψ hχ)) (re (ty_cap q hχ hψ))
  n52 := fun hψ hχ hθ => p23_52 rich cc pa pb mm hψ hχ hθ (re (ty_cap q hψ hχ)) (re (ty_cap q hχ hθ)) (re (ty_cap q (ty_cap q hψ hχ) hθ)) (re (ty_cap q hψ (ty_cap q hχ hθ)))
  n54 := fun hψ hχ hθ => p23_54 rich cc pa pb mm hψ hχ hθ (re hψ) (re hχ)
  n55 := fun hψ hχ hθ => p23_55 rich cc pa pb mm hψ hχ hθ (re hψ) (re hχ)
  n551 := fun hψ hχ hθ => p23_551 rich cc pa pb mm hψ hχ hθ (re hψ) (re hχ) (re (ty_cup q hψ hθ)) (re (ty_cup q hχ hθ))
  n56 := fun hψ => p23_56 rich cc pa pb mm hψ (re hψ) (re (ty_cup q hψ hψ))
  n57 := fun hψ hχ => p23_57 rich cc pa pb mm hψ hχ (re (ty_cup q hψ hχ)) (re (ty_cup q hχ hψ))
  n58 := fun hψ hχ => p23_58 rich cc pa pb hψ hχ (re (ty_cup q hψ hχ))
  n59 := fun hψ hχ hθ => p23_59 rich cc pa pb hψ hχ hθ (re (ty_cup q hψ hχ))
  n6 := fun hψ hχ hx hy => p23_6 rich cc pa pb hψ hχ hx hy (re (ty_cup q hψ hχ))
  n61 := fun hψ hχ hθ => p23_61 rich cc pa pb hψ hχ hθ (re (ty_cup q hχ hθ))
  n62 := fun hψ hχ => p23_62 rich cc pa pb mm hψ hχ (re hχ) (re (ty_cup q hψ hχ))
  n621 := fun hψ hχ => p23_621 rich cc pa pb mm hψ hχ (re hψ) (re (ty_cap q hψ hχ))
  n63 := fun hψ hχ => p23_63 rich cc pa pb mm hψ hχ (re hψ) (re (ty_cap q hψ hχ)) (re (ty_cup q hψ (ty_cap q hψ hχ)))
  n631 := fun hψ hχ => p23_631 rich cc pa pb mm hψ hχ (re hψ) (re (ty_cup q hψ hχ)) (re (ty_cap q hψ (ty_cup q hψ hχ)))
  n632 := fun hψ hχ => p23_632 rich cc pa pb mm hψ hχ (re hψ) (re hχ) (re (ty_cap q hψ hχ))
  n633 := fun hψ hχ hθ => p23_633 rich cc pa pb mm hψ hχ hθ (re hψ) (re (ty_cap q hψ hχ)) (re (ty_cup q hψ hθ)) (re (ty_cup q (ty_cap q hψ hχ) hθ))
  n64 := fun hψ hχ hθ => p23_64 rich cc pa pb mm hψ hχ hθ (re (ty_cap q hψ hχ)) (re (ty_cap q hχ hψ))
  n65 := fun hψ hχ hθ => p23_65 rich cc pa pb mm hψ hχ hθ (re (ty_cup q hχ hθ)) (re (ty_cup q hθ hχ))
  n66 := fun hψ hχ hθ => p23_66 rich cc pa pb hψ hχ hθ (re (ty_cup q hψ hθ)) (re (ty_cup q hχ hθ))
  n68 := fun hψ hχ hθ => p23_68 rich cc pa pb mm hψ hχ hθ (re (ty_cap q hψ hχ)) (re (ty_cap q hψ hθ)) (re (ty_cup q hχ hθ)) (re (ty_cup q (ty_cap q hψ hχ) (ty_cap q hψ hθ))) (re (ty_cap q hψ (ty_cup q hχ hθ)))
  n69 := fun hψ hχ hθ => p23_69 rich cc pa pb mm hψ hχ hθ (re (ty_cup q hψ hχ)) (re (ty_cup q hψ hθ)) (re (ty_cap q hχ hθ)) (re (ty_cap q (ty_cup q hψ hχ) (ty_cup q hψ hθ))) (re (ty_cup q hψ (ty_cap q hχ hθ)))
  n7 := fun hψ hχ hθ => p23_7 rich cc pa pb mm hψ hχ hθ (re (ty_cup q hψ hχ)) (re (ty_cup q hχ hθ)) (re (ty_cup q (ty_cup q hψ hχ) hθ)) (re (ty_cup q hψ (ty_cup q hχ hθ)))
  n72 := fun hψ hχ hθ hη => p23_72 rich cc pa pb hψ hχ hθ hη (re (ty_cup q hψ hχ)) (re (ty_cup q hθ hη))
  n73 := fun hψ hχ hθ hη => p23_73 rich cc pa pb mm hψ hχ hθ hη (re hψ) (re hχ) (re hθ) (re hη) (re (ty_cup q hψ hχ)) (re (ty_cup q hθ hη))
  n74 := fun hψ hχ hθ => p23_74 rich cc pa pb mm hψ hχ hθ (re (ty_cap q hψ hχ)) (re (ty_cap q hψ hθ))
  n8 := fun hψ => p23_8 rich cc pa pb mm hψ (re hψ) (re (ty_neg q hψ)) (re (ty_neg q (ty_neg q hψ)))
  n81 := fun hψ hχ => p23_81 rich cc pa pb hψ hχ (re (ty_neg q hψ)) (re (ty_neg q hχ))
  n811 := fun hψ hχ => p23_811 rich cc pa pb mm hψ hχ (re hχ) (re (ty_neg q hψ)) (re (ty_neg q hχ)) (re (ty_neg q (ty_neg q hχ)))
  n82 := fun hψ hχ hθ => p23_82 rich cc pa pb hψ hχ hθ (re (ty_cap q hψ hχ)) (re (ty_neg q hθ)) (re (ty_dif q hψ hθ)) (re (ty_neg q hχ))
  n83 := fun hψ hχ => p23_83 rich cc pa pb mm hψ hχ (re hψ) (re hχ) (re (ty_neg q hψ)) (re (ty_neg q hχ))
  n831 := fun hψ hχ => p23_831 rich cc pa pb mm hψ hχ (re hψ) (re hχ) (re (ty_neg q hψ)) (re (ty_neg q hχ))
  n84 := fun hψ hχ => p23_84 rich cc pa pb mm hψ hχ (re (ty_cap q hψ hχ)) (re (ty_neg q hψ)) (re (ty_neg q hχ)) (re (ty_neg q (ty_cap q hψ hχ))) (re (ty_cup q (ty_neg q hψ) (ty_neg q hχ)))
  n85 := fun hψ hχ => p23_85 rich cc pa pb mm hψ hχ (re (ty_cap q hψ hχ)) (re (ty_neg q hψ)) (re (ty_neg q hχ)) (re (ty_neg q (ty_cap q hψ hχ))) (re (ty_cup q (ty_neg q hψ) (ty_neg q hχ))) (re (ty_neg q (ty_cup q (ty_neg q hψ) (ty_neg q hχ))))
  n86 := fun hψ hχ => p23_86 rich cc pa pb mm hψ hχ (re (ty_cup q hψ hχ)) (re (ty_neg q hψ)) (re (ty_neg q hχ)) (re (ty_cap q (ty_neg q hψ) (ty_neg q hχ))) (re (ty_neg q (ty_cap q (ty_neg q hψ) (ty_neg q hχ))))
  n87 := fun hψ hχ => p23_87 rich cc pa pb mm hψ hχ (re (ty_cup q hψ hχ)) (re (ty_neg q hψ)) (re (ty_neg q hχ)) (re (ty_cap q (ty_neg q hψ) (ty_neg q hχ))) (re (ty_neg q (ty_cap q (ty_neg q hψ) (ty_neg q hχ)))) (re (ty_neg q (ty_cup q hψ hχ)))
  n88 := fun hψ => p23_88 rich cc pa pb hψ (re (ty_neg q hψ)) (re (ty_cup q hψ (ty_neg q hψ)))
  n89 := fun hψ => p23_89 rich cc pa pb hψ (re (ty_neg q hψ)) (re (ty_dif q hψ hψ))
  n9 := fun hψ hχ => p23_9 rich cc pa pb mm hψ hχ (re (ty_neg q hχ)) (re (ty_cup q hψ hχ)) (re (ty_dif q (ty_cup q hψ hχ) hχ)) (re (ty_dif q hψ hχ))
  n91 := fun hψ hχ => p23_91 rich cc pa pb mm hψ hχ (re (ty_cup q hψ hχ)) (re (ty_neg q hψ)) (re (ty_dif q hχ hψ)) (re (ty_cup q hψ (ty_dif q hχ hψ)))
  n92 := fun hψ hχ => p23_92 rich cc pa pb mm hψ hχ (re hχ) (re (ty_cup q hψ hχ)) (re (ty_neg q hψ)) (re (ty_dif q hχ hψ)) (re (ty_cup q hψ (ty_dif q hχ hψ)))
  n93 := fun hψ hχ => p23_93 rich cc pa pb mm hψ hχ (re (ty_cap q hψ hχ)) (re (ty_neg q hχ)) (re (ty_dif q hψ hχ)) (re (ty_neg q (ty_cap q hψ hχ))) (re (ty_dif q hψ (ty_cap q hψ hχ)))
  n94 := fun hf => p23_94 rich cc pa pb mm hf (fun _ hg => re (ty_neg q (q_lett hg))) (fun _ hg => re (ty_neg q (ty_neg q (q_lett hg))))
  n95 := fun hf => p23_95 rich cc pa pb mm hf (fun _ hg => re (ty_neg q (q_lett hg))) (fun _ hg => re (ty_neg q (ty_neg q (q_lett hg)))) }

/-! ## 3. 58 of them without reducibility -/

/-- The 58 of them that hold without ∗12·1 and ∗12·11, comprehension being strict. -/
structure Star23Free (G : RCtx) (Ax : RF → Prop) (a b : RTy) : Prop where
  n1 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.iff (SubR a b ψ χ) (allN (A2 a b) (.imp (inR a b ψ) (inR a b χ))))
  n2 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (capR a b ψ χ) (.conj (inR a b ψ) (inR a b χ)))
  n3 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (cupR a b ψ χ) (.disj (inR a b ψ) (inR a b χ)))
  n31 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (EqR a b (negR a b ψ) (.neg (inR a b ψ)))
  n32 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (difR a b ψ χ) (.conj (inR a b ψ) (.neg (inR a b χ))))
  n33 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (CoexR a b (inR a b (capR a b ψ χ)) (.conj (inR a b ψ) (inR a b χ)))
  n34 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (CoexR a b (inR a b (cupR a b ψ χ)) (.disj (inR a b ψ) (inR a b χ)))
  n35 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (CoexR a b (inR a b (negR a b ψ)) (.neg (inR a b ψ)))
  n351 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (.neg (EqR a b (negR a b ψ) ψ))
  n36 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (cel (memUp (A2 a b) (capR a b ψ χ) (isCls (A2 a b))))
  n37 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (cel (memUp (A2 a b) (cupR a b ψ χ) (isCls (A2 a b))))
  n38 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (cel (memUp (A2 a b) (negR a b ψ) (isCls (A2 a b))))
  n4 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.iff (.conj (SubR a b ψ χ) (SubR a b χ ψ)) (CoexR a b (inR a b ψ) (inR a b χ)))
  n42 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (SubR a b ψ ψ)
  n43 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (SubR a b (capR a b ψ χ) ψ)
  n44 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (.conj (SubR a b ψ χ) (SubR a b χ θ)) (SubR a b ψ θ))
  n441 : ∀ {ψ} {χ} {x} {y}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → G x = some a → G y = some b → Pr G Ax (.imp (.conj (SubR a b ψ χ) (rat2 x y (inR a b ψ))) (rat2 x y (inR a b χ)))
  n45 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (.conj (SubR a b ψ χ) (SubR a b ψ θ)) (SubR a b ψ (capR a b χ θ)))
  n46 : ∀ {ψ} {χ} {x} {y}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → G x = some a → G y = some b → Pr G Ax (.imp (.conj (rat2 x y (inR a b ψ)) (SubR a b ψ χ)) (rat2 x y (inR a b χ)))
  n47 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (SubR a b ψ θ) (SubR a b (capR a b ψ χ) θ))
  n48 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (SubR a b ψ χ) (SubR a b (capR a b ψ θ) (capR a b χ θ)))
  n481 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (EqR a b ψ χ) (EqR a b (capR a b ψ θ) (capR a b χ θ)))
  n49 : ∀ {ψ} {χ} {θ} {η}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → TY G (rpush b (rpush a rnil)) η → Pr G Ax (.imp (.conj (SubR a b ψ χ) (SubR a b θ η)) (SubR a b (capR a b ψ θ) (capR a b χ η)))
  n51 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (capR a b ψ χ) (capR a b χ ψ))
  n52 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (EqR a b (capR a b (capR a b ψ χ) θ) (capR a b ψ (capR a b χ θ)))
  n54 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (EqR a b ψ χ) (.iff (SubR a b ψ θ) (SubR a b χ θ)))
  n55 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (EqR a b ψ χ) (.iff (SubR a b θ ψ) (SubR a b θ χ)))
  n551 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (EqR a b ψ χ) (EqR a b (cupR a b ψ θ) (cupR a b χ θ)))
  n57 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (cupR a b ψ χ) (cupR a b χ ψ))
  n58 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.conj (SubR a b ψ (cupR a b ψ χ)) (SubR a b χ (cupR a b ψ χ)))
  n59 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.iff (.conj (SubR a b ψ θ) (SubR a b χ θ)) (SubR a b (cupR a b ψ χ) θ))
  n6 : ∀ {ψ} {χ} {x} {y}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → G x = some a → G y = some b → Pr G Ax (.iff (rat2 x y (inR a b (cupR a b ψ χ))) (.all (cl (A2 a b)) (upF (A2 a b) (rat2 x y) ψ χ)))
  n61 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (SubR a b ψ χ) (SubR a b ψ (cupR a b χ θ)))
  n632 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.imp (EqR a b ψ χ) (EqR a b ψ (capR a b ψ χ)))
  n633 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (SubR a b ψ χ) (EqR a b (cupR a b ψ θ) (cupR a b (capR a b ψ χ) θ)))
  n64 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (.disj (SubR a b ψ θ) (SubR a b χ θ)) (SubR a b (capR a b ψ χ) θ))
  n65 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (.disj (SubR a b ψ χ) (SubR a b ψ θ)) (SubR a b ψ (cupR a b χ θ)))
  n66 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.imp (SubR a b ψ χ) (SubR a b (cupR a b ψ θ) (cupR a b χ θ)))
  n68 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (EqR a b (cupR a b (capR a b ψ χ) (capR a b ψ θ)) (capR a b ψ (cupR a b χ θ)))
  n69 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (EqR a b (capR a b (cupR a b ψ χ) (cupR a b ψ θ)) (cupR a b ψ (capR a b χ θ)))
  n7 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (EqR a b (cupR a b (cupR a b ψ χ) θ) (cupR a b ψ (cupR a b χ θ)))
  n72 : ∀ {ψ} {χ} {θ} {η}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → TY G (rpush b (rpush a rnil)) η → Pr G Ax (.imp (.conj (SubR a b ψ θ) (SubR a b χ η)) (SubR a b (cupR a b ψ χ) (cupR a b θ η)))
  n73 : ∀ {ψ} {χ} {θ} {η}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → TY G (rpush b (rpush a rnil)) η → Pr G Ax (.imp (.conj (EqR a b ψ θ) (EqR a b χ η)) (EqR a b (cupR a b ψ χ) (cupR a b θ η)))
  n74 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.iff (.conj (SubR a b (capR a b ψ χ) θ) (SubR a b (capR a b ψ θ) χ)) (EqR a b (capR a b ψ χ) (capR a b ψ θ)))
  n81 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.iff (SubR a b ψ χ) (SubR a b (negR a b χ) (negR a b ψ)))
  n811 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (.iff (SubR a b ψ (negR a b χ)) (SubR a b χ (negR a b ψ)))
  n82 : ∀ {ψ} {χ} {θ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → TY G (rpush b (rpush a rnil)) θ → Pr G Ax (.iff (SubR a b (capR a b ψ χ) θ) (SubR a b (difR a b ψ θ) (negR a b χ)))
  n84 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (negR a b (capR a b ψ χ)) (cupR a b (negR a b ψ) (negR a b χ)))
  n85 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (capR a b ψ χ) (negR a b (cupR a b (negR a b ψ) (negR a b χ))))
  n86 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (negR a b (capR a b (negR a b ψ) (negR a b χ))) (cupR a b ψ χ))
  n87 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (capR a b (negR a b ψ) (negR a b χ)) (negR a b (cupR a b ψ χ)))
  n88 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (allN (A2 a b) (inR a b (cupR a b ψ (negR a b ψ))))
  n89 : ∀ {ψ}, TY G (rpush b (rpush a rnil)) ψ → Pr G Ax (allN (A2 a b) (.neg (inR a b (difR a b ψ ψ))))
  n9 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (difR a b (cupR a b ψ χ) χ) (difR a b ψ χ))
  n91 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (cupR a b ψ χ) (cupR a b ψ (difR a b χ ψ)))
  n93 : ∀ {ψ} {χ}, TY G (rpush b (rpush a rnil)) ψ → TY G (rpush b (rpush a rnil)) χ → Pr G Ax (EqR a b (difR a b ψ χ) (difR a b ψ (capR a b ψ χ)))
  n94 : ∀ {f}, TY G (rpush (cl (A2 a b)) rnil) f → Pr G Ax (.iff (.all (cl (A2 a b)) (fV (A2 a b) f)) (.all (cl (A2 a b)) (fNegV (A2 a b) f)))
  n95 : ∀ {f}, TY G (rpush (cl (A2 a b)) rnil) f → Pr G Ax (.iff (.ex (cl (A2 a b)) (fV (A2 a b) f)) (.ex (cl (A2 a b)) (fNegV (A2 a b) f)))
theorem star23_free_of (bo : BoolAt G Ax (A2 a b)) (ri : RedAt G Ax (A1 (cl (A2 a b))) (isCls (A2 a b))) : Star23Free G Ax a b :=
  have q : PredicativeA (A2 a b) := pa2 pa pb
  have th : Three G Ax (A2 a b) := three_2 rich cc pa pb
  {
  n1 := fun hψ hχ => p23_1 pa pb hψ hχ
  n2 := fun hψ hχ => p23_2 rich cc pa pb mm hψ hχ (red_cap rich cc q bo hψ hχ)
  n3 := fun hψ hχ => p23_3 rich cc pa pb mm hψ hχ (red_cup rich cc q bo hψ hχ)
  n31 := fun hψ => p23_31 rich cc pa pb mm hψ (red_neg rich cc q bo hψ)
  n32 := fun hψ hχ => p23_32 rich cc pa pb hψ hχ (red_neg rich cc q bo hχ) (red_cap rich cc q bo hψ (ty_neg q hχ))
  n33 := fun hψ hχ => p23_33 rich cc pa pb hψ hχ (red_cap rich cc q bo hψ hχ)
  n34 := fun hψ hχ => p23_34 rich cc pa pb hψ hχ (red_cup rich cc q bo hψ hχ)
  n35 := fun hψ => p23_35 rich cc pa pb hψ (red_neg rich cc q bo hψ)
  n351 := fun hψ => s22_351 rich cc q hψ bo th mm
  n36 := fun hψ hχ => p23_36 rich cc pa pb hψ hχ (red_cap rich cc q bo hψ hχ) ri
  n37 := fun hψ hχ => p23_37 rich cc pa pb hψ hχ (red_cup rich cc q bo hψ hχ) ri
  n38 := fun hψ => p23_38 rich cc pa pb hψ (red_neg rich cc q bo hψ) ri
  n4 := fun hψ hχ => p23_4 rich cc pa pb hψ hχ
  n42 := fun hψ => p23_42 rich pa pb hψ
  n43 := fun hψ hχ => p23_43 rich cc pa pb hψ hχ (red_cap rich cc q bo hψ hχ)
  n44 := fun hψ hχ hθ => p23_44 rich cc pa pb hψ hχ hθ
  n441 := fun hψ hχ hx hy => p23_441 cc pa pb hψ hχ hx hy
  n45 := fun hψ hχ hθ => p23_45 rich cc pa pb hψ hχ hθ (red_cap rich cc q bo hχ hθ)
  n46 := fun hψ hχ hx hy => p23_46 cc pa pb hψ hχ hx hy
  n47 := fun hψ hχ hθ => p23_47 rich cc pa pb hψ hχ hθ (red_cap rich cc q bo hψ hχ)
  n48 := fun hψ hχ hθ => p23_48 rich cc pa pb hψ hχ hθ (red_cap rich cc q bo hψ hθ) (red_cap rich cc q bo hχ hθ)
  n481 := fun hψ hχ hθ => s22_481 rich cc q hψ hχ hθ bo th mm
  n49 := fun hψ hχ hθ hη => p23_49 rich cc pa pb hψ hχ hθ hη (red_cap rich cc q bo hψ hθ) (red_cap rich cc q bo hχ hη)
  n51 := fun hψ hχ => p23_51 rich cc pa pb mm hψ hχ (red_cap rich cc q bo hψ hχ) (red_cap rich cc q bo hχ hψ)
  n52 := fun hψ hχ hθ => p23_52 rich cc pa pb mm hψ hχ hθ (red_cap rich cc q bo hψ hχ) (red_cap rich cc q bo hχ hθ) (red_cap rich cc q bo (ty_cap q hψ hχ) hθ) (red_cap rich cc q bo hψ (ty_cap q hχ hθ))
  n54 := fun hψ hχ hθ => s22_54 rich cc q hψ hχ hθ mm
  n55 := fun hψ hχ hθ => s22_55 rich cc q hψ hχ hθ mm
  n551 := fun hψ hχ hθ => s22_551 rich cc q hψ hχ hθ mm bo th
  n57 := fun hψ hχ => p23_57 rich cc pa pb mm hψ hχ (red_cup rich cc q bo hψ hχ) (red_cup rich cc q bo hχ hψ)
  n58 := fun hψ hχ => p23_58 rich cc pa pb hψ hχ (red_cup rich cc q bo hψ hχ)
  n59 := fun hψ hχ hθ => p23_59 rich cc pa pb hψ hχ hθ (red_cup rich cc q bo hψ hχ)
  n6 := fun hψ hχ hx hy => p23_6 rich cc pa pb hψ hχ hx hy (red_cup rich cc q bo hψ hχ)
  n61 := fun hψ hχ hθ => p23_61 rich cc pa pb hψ hχ hθ (red_cup rich cc q bo hχ hθ)
  n632 := fun hψ hχ => s22_632 rich cc q hψ hχ mm bo th
  n633 := fun hψ hχ hθ => s22_633 rich cc q hψ hχ hθ mm bo th
  n64 := fun hψ hχ hθ => p23_64 rich cc pa pb mm hψ hχ hθ (red_cap rich cc q bo hψ hχ) (red_cap rich cc q bo hχ hψ)
  n65 := fun hψ hχ hθ => p23_65 rich cc pa pb mm hψ hχ hθ (red_cup rich cc q bo hχ hθ) (red_cup rich cc q bo hθ hχ)
  n66 := fun hψ hχ hθ => p23_66 rich cc pa pb hψ hχ hθ (red_cup rich cc q bo hψ hθ) (red_cup rich cc q bo hχ hθ)
  n68 := fun hψ hχ hθ => p23_68 rich cc pa pb mm hψ hχ hθ (red_cap rich cc q bo hψ hχ) (red_cap rich cc q bo hψ hθ) (red_cup rich cc q bo hχ hθ) (red_cup rich cc q bo (ty_cap q hψ hχ) (ty_cap q hψ hθ)) (red_cap rich cc q bo hψ (ty_cup q hχ hθ))
  n69 := fun hψ hχ hθ => p23_69 rich cc pa pb mm hψ hχ hθ (red_cup rich cc q bo hψ hχ) (red_cup rich cc q bo hψ hθ) (red_cap rich cc q bo hχ hθ) (red_cap rich cc q bo (ty_cup q hψ hχ) (ty_cup q hψ hθ)) (red_cup rich cc q bo hψ (ty_cap q hχ hθ))
  n7 := fun hψ hχ hθ => p23_7 rich cc pa pb mm hψ hχ hθ (red_cup rich cc q bo hψ hχ) (red_cup rich cc q bo hχ hθ) (red_cup rich cc q bo (ty_cup q hψ hχ) hθ) (red_cup rich cc q bo hψ (ty_cup q hχ hθ))
  n72 := fun hψ hχ hθ hη => p23_72 rich cc pa pb hψ hχ hθ hη (red_cup rich cc q bo hψ hχ) (red_cup rich cc q bo hθ hη)
  n73 := fun hψ hχ hθ hη => s22_73 rich cc q hψ hχ hθ hη mm bo th
  n74 := fun hψ hχ hθ => p23_74 rich cc pa pb mm hψ hχ hθ (red_cap rich cc q bo hψ hχ) (red_cap rich cc q bo hψ hθ)
  n81 := fun hψ hχ => p23_81 rich cc pa pb hψ hχ (red_neg rich cc q bo hψ) (red_neg rich cc q bo hχ)
  n811 := fun hψ hχ => s22_811 rich cc q hψ hχ bo th
  n82 := fun hψ hχ hθ => p23_82 rich cc pa pb hψ hχ hθ (red_cap rich cc q bo hψ hχ) (red_neg rich cc q bo hθ) (red_cap rich cc q bo hψ (ty_neg q hθ)) (red_neg rich cc q bo hχ)
  n84 := fun hψ hχ => p23_84 rich cc pa pb mm hψ hχ (red_cap rich cc q bo hψ hχ) (red_neg rich cc q bo hψ) (red_neg rich cc q bo hχ) (red_neg rich cc q bo (ty_cap q hψ hχ)) (red_cup rich cc q bo (ty_neg q hψ) (ty_neg q hχ))
  n85 := fun hψ hχ => p23_85 rich cc pa pb mm hψ hχ (red_cap rich cc q bo hψ hχ) (red_neg rich cc q bo hψ) (red_neg rich cc q bo hχ) (red_neg rich cc q bo (ty_cap q hψ hχ)) (red_cup rich cc q bo (ty_neg q hψ) (ty_neg q hχ)) (red_neg rich cc q bo (ty_cup q (ty_neg q hψ) (ty_neg q hχ)))
  n86 := fun hψ hχ => p23_86 rich cc pa pb mm hψ hχ (red_cup rich cc q bo hψ hχ) (red_neg rich cc q bo hψ) (red_neg rich cc q bo hχ) (red_cap rich cc q bo (ty_neg q hψ) (ty_neg q hχ)) (red_neg rich cc q bo (ty_cap q (ty_neg q hψ) (ty_neg q hχ)))
  n87 := fun hψ hχ => p23_87 rich cc pa pb mm hψ hχ (red_cup rich cc q bo hψ hχ) (red_neg rich cc q bo hψ) (red_neg rich cc q bo hχ) (red_cap rich cc q bo (ty_neg q hψ) (ty_neg q hχ)) (red_neg rich cc q bo (ty_cap q (ty_neg q hψ) (ty_neg q hχ))) (red_neg rich cc q bo (ty_cup q hψ hχ))
  n88 := fun hψ => p23_88 rich cc pa pb hψ (red_neg rich cc q bo hψ) (red_cup rich cc q bo hψ (ty_neg q hψ))
  n89 := fun hψ => p23_89 rich cc pa pb hψ (red_neg rich cc q bo hψ) (red_cap rich cc q bo hψ (ty_neg q hψ))
  n9 := fun hψ hχ => p23_9 rich cc pa pb mm hψ hχ (red_neg rich cc q bo hχ) (red_cup rich cc q bo hψ hχ) (red_cap rich cc q bo (ty_cup q hψ hχ) (ty_neg q hχ)) (red_cap rich cc q bo hψ (ty_neg q hχ))
  n91 := fun hψ hχ => p23_91 rich cc pa pb mm hψ hχ (red_cup rich cc q bo hψ hχ) (red_neg rich cc q bo hψ) (red_cap rich cc q bo hχ (ty_neg q hψ)) (red_cup rich cc q bo hψ (ty_dif q hχ hψ))
  n93 := fun hψ hχ => p23_93 rich cc pa pb mm hψ hχ (red_cap rich cc q bo hψ hχ) (red_neg rich cc q bo hχ) (red_cap rich cc q bo hψ (ty_neg q hχ)) (red_neg rich cc q bo (ty_cap q hψ hχ)) (red_cap rich cc q bo hψ (ty_neg q (ty_cap q hψ hχ)))
  n94 := fun hf => p23_94 rich cc pa pb mm hf (fun _ hg => red_neg rich cc q bo (q_lett hg)) (fun _ hg => red_neg rich cc q bo (ty_neg q (q_lett hg)))
  n95 := fun hf => p23_95 rich cc pa pb mm hf (fun _ hg => red_neg rich cc q bo (q_lett hg)) (fun _ hg => red_neg rich cc q bo (ty_neg q (q_lett hg))) }
end Of
section Hist
variable (hG : WFC G) (rich : Rich G) {a b : RTy} (pa : Predicative a) (pb : Predicative b)
include hG rich pa pb
/-- **∗23 from ∗12·1 and ∗12·11**, for expressions, with any comprehension or none. ∗12·1 is used for functions of a
    relation only: in ∗13·101 for relations (`Leib`), and at "(∃φ) . R = x̂ŷφ!(x,y)" for ∗23·36·37·38. -/
theorem star23 {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) (k2 : 2 ∈ ks) : Star23 G (Hist G c .expressions ks) a b :=
  have e := env22_2 hG rich pa pb (c := c) k k2
  star23_of rich (hist_closed hG _ _ _) pa pb e.2.1 (fun h => e.2.2.1 _ h) e.2.2.2
/-- **∗23 from ∗12·11 and strict comprehension**, without ∗12·1. -/
theorem star23_binary {ks : List Nat} (k2 : 2 ∈ ks) : Star23 G (Hist G .strict .expressions ks) a b :=
  have e := premisses_2_strict hG rich pa pb (ks := ks) k2
  have cc := hist_closed (G := G) hG .strict .expressions ks
  star23_of rich cc pa pb e.2.2 (fun h => e.1 _ h) (red_isCls rich cc (pa2 pa pb) (bool_strict (pa1 (cl_pred (pa2 pa pb)))))
/-- **58 of the 72 from strict comprehension alone** (ks = [] is allowed), for any R, S, T. -/
theorem star23_strict {r : RedMode} {ks : List Nat} : Star23Free G (Hist G .strict r ks) a b :=
  have cc := hist_closed (G := G) hG .strict r ks
  star23_free_of rich cc pa pb (leib_of_mem rich cc (pa2 pa pb) (mem_strict_2 hG rich pa pb)) (bool_strict (pa2 pa pb))
    (red_isCls rich cc (pa2 pa pb) (bool_strict (pa1 (cl_pred (pa2 pa pb)))))
end Hist

/-! ## 4. The other 14 need ∗12·11 -/

/-- Each of ∗23·39·391·392·41·5·56·62·621·63·631·8·83·831·92, at the relation of a function ψ (and at R, R for R, S, or
    at R, ∸R in ·831), gives ∗12·11 at ψ back. -/
theorem star23_need (rich : Rich G) (cc : Closed Predicative G Ax) {a b : RTy} (pa : Predicative a) (pb : Predicative b) (mm : Leib G Ax (A2 a b)) (bo : BoolAt G Ax (A2 a b))
    {ψ : RF} (h : TY G (rpush b (rpush a rnil)) ψ) :
    let N : RF → Prop := fun u => Pr G Ax u → RedAt G Ax (A2 a b) ψ
    N (EqR a b (capR a b ψ ψ) (.conj ψ ψ)) ∧ N (EqR a b (cupR a b ψ ψ) (.disj ψ ψ)) ∧ N (EqR a b (negR a b ψ) (.neg ψ)) ∧
    N (.iff (.conj (SubR a b ψ ψ) (SubR a b ψ ψ)) (EqR a b ψ ψ)) ∧ N (EqR a b (capR a b ψ ψ) ψ) ∧ N (EqR a b (cupR a b ψ ψ) ψ) ∧
    N (.iff (SubR a b ψ ψ) (EqR a b (cupR a b ψ ψ) ψ)) ∧ N (.iff (SubR a b ψ ψ) (EqR a b (capR a b ψ ψ) ψ)) ∧
    N (EqR a b (cupR a b ψ (capR a b ψ ψ)) ψ) ∧ N (EqR a b (capR a b ψ (cupR a b ψ ψ)) ψ) ∧ N (EqR a b (negR a b (negR a b ψ)) ψ) ∧
    N (.iff (EqR a b ψ ψ) (EqR a b (negR a b ψ) (negR a b ψ))) ∧ N (.iff (EqR a b ψ (negR a b (negR a b ψ))) (EqR a b (negR a b ψ) (negR a b ψ))) ∧
    N (.imp (SubR a b ψ ψ) (EqR a b ψ (cupR a b ψ (difR a b ψ ψ)))) := by
  have q := pa2 pa pb
  have h : TY G (pushN (A2 a b) rnil) ψ := h
  exact ⟨need_22_39 rich cc q h, need_22_391 rich cc q h, need_22_392 rich cc q h bo, need_22_41 rich cc q h, fun d => (red_of_eq rich cc q (ty_cap q h h) h d).2,
    need_22_56 rich cc q h, need_22_62 rich cc q h, need_22_621 rich cc q h, need_22_63 rich cc q h h, need_22_631 rich cc q h h, need_22_8 rich cc q h,
    need_22_83 rich cc q h mm bo, need_22_831 rich cc q h mm bo, need_22_92 rich cc q h⟩
/-- **And they fail without it.** R is x̂ŷ y!(x,y) for a function name y of order 2 or more, of two individuals. Whatever the comprehension,
    and with ∗12·1 if it is wanted, none of the 14 is derivable at R. -/
theorem star23_not_free (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} (l : ∀ i ∈ ks, i ≤ 1) {y n : Nat} (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) :
    let ψ : RF := .atom (app (app (free y) (bound 1)) (bound 0))
    let N : RF → Prop := fun u => ¬ HTrace G (Hist G c r ks) u
    N (EqR .ind .ind (capR .ind .ind ψ ψ) (.conj ψ ψ)) ∧ N (EqR .ind .ind (cupR .ind .ind ψ ψ) (.disj ψ ψ)) ∧ N (EqR .ind .ind (negR .ind .ind ψ) (.neg ψ)) ∧
    N (.iff (.conj (SubR .ind .ind ψ ψ) (SubR .ind .ind ψ ψ)) (EqR .ind .ind ψ ψ)) ∧ N (EqR .ind .ind (capR .ind .ind ψ ψ) ψ) ∧ N (EqR .ind .ind (cupR .ind .ind ψ ψ) ψ) ∧
    N (.iff (SubR .ind .ind ψ ψ) (EqR .ind .ind (cupR .ind .ind ψ ψ) ψ)) ∧ N (.iff (SubR .ind .ind ψ ψ) (EqR .ind .ind (capR .ind .ind ψ ψ) ψ)) ∧
    N (EqR .ind .ind (cupR .ind .ind ψ (capR .ind .ind ψ ψ)) ψ) ∧ N (EqR .ind .ind (capR .ind .ind ψ (cupR .ind .ind ψ ψ)) ψ) ∧ N (EqR .ind .ind (negR .ind .ind (negR .ind .ind ψ)) ψ) ∧
    N (.iff (EqR .ind .ind ψ ψ) (EqR .ind .ind (negR .ind .ind ψ) (negR .ind .ind ψ))) ∧ N (.iff (EqR .ind .ind ψ (negR .ind .ind (negR .ind .ind ψ))) (EqR .ind .ind (negR .ind .ind ψ) (negR .ind .ind ψ))) ∧
    N (.imp (SubR .ind .ind ψ ψ) (EqR .ind .ind ψ (cupR .ind .ind ψ (difR .ind .ind ψ ψ)))) := by
  intro ψ N
  have up : ∀ {u}, HTrace G (Hist G c r ks) u → Pr G (Hist G .order r ks) u := fun d => qtrace_predicative.mpr <| d.mono fun w h => by
    rcases h with h | h
    · cases c with
      | off => exact h.elim
      | strict => exact .ax (.inl (hmat_order h))
      | order => exact .ax (.inl h)
    · exact .ax (.inr h)
  have cc := hist_closed (G := G) hG .order r ks
  have q : PredicativeA (A2 .ind .ind) := pa2 trivial trivial
  have mm : Leib G (Hist G .order r ks) (A2 .ind .ind) :=
    (leib_of_mem rich (hist_closed hG _ _ _) q (mem_strict_2 (a := .ind) (b := .ind) hG rich trivial trivial (r := r) (ks := ks))).mono fun w h => .ax (h.imp hmat_order id)
  have no : ¬ RedAt G (Hist G .order r ks) (A2 .ind .ind) ψ := fun d => arity_survives (k := 1) hG rich l hy hn ((red_lett (A2 .ind .ind) y).mp d)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := star23_need rich cc (a := .ind) (b := .ind) trivial trivial mm (bool_order q) (ψ := ψ) ⟨_, .ap (.ap (.var hy) (.idx rfl)) (.idx rfl)⟩
  exact ⟨fun d => no (h1 (up d)), fun d => no (h2 (up d)), fun d => no (h3 (up d)), fun d => no (h4 (up d)), fun d => no (h5 (up d)), fun d => no (h6 (up d)), fun d => no (h7 (up d)),
    fun d => no (h8 (up d)), fun d => no (h9 (up d)), fun d => no (h10 (up d)), fun d => no (h11 (up d)), fun d => no (h12 (up d)), fun d => no (h13 (up d)), fun d => no (h14 (up d))⟩

/-! ## 5. ∗12·11 alone, without comprehension -/

/-- As `Tagged`, but the only functions of one argument are those true of everything. -/
noncomputable def Dull : Str := ⟨TObj, tagApp, tagTrue, fun a d => match a with
  | .pred (.cons b .nil) n => d = ⟨.pred (.cons b .nil) n, (false, fun _ => True)⟩
  | a => ∃ v, d = ⟨a, v⟩, ⟨.ind, true⟩⟩
theorem dull_app : Dull.app = tagApp := rfl
theorem dull_tagged {a : RTy} {d : TObj} (h : Dull.S a d) : ∃ v, d = ⟨a, v⟩ := by
  unfold Dull at h; dsimp only at h
  split at h
  · exact ⟨_, h⟩
  · exact h
/-- ∗12·11 at every expression holds in it. -/
theorem dull_binary : ∀ u, Hist G .off .expressions [2] u → Dull.Valid G u := by
  rintro u (h | ⟨k, m, h⟩)
  · exact h.elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m; subst m
    cases h with
    | @mk as p l pr t b =>
      match as, l with
      | .cons a (.cons b .nil), _ =>
        intro σ _ ρ
        let g : TA (.cons a (.cons b .nil)) := fun v w => Dull.tru σ p (scons ⟨b, w⟩ (scons ⟨a, v⟩ ρ))
        refine (tru_compN σ ρ).mpr ⟨⟨cl (A2 a b), (false, g)⟩, ⟨(false, g), rfl⟩, ?_⟩
        intro v hv w hw
        obtain ⟨v, rfl⟩ := dull_tagged hv; obtain ⟨w, rfl⟩ := dull_tagged hw
        show Dull.tru σ p _ ↔ Dull.tr (Dull.app (Dull.app _ _) _)
        rw [dull_app, show tagApp ⟨cl (A2 a b), (false, g)⟩ ⟨a, v⟩ = ⟨.pred (.cons b .nil) _, (false, g v)⟩ from tagApp_eq (r := .cons b .nil) false g v,
          show tagApp ⟨.pred (.cons b .nil) _, (false, g v)⟩ ⟨b, w⟩ = ⟨.pred .nil _, (false, g v w)⟩ from tagApp_eq (r := .nil) false (g v) w]
        exact .rfl
/-- **∗12·11 with neither comprehension nor ∗12·1 does not give ∗23·41**: with too few functions of relations, R = S does not
    give R ⋐ S. So the use of ∗12·1 (or of comprehension) in ∗13·101 for relations is no idle one. -/
theorem binary_not_enough {f g n : Nat} (hf : G f = some (two .ind .ind n)) (hg : G g = some (two .ind .ind n)) (ne : f ≠ g) :
    let R (z : Nat) : RF := .atom (app (app (free z) (bound 1)) (bound 0))
    ¬ HTrace G (Hist G .off .expressions [2]) (.iff (.conj (SubR .ind .ind (R f) (R g)) (SubR .ind .ind (R g) (R f))) (EqR .ind .ind (R f) (R g))) := by
  intro R d
  have v := s_sound (M := Dull) dull_binary (qtrace_predicative.mpr d)
  let em : TA (A2 .ind .ind) := fun _ _ => False
  let fu : TA (A2 .ind .ind) := fun _ _ => True
  have ap : ∀ (m : Nat) (t : TA (A2 .ind .ind)) (x y : Bool), Dull.app (Dull.app ⟨two .ind .ind m, (false, t)⟩ ⟨.ind, x⟩) ⟨.ind, y⟩ = ⟨.pred .nil m, (false, t x y)⟩ := fun m t x y => by
    rw [dull_app, show tagApp ⟨two .ind .ind m, (false, t)⟩ ⟨.ind, x⟩ = ⟨.pred (.cons .ind .nil) m, (false, (t : Bool → Bool → Prop) x)⟩ from tagApp_eq (a := .ind) (r := .cons .ind .nil) false t x]
    exact tagApp_eq (a := .ind) (r := .nil) false _ y
  have base : ∃ σ : Nat → TObj, Dull.Mod G σ := by
    have i : ∀ a, ∃ d, Dull.S a d := fun a => by
      match a with
      | .ind => exact ⟨_, td_default _, rfl⟩
      | .pred .nil _ => exact ⟨_, td_default _, rfl⟩
      | .pred (.cons _ .nil) _ => exact ⟨_, rfl⟩
      | .pred (.cons _ (.cons _ _)) _ => exact ⟨_, td_default _, rfl⟩
    refine ⟨fun i' => match G i' with | some a => (i a).choose | none => ⟨.ind, true⟩, fun j a e => ?_⟩
    simp only [e]; exact (i a).choose_spec
  obtain ⟨σ₀, m0⟩ := base
  have m := mod_update (mod_update m0 hf (v := (⟨two .ind .ind n, (false, em)⟩ : TObj)) ⟨_, rfl⟩) hg (v := (⟨two .ind .ind n, (false, fu)⟩ : TObj)) ⟨_, rfl⟩
  obtain ⟨σ, m, sf, sg⟩ : ∃ σ : Nat → TObj, Dull.Mod G σ ∧ σ f = ⟨two .ind .ind n, (false, em)⟩ ∧ σ g = ⟨two .ind .ind n, (false, fu)⟩ := ⟨_, m, by simp [ne], by simp⟩
  let ρ : Nat → TObj := fun _ => ⟨.ind, true⟩
  -- each relation has a predicative function
  have pr : ∀ (z : Nat) (t : TA (A2 .ind .ind)), σ z = ⟨two .ind .ind n, (false, t)⟩ → ∃ h, Dull.S (cl (A2 .ind .ind)) h ∧ Dull.agS (A2 .ind .ind) (Dull.tru σ (R z)) h ρ := fun z t e => by
    refine ⟨⟨two .ind .ind 1, (false, t)⟩, ⟨_, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    show Dull.tr (Dull.app (Dull.app (σ z) ⟨.ind, x⟩) ⟨.ind, y⟩) ↔ Dull.tr (Dull.app (Dull.app _ ⟨.ind, x⟩) ⟨.ind, y⟩)
    rw [e]; exact iff_of_eq ((congrArg Dull.tr (ap n t x y)).trans (congrArg Dull.tr (ap 1 t x y)).symm)
  obtain ⟨hF, s1, e1⟩ := pr f em sf
  obtain ⟨hH, s2, e2⟩ := pr g fu sg
  have l : Dull.Ls (A2 .ind .ind) [⟨.ind, true⟩, ⟨.ind, true⟩] := ⟨⟨true, rfl⟩, ⟨true, rfl⟩, trivial⟩
  have same : Dull.same (cl (A2 .ind .ind)) hF hH := fun φ sφ _ => by
    obtain ⟨w, hw⟩ := dull_tagged s2
    have sφ : φ = ⟨one (cl (A2 .ind .ind)) _, (false, fun _ => True)⟩ := sφ
    rw [sφ, hw]
    rw [dull_app, tagApp_eq (r := .nil) false (fun _ => True) w]; exact trivial
  have eq : Dull.tru σ (EqR .ind .ind (R f) (R g)) ρ := by
    show Dull.tru σ (Eq0 (A2 .ind .ind) (R f) (R g)) ρ
    rw [← cel_eqC]
    exact (cel_true _ _ _).mpr ((sem_eqC (A2 .ind .ind) σ ρ _ _).mpr ⟨hF, s1, e1, hH, s2, e2, same⟩)
  have both := (tru_conj _ _ _ _).mp (((tru_iff _ _ _ _).mp (v σ m ρ)).mpr eq)
  have sub : Dull.allS (A2 .ind .ind) (Dull.tru σ (.imp (inC (A2 .ind .ind) (R g)) (inC (A2 .ind .ind) (R f)))) ρ :=
    (tru_allN (M := Dull) (σ := σ) (p := .imp (inC (A2 .ind .ind) (R g)) (inC (A2 .ind .ind) (R f))) (A2 .ind .ind) ρ).mp both.2
  have sub := (allS_list (A2 .ind .ind) ρ).mp sub _ l
  have sub := (tru_imp _ _ _ _).mp sub ((in_iff l ⟨hH, s2, e2⟩).mpr (by
    show Dull.tr (Dull.app (Dull.app (σ g) ⟨.ind, true⟩) ⟨.ind, true⟩)
    rw [sg]; exact (congrArg Dull.tr (ap n fu true true)).mpr trivial))
  have no : Dull.tr (Dull.app (Dull.app (σ f) ⟨.ind, true⟩) ⟨.ind, true⟩) := (in_iff l ⟨hF, s1, e1⟩).mp sub
  rw [sf] at no; exact (congrArg Dull.tr (ap n em true true)).mp no
end M3

#print axioms M3.red_isCls
#print axioms M3.red_congr
#print axioms M3.red_of_neg
#print axioms M3.s22_351
#print axioms M3.s22_481
#print axioms M3.need_22_39
#print axioms M3.need_22_391
#print axioms M3.need_22_392
#print axioms M3.need_22_41
#print axioms M3.bool_order
#print axioms M3.star23_of
#print axioms M3.star23_free_of
#print axioms M3.star23
#print axioms M3.star23_binary
#print axioms M3.star23_strict
#print axioms M3.star23_need
#print axioms M3.star23_not_free
#print axioms M3.dull_app
#print axioms M3.dull_tagged
#print axioms M3.dull_binary
#print axioms M3.binary_not_enough
