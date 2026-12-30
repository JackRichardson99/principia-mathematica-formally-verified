import Research.M3.Star22
/-
CC-142 (continued) · The rest of ∗22: the printed demonstrations of ∗22·54 to ·95, and ∗22·71.
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

Conventions are those of `Star22`: α, β, γ, δ are ẑ(ψz), ẑ(χz), ẑ(θz), ẑ(ηz), the real variable x is
bound, `as` is any list of arguments, so that every theorem is also the demonstration of the
analogue in ∗23. `p22_N` follows what is printed for ∗22·N; ∗12·1 is named at each function where it
is used (`RedAt`).

PM cite less and less here. After ∗22·52 they often leave out ∗22·33·34·35 and ∗20·43, after ∗22·63 all
but the proposition of ∗1 to ∗5 (pp. 221, 222–223). `lines` is that process in their words: "p, q, r
are replaced by x ∈ α, x ∈ β, x ∈ γ; then ∗10·11 is applied, and such further propositions of ∗10 as
may be required, together with ∗22·33·34·35".

What is new against `Star22`: one class put for another beside ⊂ (∗20·18, or ∗20·43, §2), and a class as
apparent variable (∗22·6 ·94 ·95, §7), read by ∗20·07.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. The process described on p. 223 -/

section Kit
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as)
include rich cc pa
omit rich cc pa in
/-- Lines asserted for all x. -/
abbrev Facts (G : RCtx) (Ax : RF → Prop) (as : Args) (ps : List RF) : Prop := ∀ p ∈ ps, QTyped Predicative G (pushN as rnil) p ∧ QTrace Predicative G Ax (allN as p)
omit rich cc pa in
theorem f0 : Facts G Ax as [] := fun _ h => by cases h
omit rich cc pa in
theorem fc {p : RF} {ps : List RF} (a : TY G (pushN as rnil) p ∧ Pr G Ax (allN as p)) (b : Facts G Ax as ps) : Facts G Ax as (p :: ps) := fun r m => by
  cases m with
  | head => exact a
  | tail _ m => exact b r m
/-- From lines asserted for all x, what follows from them by ∗1 to ∗5, for all x [∗10·11·27]. -/
theorem lines : ∀ {ps : List RF} {q : RF}, Facts G Ax as ps → TY G (pushN as rnil) q → (∀ v, (∀ p ∈ ps, pv v p) → pv v q) → Pr G Ax (allN as q)
  | [], _, _, hq, h => necN rich pa hq fun v => h v (by simp)
  | p :: ps, q, hp, hq, h => by
    have a := hp p (.head _)
    have b := lines (ps := ps) (q := .imp p q) (fun r m => hp r (.tail _ m)) ⟨a.1, hq⟩ fun v k => (pv_imp v p q).mpr fun x => h v (by
      intro r m
      cases m with
      | head => exact x
      | tail _ m => exact k r m)
    exact .mp a.2 (.mp b (kN rich cc pa a.1 hq))
variable {ps : List RF} (hs : Facts G Ax as ps) {p q r : RF}
  (hp : TY G (pushN as rnil) p) (hq : TY G (pushN as rnil) q) (hr : TY G (pushN as rnil) r)
include hs hp hq
/-- The same with a hypothesis under (x) [∗10·11·27]. -/
theorem lines_imp (h : ∀ v, (∀ p ∈ ps, pv v p) → pv v p → pv v q) : Pr G Ax (.imp (allN as p) (allN as q)) :=
  .mp (lines rich cc pa (q := .imp p q) hs ⟨hp, hq⟩ fun v k => (pv_imp v p q).mpr (h v k)) (kN rich cc pa hp hq)
/-- The same for an equivalence [∗10·11·271]. -/
theorem lines_iff (h : ∀ v, (∀ p ∈ ps, pv v p) → (pv v p ↔ pv v q)) : Pr G Ax (.iff (allN as p) (allN as q)) :=
  n10_271 rich cc pa hp hq (lines rich cc pa (q := .iff p q) hs ⟨⟨hp, hq⟩, hq, hp⟩ fun v k => (pv_iff v p q).mpr (h v k))
include hr
/-- With two hypotheses. -/
theorem lines_two (h : ∀ v, (∀ p ∈ ps, pv v p) → pv v p → pv v q → pv v r) : Pr G Ax (.imp (.conj (allN as p) (allN as q)) (allN as r)) := by
  have o1 : OK G (allN as p) := allN_q pa hp
  have o2 : OK G (allN as q) := allN_q pa hq
  have o3 : OK G (allN as r) := allN_q pa hr
  have o4 : OK G (allN as (.imp q r)) := allN_q pa (p := .imp q r) ⟨hq, hr⟩
  have k1 := lines_imp rich cc pa hs hp (q := .imp q r) ⟨hq, hr⟩ fun v k x => (pv_imp v q r).mpr (h v k x)
  exact line [k1, kN (Ax := Ax) rich cc pa hq hr]
end Kit
/-- ∗10·411: φx ≡ₓ χx . ψx ≡ₓ θx .⊃: φx ∨ ψx .≡ₓ. χx ∨ θx. -/
theorem n10_411 (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {p q r s : RF}
    (hp : TY G (pushN as rnil) p) (hq : TY G (pushN as rnil) q) (hr : TY G (pushN as rnil) r) (hs : TY G (pushN as rnil) s) :
    Pr G Ax (.imp (.conj (Coex as p q) (Coex as r s)) (Coex as (.disj p r) (.disj q s))) :=
  under2 rich cc pa (p := .iff p q) (q := .iff r s) (r := .iff (.disj p r) (.disj q s)) ⟨⟨hp, hq⟩, hq, hp⟩ ⟨⟨hr, hs⟩, hs, hr⟩ ⟨⟨⟨hp, hr⟩, hq, hs⟩, ⟨hq, hs⟩, hp, hr⟩ fun v => by
    rw [pv_iff, pv_iff, pv_iff, pv_disj, pv_disj]; exact fun h k => or_congr h k

/-- Tautologies of ∗1 to ∗5 at given lines. -/
macro "tauto5" : tactic => `(tactic| (intro v; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, pv_imp, pv_iff, pv_conj, pv_disj, pv_neg]; grind))
macro "ty" : tactic => `(tactic| repeat' first | assumption | refine ⟨?_, ?_⟩)

/-! ## 2. One class for another beside ⊂: ∗20·18 -/

/-- "φ!x .⊃ₓ. x ∈ γ" and "x ∈ γ .⊃ₓ. φ!x", φ the loose variable. "α ⊂ γ" is f{α} for the first and "γ ⊂ α"
    for the second, when α has the whole for its scope: x ∈ φ!ẑ is φ!x by ∗20·02. -/
abbrev subL (as : Args) (θ : RF) : RF := allN as (.imp (cv as) (lN as (inC as θ)))
abbrev subR (as : Args) (θ : RF) : RF := allN as (.imp (lN as (inC as θ)) (cv as))
theorem open_subL (as : Args) (g : Nat) (θ : RF) : rat g (subL as θ) = allN as (.imp (lett as g) (inC as θ)) := by
  show rapply _ (allN as _) = _
  rw [apply_allN]
  show allN as (.imp (rapply _ (cv as)) (rapply _ (lN as (inC as θ)))) = _
  rw [open_cv, open_lN]
theorem open_subR (as : Args) (g : Nat) (θ : RF) : rat g (subR as θ) = allN as (.imp (inC as θ) (lett as g)) := by
  show rapply _ (allN as _) = _
  rw [apply_allN]
  show allN as (.imp (rapply _ (lN as (inC as θ))) (rapply _ (cv as))) = _
  rw [open_cv, open_lN]

section Rest
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) (three : Three G Ax as) (mm : Leib G Ax as) {ψ χ θ η : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ) (hθ : TY G (pushN as rnil) θ) (hη : TY G (pushN as rnil) η)
/-- ∗22·33, ·34, ·35 as lines. -/
theorem f_cap (pa : PredicativeA as) (three : Three G Ax as) (h : TY G (pushN as rnil) ψ) (k : TY G (pushN as rnil) χ) (r : RedAt G Ax as (capM as ψ χ)) :
    TY G (pushN as rnil) (.iff (inC as (capM as ψ χ)) (.conj (inC as ψ) (inC as χ))) ∧ Pr G Ax (allN as (.iff (inC as (capM as ψ χ)) (.conj (inC as ψ) (inC as χ)))) :=
  have t := ty_cap (G := G) pa h k; have n := in_typed pa t
  ⟨⟨⟨n, t⟩, t, n⟩, p22_33 pa three h k r⟩
theorem f_cup (pa : PredicativeA as) (three : Three G Ax as) (h : TY G (pushN as rnil) ψ) (k : TY G (pushN as rnil) χ) (r : RedAt G Ax as (cupM as ψ χ)) :
    TY G (pushN as rnil) (.iff (inC as (cupM as ψ χ)) (.disj (inC as ψ) (inC as χ))) ∧ Pr G Ax (allN as (.iff (inC as (cupM as ψ χ)) (.disj (inC as ψ) (inC as χ)))) :=
  have t := ty_cup (G := G) pa h k; have n := in_typed pa t
  ⟨⟨⟨n, t⟩, t, n⟩, p22_34 pa three h k r⟩
theorem f_neg (pa : PredicativeA as) (three : Three G Ax as) (h : TY G (pushN as rnil) ψ) (r : RedAt G Ax as (negM as ψ)) :
    TY G (pushN as rnil) (.iff (inC as (negM as ψ)) (.neg (inC as ψ))) ∧ Pr G Ax (allN as (.iff (inC as (negM as ψ)) (.neg (inC as ψ)))) :=
  have t := ty_neg (G := G) pa h; have n := in_typed pa t
  ⟨⟨⟨n, t⟩, t, n⟩, p22_35 pa three h r⟩
theorem f_in (pa : PredicativeA as) (three : Three G Ax as) (h : TY G (pushN as rnil) ψ) (r : RedAt G Ax as ψ) :
    TY G (pushN as rnil) (.iff (inC as ψ) ψ) ∧ Pr G Ax (allN as (.iff (inC as ψ) ψ)) :=
  have n := in_typed pa h
  ⟨⟨⟨n, h⟩, h, n⟩, three h r⟩
theorem ty_dif (pa : PredicativeA as) (h : TY G (pushN as rnil) ψ) (k : TY G (pushN as rnil) χ) : TY G (pushN as rnil) (difM as ψ χ) := ty_cap pa h (ty_neg pa k)
include rich cc pa
section
include three hψ hθ
/-- [α] . α ⊂ γ .≡. α ⊂ γ: **a change of scope**, by ∗12·1 and ∗20·3. PM do not mention it. -/
theorem scope_L (r : RedAt G Ax as ψ) : Pr G Ax (.iff (Cl0 as ψ (subL as θ)) (SubC as ψ θ)) := by
  have i := in_typed pa hψ; have l := in_typed pa hθ
  have tf : TY G (rpush (cl as) rnil) (subL as θ) := allN_q pa (p := .imp _ _) ⟨cv_typed as _, q_lN l _⟩
  have o1 : OK G (Cl0 as ψ (subL as θ)) := q_Cl0 pa hψ tf
  have o2 := ok_sub (G := G) pa hψ hθ
  have k1 : Pr G Ax (.imp (Cl0 as ψ (subL as θ)) (SubC as ψ θ)) := cl_E rich pa o2 hψ tf fun g hg => by
    rw [open_subL]
    have g' := q_lett (G := G) hg
    exact lines_two rich cc pa (fc (f_in pa three hψ r) f0) (p := .iff (lett as g) ψ) (q := .imp (lett as g) (inC as θ)) (r := .imp (inC as ψ) (inC as θ)) (by ty) (by ty) (by ty) (by tauto5)
  have k2 : Pr G Ax (.imp (SubC as ψ θ) (Cl0 as ψ (subL as θ))) := red_some rich cc pa hψ r ⟨o2, o1⟩ fun g hg => by
    have g' := q_lett (G := G) hg
    have k := cl_I (Ax := Ax) pa hψ tf hg
    rw [open_subL] at k
    have e := lines_two rich cc pa (fc (f_in pa three hψ r) f0) (p := .iff (lett as g) ψ) (q := .imp (inC as ψ) (inC as θ)) (r := .imp (lett as g) (inC as θ)) (by ty) (by ty) (by ty) (by tauto5)
    have o3 := ok_same pa g' hψ
    have o4 : OK G (allN as (.imp (lett as g) (inC as θ))) := allN_q pa (p := .imp _ _) ⟨g', l⟩
    exact line [k, e]
  exact line [k1, k2]
/-- The same for γ ⊂ α. -/
theorem scope_R (r : RedAt G Ax as ψ) : Pr G Ax (.iff (Cl0 as ψ (subR as θ)) (SubC as θ ψ)) := by
  have i := in_typed pa hψ; have l := in_typed pa hθ
  have tf : TY G (rpush (cl as) rnil) (subR as θ) := allN_q pa (p := .imp _ _) ⟨q_lN l _, cv_typed as _⟩
  have o1 : OK G (Cl0 as ψ (subR as θ)) := q_Cl0 pa hψ tf
  have o2 := ok_sub (G := G) pa hθ hψ
  have k1 : Pr G Ax (.imp (Cl0 as ψ (subR as θ)) (SubC as θ ψ)) := cl_E rich pa o2 hψ tf fun g hg => by
    rw [open_subR]
    have g' := q_lett (G := G) hg
    exact lines_two rich cc pa (fc (f_in pa three hψ r) f0) (p := .iff (lett as g) ψ) (q := .imp (inC as θ) (lett as g)) (r := .imp (inC as θ) (inC as ψ)) (by ty) (by ty) (by ty) (by tauto5)
  have k2 : Pr G Ax (.imp (SubC as θ ψ) (Cl0 as ψ (subR as θ))) := red_some rich cc pa hψ r ⟨o2, o1⟩ fun g hg => by
    have g' := q_lett (G := G) hg
    have k := cl_I (Ax := Ax) pa hψ tf hg
    rw [open_subR] at k
    have e := lines_two rich cc pa (fc (f_in pa three hψ r) f0) (p := .iff (lett as g) ψ) (q := .imp (inC as θ) (inC as ψ)) (r := .imp (inC as θ) (lett as g)) (by ty) (by ty) (by ty) (by tauto5)
    have o3 := ok_same pa g' hψ
    have o4 : OK G (allN as (.imp (inC as θ) (lett as g))) := allN_q pa (p := .imp _ _) ⟨l, g'⟩
    exact line [k, e]
  exact line [k1, k2]
include mm hχ
/-- **∗22·54** [∗20·18]: α = β .⊃: α ⊂ γ .≡. β ⊂ γ. -/
theorem p22_54 (r : RedAt G Ax as ψ) (s : RedAt G Ax as χ) : Pr G Ax (.imp (Eq0 as ψ χ) (.iff (SubC as ψ θ) (SubC as χ θ))) := by
  have tf : TY G (rpush (cl as) rnil) (subL as θ) := allN_q pa (p := .imp _ _) ⟨cv_typed as _, q_lN (in_typed pa hθ) _⟩
  have o1 : OK G (Cl0 as ψ (subL as θ)) := q_Cl0 pa hψ tf; have o2 : OK G (Cl0 as χ (subL as θ)) := q_Cl0 pa hχ tf
  have o3 := ok_sub (G := G) pa hψ hθ; have o4 := ok_sub (G := G) pa hχ hθ; have o5 := ok_Eq0 pa hψ hχ
  exact line [p20_18 (Ax := Ax) rich cc pa hψ hχ (leib_subs rich cc pa hψ mm) tf, scope_L (Ax := Ax) rich cc pa three hψ hθ r, scope_L (Ax := Ax) rich cc pa three hχ hθ s]
/-- **∗22·55** [∗20·18]: α = β .⊃: γ ⊂ α .≡. γ ⊂ β. -/
theorem p22_55 (r : RedAt G Ax as ψ) (s : RedAt G Ax as χ) : Pr G Ax (.imp (Eq0 as ψ χ) (.iff (SubC as θ ψ) (SubC as θ χ))) := by
  have tf : TY G (rpush (cl as) rnil) (subR as θ) := allN_q pa (p := .imp _ _) ⟨q_lN (in_typed pa hθ) _, cv_typed as _⟩
  have o1 : OK G (Cl0 as ψ (subR as θ)) := q_Cl0 pa hψ tf; have o2 : OK G (Cl0 as χ (subR as θ)) := q_Cl0 pa hχ tf
  have o3 := ok_sub (G := G) pa hθ hψ; have o4 := ok_sub (G := G) pa hθ hχ; have o5 := ok_Eq0 pa hψ hχ
  exact line [p20_18 (Ax := Ax) rich cc pa hψ hχ (leib_subs rich cc pa hψ mm) tf, scope_R (Ax := Ax) rich cc pa three hψ hθ r, scope_R (Ax := Ax) rich cc pa three hχ hθ s]
end
section
include three mm hψ hχ
/-- What PM leave to ∗20·43 when they put one class for an equal one and cite nothing for it: with ∗10·32
    it turns an equation round, … -/
theorem eq_turn (r : RedAt G Ax as ψ) (s : RedAt G Ax as χ) : Pr G Ax (.imp (Eq0 as ψ χ) (Eq0 as χ ψ)) := by
  have i := in_typed pa hψ; have j := in_typed pa hχ
  have o1 := ok_Eq0 pa hψ hχ; have o2 := ok_Eq0 pa hχ hψ; have o3 := ok_same pa i j; have o4 := ok_same pa j i
  exact line [c20_43 (Ax := Ax) rich cc pa three mm hψ hχ r s, sm_symm (Ax := Ax) rich cc pa i j, c20_43 (Ax := Ax) rich cc pa three mm hχ hψ s r]
include hθ
/-- … with ∗10·301 it joins two equations, … -/
theorem eq_join (r : RedAt G Ax as ψ) (s : RedAt G Ax as χ) (s' : RedAt G Ax as θ) : Pr G Ax (.imp (.conj (Eq0 as ψ χ) (Eq0 as χ θ)) (Eq0 as ψ θ)) := by
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ
  have o1 := ok_Eq0 pa hψ hχ; have o2 := ok_Eq0 pa hχ hθ; have o3 := ok_Eq0 pa hψ hθ; have o4 := ok_same pa i j; have o5 := ok_same pa j l; have o6 := ok_same pa i l
  exact line [c20_43 (Ax := Ax) rich cc pa three mm hψ hχ r s, c20_43 (Ax := Ax) rich cc pa three mm hχ hθ s s', sm_trans (Ax := Ax) rich cc pa i j l, c20_43 (Ax := Ax) rich cc pa three mm hψ hθ r s']
/-- … and with ∗10·413 it changes α to β before and after ⊂. No change of scope is needed so. These
    are also ALTERNATIVE proofs of ∗22·54 and ∗22·55. -/
theorem eq_subL (r : RedAt G Ax as ψ) (s : RedAt G Ax as χ) : Pr G Ax (.imp (Eq0 as ψ χ) (.imp (SubC as ψ θ) (SubC as χ θ))) := by
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ
  have o1 := ok_Eq0 pa hψ hχ; have o2 := ok_sub (G := G) pa hψ hθ; have o3 := ok_sub (G := G) pa hχ hθ; have o4 := ok_same pa i j
  exact line [c20_43 (Ax := Ax) rich cc pa three mm hψ hχ r s, lines_two (Ax := Ax) rich cc pa f0 (p := .iff (inC as ψ) (inC as χ)) (q := .imp (inC as ψ) (inC as θ)) (r := .imp (inC as χ) (inC as θ)) (by ty) (by ty) (by ty) (by tauto5)]
theorem eq_subR (r : RedAt G Ax as ψ) (s : RedAt G Ax as χ) : Pr G Ax (.imp (Eq0 as ψ χ) (.imp (SubC as θ ψ) (SubC as θ χ))) := by
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ
  have o1 := ok_Eq0 pa hψ hχ; have o2 := ok_sub (G := G) pa hθ hψ; have o3 := ok_sub (G := G) pa hθ hχ; have o4 := ok_same pa i j
  exact line [c20_43 (Ax := Ax) rich cc pa three mm hψ hχ r s, lines_two (Ax := Ax) rich cc pa f0 (p := .iff (inC as ψ) (inC as χ)) (q := .imp (inC as θ) (inC as ψ)) (r := .imp (inC as θ) (inC as χ)) (by ty) (by ty) (by ty) (by tauto5)]
end

/-! ## 3. ∗22·551 to ·59 -/

include three hψ
section
include mm hχ hθ
/-- **∗22·551** [∗10·411]: α = β .⊃. α ∪ γ = β ∪ γ. -/
theorem p22_551 (r : RedAt G Ax as ψ) (s : RedAt G Ax as χ) (r' : RedAt G Ax as (cupM as ψ θ)) (s' : RedAt G Ax as (cupM as χ θ)) : Pr G Ax (.imp (Eq0 as ψ χ) (Eq0 as (cupM as ψ θ) (cupM as χ θ))) := by
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ
  have t := ty_cup (G := G) pa hψ hθ; have t' := ty_cup (G := G) pa hχ hθ
  have n := in_typed pa t; have n' := in_typed pa t'
  have o1 := ok_Eq0 pa hψ hχ; have o2 := ok_Eq0 pa t t'
  have o3 := ok_same pa i j; have o4 := ok_same pa t t'; have o5 := ok_same pa n n'; have o6 := ok_same pa l l
  have k := lines_imp rich cc pa (fc (f_cup pa three hψ hθ r') (fc (f_cup pa three hχ hθ s') f0)) (p := .iff (.disj (inC as ψ) (inC as θ)) (.disj (inC as χ) (inC as θ))) (q := .iff (inC as (cupM as ψ θ)) (inC as (cupM as χ θ))) (by ty) (by ty) (by tauto5)
  exact line [c20_43 (Ax := Ax) rich cc pa three mm hψ hχ r s, n10_411 (Ax := Ax) rich cc pa i j l l, sm_refl (Ax := Ax) rich pa l, k, c20_43 (Ax := Ax) rich cc pa three mm t t' r' s']
end
section
include mm
/-- **∗22·56** [∗4·25 . ∗10·11]: α ∪ α = α. -/
theorem p22_56 (r : RedAt G Ax as ψ) (s : RedAt G Ax as (cupM as ψ ψ)) : Pr G Ax (Eq0 as (cupM as ψ ψ) ψ) := by
  have t := ty_cup (G := G) pa hψ hψ
  have i := in_typed pa hψ; have n := in_typed pa t
  exact c20_43' rich cc pa three mm t hψ s r (lines rich cc pa (fc (f_cup pa three hψ hψ s) f0) (q := .iff _ _) (by ty) (by tauto5))
include hχ
/-- **∗22·57** [∗4·31 . ∗10·11]: α ∪ β = β ∪ α. -/
theorem p22_57 (r : RedAt G Ax as (cupM as ψ χ)) (s : RedAt G Ax as (cupM as χ ψ)) : Pr G Ax (Eq0 as (cupM as ψ χ) (cupM as χ ψ)) := by
  have t := ty_cup (G := G) pa hψ hχ; have t' := ty_cup (G := G) pa hχ hψ
  have n := in_typed pa t; have n' := in_typed pa t'
  exact c20_43' rich cc pa three mm t t' r s (lines rich cc pa (fc (f_cup pa three hψ hχ r) (fc (f_cup pa three hχ hψ s) f0)) (q := .iff _ _) (by ty) (by tauto5))
end
include hχ
/-- **∗22·58** [∗1·3 . ∗2·2]: α ⊂ α ∪ β . β ⊂ α ∪ β. -/
theorem p22_58 (r : RedAt G Ax as (cupM as ψ χ)) : Pr G Ax (.conj (SubC as ψ (cupM as ψ χ)) (SubC as χ (cupM as ψ χ))) := by
  have t := ty_cup (G := G) pa hψ hχ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have n := in_typed pa t
  have o1 := ok_sub (G := G) pa hψ t; have o2 := ok_sub (G := G) pa hχ t
  have k1 := lines rich cc pa (fc (f_cup pa three hψ hχ r) f0) (q := .imp (inC as ψ) (inC as (cupM as ψ χ))) (by ty) (by tauto5)
  have k2 := lines rich cc pa (fc (f_cup pa three hψ hχ r) f0) (q := .imp (inC as χ) (inC as (cupM as ψ χ))) (by ty) (by tauto5)
  exact line [k1, k2]
/-- The lines of ∗22·59. "Hp" is α ⊂ γ . β ⊂ γ. -/
structure Lines22_59 (G : RCtx) (Ax : RF → Prop) (as : Args) (ψ χ θ : RF) : Prop where
  /-- Hp .≡: x ∈ α .⊃ₓ. x ∈ γ : x ∈ β .⊃ₓ. x ∈ γ [∗22·1] -/
  one : HTrace G Ax (.iff (.conj (SubC as ψ θ) (SubC as χ θ)) (.conj (allN as (.imp (inC as ψ) (inC as θ))) (allN as (.imp (inC as χ) (inC as θ)))))
  /-- ≡: (x) : x ∈ α .⊃. x ∈ γ : x ∈ β .⊃. x ∈ γ [∗10·22] -/
  two : HTrace G Ax (.iff (.conj (SubC as ψ θ) (SubC as χ θ)) (allN as (.conj (.imp (inC as ψ) (inC as θ)) (.imp (inC as χ) (inC as θ)))))
  /-- ≡: (x) : x ∈ α .∨. x ∈ β : ⊃. x ∈ γ [∗4·77 . ∗10·271] -/
  three : HTrace G Ax (.iff (.conj (SubC as ψ θ) (SubC as χ θ)) (allN as (.imp (.disj (inC as ψ) (inC as χ)) (inC as θ))))
  /-- ≡: (x) : x ∈ α ∪ β .⊃. x ∈ γ [∗22·34 . ∗10·413] -/
  prop : HTrace G Ax (.iff (.conj (SubC as ψ θ) (SubC as χ θ)) (SubC as (cupM as ψ χ) θ))
include hθ
/-- **∗22·59**: α ⊂ γ . β ⊂ γ .≡. α ∪ β ⊂ γ. -/
theorem p22_59 (r : RedAt G Ax as (cupM as ψ χ)) : Lines22_59 G Ax as ψ χ θ := by
  have t := ty_cup (G := G) pa hψ hχ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ; have n := in_typed pa t
  have o1 := ok_sub (G := G) pa hψ hθ; have o2 := ok_sub (G := G) pa hχ hθ
  have one : Pr G Ax (.iff (.conj (SubC as ψ θ) (SubC as χ θ)) (.conj (SubC as ψ θ) (SubC as χ θ))) := line []
  have two := iff_syll cc one (iff_comm' cc (n10_22 rich cc pa (p := .imp (inC as ψ) (inC as θ)) (q := .imp (inC as χ) (inC as θ)) ⟨i, l⟩ ⟨j, l⟩))
  have thr := iff_syll cc two (lines_iff rich cc pa f0 (q := .imp (.disj (inC as ψ) (inC as χ)) (inC as θ)) (by ty) (by ty) (by tauto5))
  have prop := iff_syll cc thr (n10_413 rich cc pa t n l l (.mp (p22_34 pa three hψ hχ r) (sm_symm rich cc pa n t)) (sm_refl rich pa l))
  exact ⟨qtrace_predicative.mp one, qtrace_predicative.mp two, qtrace_predicative.mp thr, qtrace_predicative.mp prop⟩

/-! ## 4. ∗22·61 to ·66 -/

/-- **∗22·61** [∗22·44·58]: α ⊂ β .⊃. α ⊂ β ∪ γ. -/
theorem p22_61 (r : RedAt G Ax as (cupM as χ θ)) : Pr G Ax (.imp (SubC as ψ χ) (SubC as ψ (cupM as χ θ))) := by
  have t := ty_cup (G := G) pa hχ hθ
  have o1 := ok_sub (G := G) pa hψ hχ; have o2 := ok_sub (G := G) pa hψ t; have o3 := ok_sub (G := G) pa hχ t; have o4 := ok_sub (G := G) pa hθ t
  exact line [p22_58 (Ax := Ax) rich cc pa three hχ hθ r, p22_44 (Ax := Ax) rich cc pa hψ hχ t]
omit hθ
/-- The lines of ∗22·62; l is α ∪ β, u what it is by ∗22·34, m the class it is equal to. With α ∩ β
    and α they are those of ∗22·621, whose proof "proceeds as in ∗22·62". -/
structure Lines22_62 (G : RCtx) (Ax : RF → Prop) (as : Args) (ψ χ l u m : RF) : Prop where
  /-- x ∈ α .⊃. x ∈ β :≡:. x ∈ α .∨. x ∈ β :≡. x ∈ β [∗4·72] -/
  zero : HTrace G Ax (Coex as (.imp (inC as ψ) (inC as χ)) (.iff u (inC as m)))
  /-- ≡:. x ∈ α ∪ β .≡. x ∈ β [∗22·34] -/
  one : HTrace G Ax (Coex as (.imp (inC as ψ) (inC as χ)) (.iff (inC as l) (inC as m)))
  /-- α ⊂ β .≡: x ∈ α ∪ β .≡ₓ. x ∈ β [∗10·271] -/
  two : HTrace G Ax (.iff (SubC as ψ χ) (Coex as (inC as l) (inC as m)))
  /-- ≡: α ∪ β = β [∗20·43] -/
  prop : HTrace G Ax (.iff (SubC as ψ χ) (Eq0 as l m))
section
include mm
/-- **∗22·62**: α ⊂ β .≡. α ∪ β = β. -/
theorem p22_62 (s : RedAt G Ax as χ) (r : RedAt G Ax as (cupM as ψ χ)) : Lines22_62 G Ax as ψ χ (cupM as ψ χ) (.disj (inC as ψ) (inC as χ)) χ := by
  have t := ty_cup (G := G) pa hψ hχ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have n := in_typed pa t
  have zero := lines (Ax := Ax) rich cc pa f0 (q := .iff (.imp (inC as ψ) (inC as χ)) (.iff (.disj (inC as ψ) (inC as χ)) (inC as χ))) (by ty) (by tauto5)
  have one := lines (Ax := Ax) rich cc pa (fc (f_cup pa three hψ hχ r) (fc ⟨by ty, zero⟩ f0)) (q := .iff (.imp (inC as ψ) (inC as χ)) (.iff (inC as (cupM as ψ χ)) (inC as χ))) (by ty) (by tauto5)
  have two := n10_271 rich cc pa (p := .imp (inC as ψ) (inC as χ)) (q := .iff (inC as (cupM as ψ χ)) (inC as χ)) (by ty) (by ty) one
  have prop := iff_syll cc two (iff_comm' cc (c20_43 rich cc pa three mm t hχ r s))
  exact ⟨qtrace_predicative.mp zero, qtrace_predicative.mp one, qtrace_predicative.mp two, qtrace_predicative.mp prop⟩
/-- **∗22·621** [∗4·71, as ∗22·62]: α ⊂ β .≡. α ∩ β = α. -/
theorem p22_621 (s : RedAt G Ax as ψ) (r : RedAt G Ax as (capM as ψ χ)) : Lines22_62 G Ax as ψ χ (capM as ψ χ) (.conj (inC as ψ) (inC as χ)) ψ := by
  have t := ty_cap (G := G) pa hψ hχ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have n := in_typed pa t
  have zero := lines (Ax := Ax) rich cc pa f0 (q := .iff (.imp (inC as ψ) (inC as χ)) (.iff (.conj (inC as ψ) (inC as χ)) (inC as ψ))) (by ty) (by tauto5)
  have one := lines (Ax := Ax) rich cc pa (fc (f_cap pa three hψ hχ r) (fc ⟨by ty, zero⟩ f0)) (q := .iff (.imp (inC as ψ) (inC as χ)) (.iff (inC as (capM as ψ χ)) (inC as ψ))) (by ty) (by tauto5)
  have two := n10_271 rich cc pa (p := .imp (inC as ψ) (inC as χ)) (q := .iff (inC as (capM as ψ χ)) (inC as ψ)) (by ty) (by ty) one
  have prop := iff_syll cc two (iff_comm' cc (c20_43 rich cc pa three mm t hψ r s))
  exact ⟨qtrace_predicative.mp zero, qtrace_predicative.mp one, qtrace_predicative.mp two, qtrace_predicative.mp prop⟩
/-- **∗22·63** [∗4·44]: α ∪ (α ∩ β) = α. -/
theorem p22_63 (s : RedAt G Ax as ψ) (r : RedAt G Ax as (capM as ψ χ)) (r' : RedAt G Ax as (cupM as ψ (capM as ψ χ))) : Pr G Ax (Eq0 as (cupM as ψ (capM as ψ χ)) ψ) := by
  have t := ty_cap (G := G) pa hψ hχ; have t' := ty_cup (G := G) pa hψ t
  have i := in_typed pa hψ; have n := in_typed pa t'
  exact c20_43' rich cc pa three mm t' hψ r' s (lines rich cc pa (fc (f_cap pa three hψ hχ r) (fc (f_cup pa three hψ t r') f0)) (q := .iff _ _) (by ty) (by tauto5))
/-- **∗22·631** [∗22·58·621]: α ∩ (α ∪ β) = α. -/
theorem p22_631 (s : RedAt G Ax as ψ) (r : RedAt G Ax as (cupM as ψ χ)) (r' : RedAt G Ax as (capM as ψ (cupM as ψ χ))) : Pr G Ax (Eq0 as (capM as ψ (cupM as ψ χ)) ψ) := by
  have t := ty_cup (G := G) pa hψ hχ; have t' := ty_cap (G := G) pa hψ t
  have o1 := ok_sub (G := G) pa hψ t; have o2 := ok_sub (G := G) pa hχ t; have o3 := ok_Eq0 pa t' hψ
  exact line [p22_58 (Ax := Ax) rich cc pa three hψ hχ r, qtrace_predicative.mpr (p22_621 (Ax := Ax) rich cc pa three mm hψ t s r').prop]
/-- **∗22·632** [∗22·42·621]: α = β .⊃. α = α ∩ β. The equation α = β is used, and one turned round, by ∗20·43. -/
theorem p22_632 (s : RedAt G Ax as ψ) (s' : RedAt G Ax as χ) (r : RedAt G Ax as (capM as ψ χ)) : Pr G Ax (.imp (Eq0 as ψ χ) (Eq0 as ψ (capM as ψ χ))) := by
  have t := ty_cap (G := G) pa hψ hχ
  have o1 := ok_sub (G := G) pa hψ hψ; have o2 := ok_sub (G := G) pa hψ hχ; have o3 := ok_Eq0 pa hψ hχ; have o4 := ok_Eq0 pa hψ t; have o5 := ok_Eq0 pa t hψ
  exact line [p22_42 (Ax := Ax) rich pa hψ, eq_subR (Ax := Ax) rich cc pa three mm hψ hχ hψ s s', qtrace_predicative.mpr (p22_621 (Ax := Ax) rich cc pa three mm hψ hχ s r).prop, eq_turn (Ax := Ax) rich cc pa three mm t hψ r s]
include hθ
/-- **∗22·633** [∗22·551·621]: α ⊂ β .⊃. α ∪ γ = (α ∩ β) ∪ γ. One equation is turned round by ∗20·43. -/
theorem p22_633 (s : RedAt G Ax as ψ) (r : RedAt G Ax as (capM as ψ χ)) (r1 : RedAt G Ax as (cupM as ψ θ)) (r2 : RedAt G Ax as (cupM as (capM as ψ χ) θ)) :
    Pr G Ax (.imp (SubC as ψ χ) (Eq0 as (cupM as ψ θ) (cupM as (capM as ψ χ) θ))) := by
  have t := ty_cap (G := G) pa hψ hχ; have t1 := ty_cup (G := G) pa hψ hθ; have t2 := ty_cup (G := G) pa t hθ
  have o1 := ok_sub (G := G) pa hψ hχ; have o2 := ok_Eq0 pa t hψ; have o3 := ok_Eq0 pa hψ t; have o4 := ok_Eq0 pa t1 t2
  exact line [qtrace_predicative.mpr (p22_621 (Ax := Ax) rich cc pa three mm hψ hχ s r).prop, eq_turn (Ax := Ax) rich cc pa three mm t hψ r s, p22_551 (Ax := Ax) rich cc pa three mm hψ t hθ s r r1 r2]
/-- The lines of ∗22·64. -/
structure Lines22_64 (G : RCtx) (Ax : RF → Prop) (as : Args) (ψ χ θ : RF) : Prop where
  /-- α ⊂ γ .⊃. α ∩ β ⊂ γ : β ⊂ γ .⊃. α ∩ β ⊂ γ [∗22·47·51] -/
  one : HTrace G Ax (.conj (.imp (SubC as ψ θ) (SubC as (capM as ψ χ) θ)) (.imp (SubC as χ θ) (SubC as (capM as ψ χ) θ)))
  /-- [(1) . ∗4·77] -/
  prop : HTrace G Ax (.imp (.disj (SubC as ψ θ) (SubC as χ θ)) (SubC as (capM as ψ χ) θ))
/-- **∗22·64**: α ⊂ γ .∨. β ⊂ γ :⊃. α ∩ β ⊂ γ. α ∩ β is put for β ∩ α by ∗20·43. -/
theorem p22_64 (r : RedAt G Ax as (capM as ψ χ)) (s : RedAt G Ax as (capM as χ ψ)) : Lines22_64 G Ax as ψ χ θ := by
  have t := ty_cap (G := G) pa hψ hχ; have t' := ty_cap (G := G) pa hχ hψ
  have o1 := ok_sub (G := G) pa hψ hθ; have o2 := ok_sub (G := G) pa hχ hθ; have o3 := ok_sub (G := G) pa t hθ; have o4 := ok_sub (G := G) pa t' hθ; have o5 := ok_Eq0 pa t' t
  have one : Pr G Ax (.conj (.imp (SubC as ψ θ) (SubC as (capM as ψ χ) θ)) (.imp (SubC as χ θ) (SubC as (capM as ψ χ) θ))) :=
    line [p22_47 (Ax := Ax) rich cc pa three hψ hχ hθ r, p22_47 (Ax := Ax) rich cc pa three hχ hψ hθ s, p22_51 (Ax := Ax) rich cc pa three mm hχ hψ s r, eq_subL (Ax := Ax) rich cc pa three mm t' t hθ s r]
  have prop : Pr G Ax (.imp (.disj (SubC as ψ θ) (SubC as χ θ)) (SubC as (capM as ψ χ) θ)) := line [one]
  exact ⟨qtrace_predicative.mp one, qtrace_predicative.mp prop⟩
/-- **∗22·65** [∗22·61·57 . ∗4·77]: α ⊂ β .∨. α ⊂ γ :⊃. α ⊂ β ∪ γ. β ∪ γ is put for γ ∪ β by ∗20·43. -/
theorem p22_65 (r : RedAt G Ax as (cupM as χ θ)) (s : RedAt G Ax as (cupM as θ χ)) : Pr G Ax (.imp (.disj (SubC as ψ χ) (SubC as ψ θ)) (SubC as ψ (cupM as χ θ))) := by
  have t := ty_cup (G := G) pa hχ hθ; have t' := ty_cup (G := G) pa hθ hχ
  have o1 := ok_sub (G := G) pa hψ hχ; have o2 := ok_sub (G := G) pa hψ hθ; have o3 := ok_sub (G := G) pa hψ t; have o4 := ok_sub (G := G) pa hψ t'; have o5 := ok_Eq0 pa t' t
  exact line [p22_61 (Ax := Ax) rich cc pa three hψ hχ hθ r, p22_61 (Ax := Ax) rich cc pa three hψ hθ hχ s, p22_57 (Ax := Ax) rich cc pa three mm hθ hχ s r, eq_subR (Ax := Ax) rich cc pa three mm t' t hψ s r]
end
include hθ
/-- **∗22·66** [∗2·38]: α ⊂ β .⊃. α ∪ γ ⊂ β ∪ γ. -/
theorem p22_66 (r : RedAt G Ax as (cupM as ψ θ)) (s : RedAt G Ax as (cupM as χ θ)) : Pr G Ax (.imp (SubC as ψ χ) (SubC as (cupM as ψ θ) (cupM as χ θ))) := by
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ
  have n := in_typed pa (ty_cup (G := G) pa hψ hθ); have n' := in_typed pa (ty_cup (G := G) pa hχ hθ)
  exact lines_imp rich cc pa (fc (f_cup pa three hψ hθ r) (fc (f_cup pa three hχ hθ s) f0)) (p := .imp _ _) (q := .imp _ _) (by ty) (by ty) (by tauto5)

/-! ## 5. ∗22·68 to ·74 -/

/-- The lines of ∗22·68, and of ∗22·69, whose proof is "similar": L is x ∈ (α ∩ β) ∪ (α ∩ γ), and the
    others are what it is found to be in turn. -/
structure Lines22_68 (G : RCtx) (Ax : RF → Prop) (as : Args) (l r u1 u2 u3 u4 : RF) : Prop where
  /-- x ∈ {(α ∩ β) ∪ (α ∩ γ)} .≡: x ∈ α ∩ β .∨. x ∈ α ∩ γ [∗22·34] -/
  a : HTrace G Ax (Coex as (inC as l) u1)
  /-- ≡: x ∈ α . x ∈ β .∨. x ∈ α . x ∈ γ [∗22·33] -/
  b : HTrace G Ax (Coex as (inC as l) u2)
  /-- ≡: x ∈ α : x ∈ β .∨. x ∈ γ [∗4·4] -/
  c : HTrace G Ax (Coex as (inC as l) u3)
  /-- ≡: x ∈ α . x ∈ β ∪ γ [∗22·34] -/
  d : HTrace G Ax (Coex as (inC as l) u4)
  /-- ≡: x ∈ α ∩ (β ∪ γ) [∗22·33] -/
  one : HTrace G Ax (Coex as (inC as l) (inC as r))
  /-- [(1) . ∗10·11 . ∗20·43] -/
  prop : HTrace G Ax (Eq0 as l r)
include mm
/-- **∗22·68**: (α ∩ β) ∪ (α ∩ γ) = α ∩ (β ∪ γ). -/
theorem p22_68 (r1 : RedAt G Ax as (capM as ψ χ)) (r2 : RedAt G Ax as (capM as ψ θ)) (r3 : RedAt G Ax as (cupM as χ θ)) (r4 : RedAt G Ax as (cupM as (capM as ψ χ) (capM as ψ θ))) (r5 : RedAt G Ax as (capM as ψ (cupM as χ θ))) :
    Lines22_68 G Ax as (cupM as (capM as ψ χ) (capM as ψ θ)) (capM as ψ (cupM as χ θ)) (.disj (inC as (capM as ψ χ)) (inC as (capM as ψ θ))) (.disj (.conj (inC as ψ) (inC as χ)) (.conj (inC as ψ) (inC as θ)))
      (.conj (inC as ψ) (.disj (inC as χ) (inC as θ))) (.conj (inC as ψ) (inC as (cupM as χ θ))) := by
  have t1 := ty_cap (G := G) pa hψ hχ; have t2 := ty_cap (G := G) pa hψ hθ; have t3 := ty_cup (G := G) pa hχ hθ; have t4 := ty_cup (G := G) pa t1 t2; have t5 := ty_cap (G := G) pa hψ t3
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ; have n1 := in_typed pa t1; have n2 := in_typed pa t2; have n3 := in_typed pa t3; have n4 := in_typed pa t4; have n5 := in_typed pa t5
  have a := (f_cup (Ax := Ax) pa three t1 t2 r4).2
  have b := lines rich cc pa (fc ⟨by ty, a⟩ (fc (f_cap pa three hψ hχ r1) (fc (f_cap pa three hψ hθ r2) f0))) (q := .iff (inC as (cupM as (capM as ψ χ) (capM as ψ θ))) (.disj (.conj (inC as ψ) (inC as χ)) (.conj (inC as ψ) (inC as θ)))) (by ty) (by tauto5)
  have c := lines rich cc pa (fc ⟨by ty, b⟩ f0) (q := .iff (inC as (cupM as (capM as ψ χ) (capM as ψ θ))) (.conj (inC as ψ) (.disj (inC as χ) (inC as θ)))) (by ty) (by tauto5)
  have d := lines rich cc pa (fc ⟨by ty, c⟩ (fc (f_cup pa three hχ hθ r3) f0)) (q := .iff (inC as (cupM as (capM as ψ χ) (capM as ψ θ))) (.conj (inC as ψ) (inC as (cupM as χ θ)))) (by ty) (by tauto5)
  have one := lines rich cc pa (fc ⟨by ty, d⟩ (fc (f_cap pa three hψ t3 r5) f0)) (q := .iff (inC as (cupM as (capM as ψ χ) (capM as ψ θ))) (inC as (capM as ψ (cupM as χ θ)))) (by ty) (by tauto5)
  have prop := c20_43' rich cc pa three mm t4 t5 r4 r5 one
  exact ⟨qtrace_predicative.mp a, qtrace_predicative.mp b, qtrace_predicative.mp c, qtrace_predicative.mp d, qtrace_predicative.mp one, qtrace_predicative.mp prop⟩
/-- **∗22·69** ["Similar proof, by ∗4·41"]: (α ∪ β) ∩ (α ∪ γ) = α ∪ (β ∩ γ). -/
theorem p22_69 (r1 : RedAt G Ax as (cupM as ψ χ)) (r2 : RedAt G Ax as (cupM as ψ θ)) (r3 : RedAt G Ax as (capM as χ θ)) (r4 : RedAt G Ax as (capM as (cupM as ψ χ) (cupM as ψ θ))) (r5 : RedAt G Ax as (cupM as ψ (capM as χ θ))) :
    Lines22_68 G Ax as (capM as (cupM as ψ χ) (cupM as ψ θ)) (cupM as ψ (capM as χ θ)) (.conj (inC as (cupM as ψ χ)) (inC as (cupM as ψ θ))) (.conj (.disj (inC as ψ) (inC as χ)) (.disj (inC as ψ) (inC as θ)))
      (.disj (inC as ψ) (.conj (inC as χ) (inC as θ))) (.disj (inC as ψ) (inC as (capM as χ θ))) := by
  have t1 := ty_cup (G := G) pa hψ hχ; have t2 := ty_cup (G := G) pa hψ hθ; have t3 := ty_cap (G := G) pa hχ hθ; have t4 := ty_cap (G := G) pa t1 t2; have t5 := ty_cup (G := G) pa hψ t3
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ; have n1 := in_typed pa t1; have n2 := in_typed pa t2; have n3 := in_typed pa t3; have n4 := in_typed pa t4; have n5 := in_typed pa t5
  have a := (f_cap (Ax := Ax) pa three t1 t2 r4).2
  have b := lines rich cc pa (fc ⟨by ty, a⟩ (fc (f_cup pa three hψ hχ r1) (fc (f_cup pa three hψ hθ r2) f0))) (q := .iff (inC as (capM as (cupM as ψ χ) (cupM as ψ θ))) (.conj (.disj (inC as ψ) (inC as χ)) (.disj (inC as ψ) (inC as θ)))) (by ty) (by tauto5)
  have c := lines rich cc pa (fc ⟨by ty, b⟩ f0) (q := .iff (inC as (capM as (cupM as ψ χ) (cupM as ψ θ))) (.disj (inC as ψ) (.conj (inC as χ) (inC as θ)))) (by ty) (by tauto5)
  have d := lines rich cc pa (fc ⟨by ty, c⟩ (fc (f_cap pa three hχ hθ r3) f0)) (q := .iff (inC as (capM as (cupM as ψ χ) (cupM as ψ θ))) (.disj (inC as ψ) (inC as (capM as χ θ)))) (by ty) (by tauto5)
  have one := lines rich cc pa (fc ⟨by ty, d⟩ (fc (f_cup pa three hψ t3 r5) f0)) (q := .iff (inC as (capM as (cupM as ψ χ) (cupM as ψ θ))) (inC as (cupM as ψ (capM as χ θ)))) (by ty) (by tauto5)
  have prop := c20_43' rich cc pa three mm t4 t5 r4 r5 one
  exact ⟨qtrace_predicative.mp a, qtrace_predicative.mp b, qtrace_predicative.mp c, qtrace_predicative.mp d, qtrace_predicative.mp one, qtrace_predicative.mp prop⟩
/-- **∗22·7** [∗4·33]: (α ∪ β) ∪ γ = α ∪ (β ∪ γ). -/
theorem p22_7 (r1 : RedAt G Ax as (cupM as ψ χ)) (r2 : RedAt G Ax as (cupM as χ θ)) (r3 : RedAt G Ax as (cupM as (cupM as ψ χ) θ)) (r4 : RedAt G Ax as (cupM as ψ (cupM as χ θ))) :
    Pr G Ax (Eq0 as (cupM as (cupM as ψ χ) θ) (cupM as ψ (cupM as χ θ))) := by
  have t1 := ty_cup (G := G) pa hψ hχ; have t2 := ty_cup (G := G) pa hχ hθ; have t3 := ty_cup (G := G) pa t1 hθ; have t4 := ty_cup (G := G) pa hψ t2
  have n3 := in_typed pa t3; have n4 := in_typed pa t4
  exact c20_43' rich cc pa three mm t3 t4 r3 r4 (lines rich cc pa (fc (f_cup pa three hψ hχ r1) (fc (f_cup pa three hχ hθ r2) (fc (f_cup pa three t1 hθ r3) (fc (f_cup pa three hψ t2 r4) f0)))) (q := .iff _ _) (by ty) (by tauto5))
section
include hη
omit mm in
/-- **∗22·72** [∗3·48]: α ⊂ γ . β ⊂ δ .⊃. α ∪ β ⊂ γ ∪ δ. -/
theorem p22_72 (r : RedAt G Ax as (cupM as ψ χ)) (s : RedAt G Ax as (cupM as θ η)) : Pr G Ax (.imp (.conj (SubC as ψ θ) (SubC as χ η)) (SubC as (cupM as ψ χ) (cupM as θ η))) := by
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ; have m := in_typed pa hη
  have n := in_typed pa (ty_cup (G := G) pa hψ hχ); have n' := in_typed pa (ty_cup (G := G) pa hθ hη)
  exact lines_two rich cc pa (fc (f_cup pa three hψ hχ r) (fc (f_cup pa three hθ hη s) f0)) (p := .imp _ _) (q := .imp _ _) (r := .imp _ _) (by ty) (by ty) (by ty) (by tauto5)
/-- **∗22·73** [∗10·411]: α = γ . β = δ .⊃. α ∪ β = γ ∪ δ. -/
theorem p22_73 (r1 : RedAt G Ax as ψ) (r2 : RedAt G Ax as χ) (r3 : RedAt G Ax as θ) (r4 : RedAt G Ax as η) (r : RedAt G Ax as (cupM as ψ χ)) (s : RedAt G Ax as (cupM as θ η)) :
    Pr G Ax (.imp (.conj (Eq0 as ψ θ) (Eq0 as χ η)) (Eq0 as (cupM as ψ χ) (cupM as θ η))) := by
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ; have m := in_typed pa hη
  have t := ty_cup (G := G) pa hψ hχ; have t' := ty_cup (G := G) pa hθ hη
  have n := in_typed pa t; have n' := in_typed pa t'
  have o1 := ok_Eq0 pa hψ hθ; have o2 := ok_Eq0 pa hχ hη; have o3 := ok_Eq0 pa t t'
  have o4 := ok_same pa i l; have o5 := ok_same pa j m; have o6 := ok_same pa t t'; have o7 := ok_same pa n n'
  have k := lines_imp rich cc pa (fc (f_cup pa three hψ hχ r) (fc (f_cup pa three hθ hη s) f0)) (p := .iff (.disj (inC as ψ) (inC as χ)) (.disj (inC as θ) (inC as η))) (q := .iff (inC as (cupM as ψ χ)) (inC as (cupM as θ η))) (by ty) (by ty) (by tauto5)
  exact line [c20_43 (Ax := Ax) rich cc pa three mm hψ hθ r1 r3, c20_43 (Ax := Ax) rich cc pa three mm hχ hη r2 r4, n10_411 (Ax := Ax) rich cc pa i l j m, k, c20_43 (Ax := Ax) rich cc pa three mm t t' r s]
end
/-- The lines of ∗22·74. -/
structure Lines22_74 (G : RCtx) (Ax : RF → Prop) (as : Args) (ψ χ θ : RF) : Prop where
  /-- α ∩ β ⊂ γ .≡. α ∩ β ⊂ α . α ∩ β ⊂ γ [∗22·43 . ∗4·73] -/
  zero : HTrace G Ax (.iff (SubC as (capM as ψ χ) θ) (.conj (SubC as (capM as ψ χ) ψ) (SubC as (capM as ψ χ) θ)))
  /-- ≡. α ∩ β ⊂ α ∩ γ [∗22·45] -/
  one : HTrace G Ax (.iff (SubC as (capM as ψ χ) θ) (SubC as (capM as ψ χ) (capM as ψ θ)))
  /-- α ∩ γ ⊂ β .≡. α ∩ γ ⊂ α ∩ β [(1), γ and β exchanged] -/
  two : HTrace G Ax (.iff (SubC as (capM as ψ θ) χ) (SubC as (capM as ψ θ) (capM as ψ χ)))
  /-- α ∩ β ⊂ γ . α ∩ γ ⊂ β .≡. α ∩ β ⊂ α ∩ γ . α ∩ γ ⊂ α ∩ β [(1) . (2) . ∗4·38] -/
  three : HTrace G Ax (.iff (.conj (SubC as (capM as ψ χ) θ) (SubC as (capM as ψ θ) χ)) (.conj (SubC as (capM as ψ χ) (capM as ψ θ)) (SubC as (capM as ψ θ) (capM as ψ χ))))
  /-- ≡. α ∩ β = α ∩ γ [∗22·41] -/
  prop : HTrace G Ax (.iff (.conj (SubC as (capM as ψ χ) θ) (SubC as (capM as ψ θ) χ)) (Eq0 as (capM as ψ χ) (capM as ψ θ)))
/-- **∗22·74**: α ∩ β ⊂ γ . α ∩ γ ⊂ β .≡. α ∩ β = α ∩ γ. -/
theorem p22_74 (r : RedAt G Ax as (capM as ψ χ)) (s : RedAt G Ax as (capM as ψ θ)) : Lines22_74 G Ax as ψ χ θ := by
  have t := ty_cap (G := G) pa hψ hχ; have t' := ty_cap (G := G) pa hψ hθ
  have o1 := ok_sub (G := G) pa t hθ; have o2 := ok_sub (G := G) pa t hψ; have o3 := ok_sub (G := G) pa t t'
  have o4 := ok_sub (G := G) pa t' hχ; have o5 := ok_sub (G := G) pa t' hψ; have o6 := ok_sub (G := G) pa t' t; have o7 := ok_Eq0 pa t t'
  have zero : Pr G Ax (.iff (SubC as (capM as ψ χ) θ) (.conj (SubC as (capM as ψ χ) ψ) (SubC as (capM as ψ χ) θ))) := line [p22_43 (Ax := Ax) rich cc pa three hψ hχ r]
  have one := iff_syll cc zero (qtrace_predicative.mpr (p22_45 (Ax := Ax) rich cc pa three t hψ hθ s).prop)
  have two : Pr G Ax (.iff (SubC as (capM as ψ θ) χ) (SubC as (capM as ψ θ) (capM as ψ χ))) := line [p22_43 (Ax := Ax) rich cc pa three hψ hθ s, qtrace_predicative.mpr (p22_45 (Ax := Ax) rich cc pa three t' hψ hχ r).prop]
  have thr : Pr G Ax (.iff (.conj (SubC as (capM as ψ χ) θ) (SubC as (capM as ψ θ) χ)) (.conj (SubC as (capM as ψ χ) (capM as ψ θ)) (SubC as (capM as ψ θ) (capM as ψ χ)))) := line [one, two]
  have prop := iff_syll cc thr (p22_41 rich cc pa three mm t t' r s)
  exact ⟨qtrace_predicative.mp zero, qtrace_predicative.mp one, qtrace_predicative.mp two, qtrace_predicative.mp thr, qtrace_predicative.mp prop⟩
omit hθ

/-! ## 6. ∗22·8 to ·93 -/

omit hχ in
/-- **∗22·8** [∗4·13]: − (− α) = α. -/
theorem p22_8 (s : RedAt G Ax as ψ) (r : RedAt G Ax as (negM as ψ)) (r' : RedAt G Ax as (negM as (negM as ψ))) : Pr G Ax (Eq0 as (negM as (negM as ψ)) ψ) := by
  have t := ty_neg (G := G) pa hψ; have t' := ty_neg (G := G) pa t
  have i := in_typed pa hψ; have n := in_typed pa t'
  exact c20_43' rich cc pa three mm t' hψ r' s (lines rich cc pa (fc (f_neg pa three hψ r) (fc (f_neg pa three t r') f0)) (q := .iff _ _) (by ty) (by tauto5))
omit mm in
/-- **∗22·81** [∗4·1]: α ⊂ β .≡. − β ⊂ − α. -/
theorem p22_81 (r : RedAt G Ax as (negM as ψ)) (s : RedAt G Ax as (negM as χ)) : Pr G Ax (.iff (SubC as ψ χ) (SubC as (negM as χ) (negM as ψ))) := by
  have i := in_typed pa hψ; have j := in_typed pa hχ
  have n := in_typed pa (ty_neg (G := G) pa hψ); have n' := in_typed pa (ty_neg (G := G) pa hχ)
  exact lines_iff rich cc pa (fc (f_neg pa three hψ r) (fc (f_neg pa three hχ s) f0)) (p := .imp _ _) (q := .imp _ _) (by ty) (by ty) (by tauto5)
/-- **∗22·811** [∗4·1 . ∗22·8]: α ⊂ − β .≡. β ⊂ − α. ∗4·1 is ∗22·81 at α, − β; β is put for
    − (− β) by ∗20·43. -/
theorem p22_811 (s : RedAt G Ax as χ) (r1 : RedAt G Ax as (negM as ψ)) (r2 : RedAt G Ax as (negM as χ)) (r3 : RedAt G Ax as (negM as (negM as χ))) : Pr G Ax (.iff (SubC as ψ (negM as χ)) (SubC as χ (negM as ψ))) := by
  have t1 := ty_neg (G := G) pa hψ; have t2 := ty_neg (G := G) pa hχ; have t3 := ty_neg (G := G) pa t2
  have o1 := ok_sub (G := G) pa hψ t2; have o2 := ok_sub (G := G) pa hχ t1; have o3 := ok_sub (G := G) pa t3 t1; have o4 := ok_Eq0 pa t3 hχ; have o5 := ok_Eq0 pa hχ t3
  exact line [p22_81 (Ax := Ax) rich cc pa three hψ t2 r1 r3, p22_8 (Ax := Ax) rich cc pa three mm hχ s r2 r3, eq_turn (Ax := Ax) rich cc pa three mm t3 hχ r3 s,
    eq_subL (Ax := Ax) rich cc pa three mm t3 hχ t1 r3 s, eq_subL (Ax := Ax) rich cc pa three mm hχ t3 t1 s r3]
omit mm in
include hθ in
/-- **∗22·82** [∗4·14]: α ∩ β ⊂ γ .≡. α − γ ⊂ − β. -/
theorem p22_82 (r1 : RedAt G Ax as (capM as ψ χ)) (r2 : RedAt G Ax as (negM as θ)) (r3 : RedAt G Ax as (difM as ψ θ)) (r4 : RedAt G Ax as (negM as χ)) : Pr G Ax (.iff (SubC as (capM as ψ χ) θ) (SubC as (difM as ψ θ) (negM as χ))) := by
  have t2 := ty_neg (G := G) pa hθ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ
  have n1 := in_typed pa (ty_cap (G := G) pa hψ hχ); have n2 := in_typed pa t2; have n3 := in_typed pa (ty_dif (G := G) pa hψ hθ); have n4 := in_typed pa (ty_neg (G := G) pa hχ)
  exact lines_iff rich cc pa (fc (f_cap pa three hψ hχ r1) (fc (f_neg pa three hθ r2) (fc (f_cap pa three hψ t2 r3) (fc (f_neg pa three hχ r4) f0)))) (p := .imp _ _) (q := .imp _ _) (by ty) (by ty) (by tauto5)
/-- **∗22·83** [∗4·11]: α = β .≡. − α = − β. -/
theorem p22_83 (r1 : RedAt G Ax as ψ) (r2 : RedAt G Ax as χ) (r3 : RedAt G Ax as (negM as ψ)) (r4 : RedAt G Ax as (negM as χ)) : Pr G Ax (.iff (Eq0 as ψ χ) (Eq0 as (negM as ψ) (negM as χ))) := by
  have t := ty_neg (G := G) pa hψ; have t' := ty_neg (G := G) pa hχ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have n := in_typed pa t; have n' := in_typed pa t'
  exact iff_syll cc (c20_43 rich cc pa three mm hψ hχ r1 r2) (iff_syll cc (lines_iff rich cc pa (fc (f_neg pa three hψ r3) (fc (f_neg pa three hχ r4) f0)) (p := .iff _ _) (q := .iff _ _) (by ty) (by ty) (by tauto5)) (iff_comm' cc (c20_43 rich cc pa three mm t t' r3 r4)))
/-- **∗22·831** [∗4·12]: α = − β .≡. β = − α. -/
theorem p22_831 (r1 : RedAt G Ax as ψ) (r2 : RedAt G Ax as χ) (r3 : RedAt G Ax as (negM as ψ)) (r4 : RedAt G Ax as (negM as χ)) : Pr G Ax (.iff (Eq0 as ψ (negM as χ)) (Eq0 as χ (negM as ψ))) := by
  have t := ty_neg (G := G) pa hψ; have t' := ty_neg (G := G) pa hχ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have n := in_typed pa t; have n' := in_typed pa t'
  exact iff_syll cc (c20_43 rich cc pa three mm hψ t' r1 r4) (iff_syll cc (lines_iff rich cc pa (fc (f_neg pa three hψ r3) (fc (f_neg pa three hχ r4) f0)) (p := .iff _ _) (q := .iff _ _) (by ty) (by ty) (by tauto5)) (iff_comm' cc (c20_43 rich cc pa three mm hχ t r2 r3)))
/-- **∗22·84** [∗4·51], with ∪ for the ∨ that is printed: − (α ∩ β) = − α ∪ − β. -/
theorem p22_84 (r1 : RedAt G Ax as (capM as ψ χ)) (r2 : RedAt G Ax as (negM as ψ)) (r3 : RedAt G Ax as (negM as χ)) (r4 : RedAt G Ax as (negM as (capM as ψ χ))) (r5 : RedAt G Ax as (cupM as (negM as ψ) (negM as χ))) :
    Pr G Ax (Eq0 as (negM as (capM as ψ χ)) (cupM as (negM as ψ) (negM as χ))) := by
  have t1 := ty_cap (G := G) pa hψ hχ; have t2 := ty_neg (G := G) pa hψ; have t3 := ty_neg (G := G) pa hχ; have t4 := ty_neg (G := G) pa t1; have t5 := ty_cup (G := G) pa t2 t3
  have n4 := in_typed pa t4; have n5 := in_typed pa t5
  exact c20_43' rich cc pa three mm t4 t5 r4 r5 (lines rich cc pa (fc (f_cap pa three hψ hχ r1) (fc (f_neg pa three hψ r2) (fc (f_neg pa three hχ r3) (fc (f_neg pa three t1 r4) (fc (f_cup pa three t2 t3 r5) f0))))) (q := .iff _ _) (by ty) (by tauto5))
/-- **∗22·85** [∗22·84·831], with ∪ for ∨: α ∩ β = − (− α ∪ − β). One equation is turned round by ∗20·43. -/
theorem p22_85 (r1 : RedAt G Ax as (capM as ψ χ)) (r2 : RedAt G Ax as (negM as ψ)) (r3 : RedAt G Ax as (negM as χ)) (r4 : RedAt G Ax as (negM as (capM as ψ χ))) (r5 : RedAt G Ax as (cupM as (negM as ψ) (negM as χ)))
    (r6 : RedAt G Ax as (negM as (cupM as (negM as ψ) (negM as χ)))) : Pr G Ax (Eq0 as (capM as ψ χ) (negM as (cupM as (negM as ψ) (negM as χ)))) := by
  have t1 := ty_cap (G := G) pa hψ hχ; have t2 := ty_neg (G := G) pa hψ; have t3 := ty_neg (G := G) pa hχ; have t4 := ty_neg (G := G) pa t1; have t5 := ty_cup (G := G) pa t2 t3; have t6 := ty_neg (G := G) pa t5
  have o1 := ok_Eq0 pa t4 t5; have o2 := ok_Eq0 pa t5 t4; have o3 := ok_Eq0 pa t1 t6
  exact line [p22_84 (Ax := Ax) rich cc pa three mm hψ hχ r1 r2 r3 r4 r5, eq_turn (Ax := Ax) rich cc pa three mm t4 t5 r4 r5, p22_831 (Ax := Ax) rich cc pa three mm t5 t1 r5 r1 r6 r4]
/-- **∗22·86** [∗4·57]: − (− α ∩ − β) = α ∪ β. -/
theorem p22_86 (r1 : RedAt G Ax as (cupM as ψ χ)) (r2 : RedAt G Ax as (negM as ψ)) (r3 : RedAt G Ax as (negM as χ)) (r4 : RedAt G Ax as (capM as (negM as ψ) (negM as χ))) (r5 : RedAt G Ax as (negM as (capM as (negM as ψ) (negM as χ)))) :
    Pr G Ax (Eq0 as (negM as (capM as (negM as ψ) (negM as χ))) (cupM as ψ χ)) := by
  have t1 := ty_cup (G := G) pa hψ hχ; have t2 := ty_neg (G := G) pa hψ; have t3 := ty_neg (G := G) pa hχ; have t4 := ty_cap (G := G) pa t2 t3; have t5 := ty_neg (G := G) pa t4
  have n1 := in_typed pa t1; have n5 := in_typed pa t5
  exact c20_43' rich cc pa three mm t5 t1 r5 r1 (lines rich cc pa (fc (f_cup pa three hψ hχ r1) (fc (f_neg pa three hψ r2) (fc (f_neg pa three hχ r3) (fc (f_cap pa three t2 t3 r4) (fc (f_neg pa three t4 r5) f0))))) (q := .iff _ _) (by ty) (by tauto5))
/-- **∗22·87** [∗22·86·831]: − α ∩ − β = − (α ∪ β). One equation is turned round by ∗20·43. -/
theorem p22_87 (r1 : RedAt G Ax as (cupM as ψ χ)) (r2 : RedAt G Ax as (negM as ψ)) (r3 : RedAt G Ax as (negM as χ)) (r4 : RedAt G Ax as (capM as (negM as ψ) (negM as χ))) (r5 : RedAt G Ax as (negM as (capM as (negM as ψ) (negM as χ))))
    (r6 : RedAt G Ax as (negM as (cupM as ψ χ))) : Pr G Ax (Eq0 as (capM as (negM as ψ) (negM as χ)) (negM as (cupM as ψ χ))) := by
  have t1 := ty_cup (G := G) pa hψ hχ; have t2 := ty_neg (G := G) pa hψ; have t3 := ty_neg (G := G) pa hχ; have t4 := ty_cap (G := G) pa t2 t3; have t5 := ty_neg (G := G) pa t4; have t6 := ty_neg (G := G) pa t1
  have o1 := ok_Eq0 pa t5 t1; have o2 := ok_Eq0 pa t1 t5; have o3 := ok_Eq0 pa t4 t6
  exact line [p22_86 (Ax := Ax) rich cc pa three mm hψ hχ r1 r2 r3 r4 r5, eq_turn (Ax := Ax) rich cc pa three mm t5 t1 r5 r1, p22_831 (Ax := Ax) rich cc pa three mm t1 t4 r1 r4 r6 r5]
omit hχ mm in
/-- **∗22·88** [∗2·11]: (x) . x ∈ (α ∪ − α). -/
theorem p22_88 (r : RedAt G Ax as (negM as ψ)) (s : RedAt G Ax as (cupM as ψ (negM as ψ))) : Pr G Ax (allN as (inC as (cupM as ψ (negM as ψ)))) := by
  have t := ty_neg (G := G) pa hψ
  exact lines rich cc pa (fc (f_neg pa three hψ r) (fc (f_cup pa three hψ t s) f0)) (in_typed pa (ty_cup (G := G) pa hψ t)) (by tauto5)
omit hχ mm in
/-- **∗22·89** [∗3·24]: (x) . x ∼∈ (α − α). -/
theorem p22_89 (r : RedAt G Ax as (negM as ψ)) (s : RedAt G Ax as (difM as ψ ψ)) : Pr G Ax (allN as (.neg (inC as (difM as ψ ψ)))) := by
  have t := ty_neg (G := G) pa hψ
  exact lines rich cc pa (fc (f_neg pa three hψ r) (fc (f_cap pa three hψ t s) f0)) (q := .neg _) (in_typed pa (ty_dif (G := G) pa hψ hψ)) (by tauto5)
/-- **∗22·9** [∗5·61]: (α ∪ β) − β = α − β. -/
theorem p22_9 (r1 : RedAt G Ax as (negM as χ)) (r2 : RedAt G Ax as (cupM as ψ χ)) (r3 : RedAt G Ax as (difM as (cupM as ψ χ) χ)) (r4 : RedAt G Ax as (difM as ψ χ)) : Pr G Ax (Eq0 as (difM as (cupM as ψ χ) χ) (difM as ψ χ)) := by
  have t1 := ty_neg (G := G) pa hχ; have t2 := ty_cup (G := G) pa hψ hχ; have t3 := ty_dif (G := G) pa t2 hχ; have t4 := ty_dif (G := G) pa hψ hχ
  have n3 := in_typed pa t3; have n4 := in_typed pa t4
  exact c20_43' rich cc pa three mm t3 t4 r3 r4 (lines rich cc pa (fc (f_neg pa three hχ r1) (fc (f_cup pa three hψ hχ r2) (fc (f_cap pa three t2 t1 r3) (fc (f_cap pa three hψ t1 r4) f0)))) (q := .iff _ _) (by ty) (by tauto5))
/-- The lines of ∗22·91. -/
structure Lines22_91 (G : RCtx) (Ax : RF → Prop) (as : Args) (ψ χ : RF) : Prop where
  /-- x ∈ α .∨. x ∈ β :≡: x ∈ α .∨. x ∈ β . x ∼∈ α [∗5·63] -/
  a : HTrace G Ax (Coex as (.disj (inC as ψ) (inC as χ)) (.disj (inC as ψ) (.conj (inC as χ) (.neg (inC as ψ)))))
  /-- x ∈ α ∪ β .≡: x ∈ α .∨. x ∈ (β − α) [∗22·33·34·35] -/
  b : HTrace G Ax (Coex as (inC as (cupM as ψ χ)) (.disj (inC as ψ) (inC as (difM as χ ψ))))
  /-- ≡: x ∈ α ∪ (β − α) [∗22·34] -/
  one : HTrace G Ax (Coex as (inC as (cupM as ψ χ)) (inC as (cupM as ψ (difM as χ ψ))))
  /-- [(1) . ∗10·11 . ∗20·43] -/
  prop : HTrace G Ax (Eq0 as (cupM as ψ χ) (cupM as ψ (difM as χ ψ)))
/-- **∗22·91**: α ∪ β = α ∪ (β − α). -/
theorem p22_91 (r1 : RedAt G Ax as (cupM as ψ χ)) (r2 : RedAt G Ax as (negM as ψ)) (r3 : RedAt G Ax as (difM as χ ψ)) (r4 : RedAt G Ax as (cupM as ψ (difM as χ ψ))) : Lines22_91 G Ax as ψ χ := by
  have t1 := ty_cup (G := G) pa hψ hχ; have t2 := ty_neg (G := G) pa hψ; have t3 := ty_dif (G := G) pa hχ hψ; have t4 := ty_cup (G := G) pa hψ t3
  have i := in_typed pa hψ; have j := in_typed pa hχ; have n1 := in_typed pa t1; have n2 := in_typed pa t2; have n3 := in_typed pa t3; have n4 := in_typed pa t4
  have a := lines (Ax := Ax) rich cc pa f0 (q := .iff (.disj (inC as ψ) (inC as χ)) (.disj (inC as ψ) (.conj (inC as χ) (.neg (inC as ψ))))) (by ty) (by tauto5)
  have b := lines rich cc pa (fc ⟨by ty, a⟩ (fc (f_cup pa three hψ hχ r1) (fc (f_neg pa three hψ r2) (fc (f_cap pa three hχ t2 r3) f0)))) (q := .iff (inC as (cupM as ψ χ)) (.disj (inC as ψ) (inC as (difM as χ ψ)))) (by ty) (by tauto5)
  have one := lines rich cc pa (fc ⟨by ty, b⟩ (fc (f_cup pa three hψ t3 r4) f0)) (q := .iff (inC as (cupM as ψ χ)) (inC as (cupM as ψ (difM as χ ψ)))) (by ty) (by tauto5)
  exact ⟨qtrace_predicative.mp a, qtrace_predicative.mp b, qtrace_predicative.mp one, qtrace_predicative.mp (c20_43' rich cc pa three mm t1 t4 r1 r4 one)⟩
/-- **∗22·92** [∗22·91·62]: α ⊂ β .⊃. β = α ∪ (β − α). Two equations are joined by ∗20·43. -/
theorem p22_92 (s : RedAt G Ax as χ) (r1 : RedAt G Ax as (cupM as ψ χ)) (r2 : RedAt G Ax as (negM as ψ)) (r3 : RedAt G Ax as (difM as χ ψ)) (r4 : RedAt G Ax as (cupM as ψ (difM as χ ψ))) : Pr G Ax (.imp (SubC as ψ χ) (Eq0 as χ (cupM as ψ (difM as χ ψ)))) := by
  have t1 := ty_cup (G := G) pa hψ hχ; have t3 := ty_dif (G := G) pa hχ hψ; have t4 := ty_cup (G := G) pa hψ t3
  have o1 := ok_sub (G := G) pa hψ hχ; have o2 := ok_Eq0 pa t1 hχ; have o3 := ok_Eq0 pa hχ t1; have o4 := ok_Eq0 pa t1 t4; have o5 := ok_Eq0 pa hχ t4
  exact line [qtrace_predicative.mpr (p22_91 (Ax := Ax) rich cc pa three mm hψ hχ r1 r2 r3 r4).prop, qtrace_predicative.mpr (p22_62 (Ax := Ax) rich cc pa three mm hψ hχ s r1).prop,
    eq_turn (Ax := Ax) rich cc pa three mm t1 hχ r1 s, eq_join (Ax := Ax) rich cc pa three mm hχ t1 t4 s r1 r4]
/-- The lines of ∗22·93. -/
structure Lines22_93 (G : RCtx) (Ax : RF → Prop) (as : Args) (ψ χ : RF) : Prop where
  /-- x ∈ α .⊃: x ∼∈ β .≡. ∼(x ∈ α . x ∈ β) [∗4·73 . Transp] -/
  a : HTrace G Ax (allN as (.imp (inC as ψ) (.iff (.neg (inC as χ)) (.neg (.conj (inC as ψ) (inC as χ))))))
  /-- ≡. x ∼∈ (α ∩ β) [∗22·33] -/
  b : HTrace G Ax (allN as (.imp (inC as ψ) (.iff (.neg (inC as χ)) (.neg (inC as (capM as ψ χ))))))
  /-- x ∈ α . x ∼∈ β .≡. x ∈ α . x ∼∈ (α ∩ β) [∗5·32] -/
  c : HTrace G Ax (Coex as (.conj (inC as ψ) (.neg (inC as χ))) (.conj (inC as ψ) (.neg (inC as (capM as ψ χ)))))
  /-- x ∈ α − β .≡. x ∈ α − (α ∩ β) [∗22·35·33] -/
  d : HTrace G Ax (Coex as (inC as (difM as ψ χ)) (inC as (difM as ψ (capM as ψ χ))))
  /-- [∗10·11 . ∗20·43] -/
  prop : HTrace G Ax (Eq0 as (difM as ψ χ) (difM as ψ (capM as ψ χ)))
/-- **∗22·93**: α − β = α − (α ∩ β). -/
theorem p22_93 (r1 : RedAt G Ax as (capM as ψ χ)) (r2 : RedAt G Ax as (negM as χ)) (r3 : RedAt G Ax as (difM as ψ χ)) (r4 : RedAt G Ax as (negM as (capM as ψ χ))) (r5 : RedAt G Ax as (difM as ψ (capM as ψ χ))) : Lines22_93 G Ax as ψ χ := by
  have t1 := ty_cap (G := G) pa hψ hχ; have t2 := ty_neg (G := G) pa hχ; have t3 := ty_dif (G := G) pa hψ hχ; have t4 := ty_neg (G := G) pa t1; have t5 := ty_dif (G := G) pa hψ t1
  have i := in_typed pa hψ; have j := in_typed pa hχ; have n1 := in_typed pa t1; have n2 := in_typed pa t2; have n3 := in_typed pa t3; have n4 := in_typed pa t4; have n5 := in_typed pa t5
  have a := lines (Ax := Ax) rich cc pa f0 (q := .imp (inC as ψ) (.iff (.neg (inC as χ)) (.neg (.conj (inC as ψ) (inC as χ))))) (by ty) (by tauto5)
  have b := lines rich cc pa (fc ⟨by ty, a⟩ (fc (f_cap pa three hψ hχ r1) f0)) (q := .imp (inC as ψ) (.iff (.neg (inC as χ)) (.neg (inC as (capM as ψ χ))))) (by ty) (by tauto5)
  have c := lines rich cc pa (fc ⟨by ty, b⟩ f0) (q := .iff (.conj (inC as ψ) (.neg (inC as χ))) (.conj (inC as ψ) (.neg (inC as (capM as ψ χ))))) (by ty) (by tauto5)
  have d := lines rich cc pa (fc ⟨by ty, c⟩ (fc (f_neg pa three hχ r2) (fc (f_cap pa three hψ t2 r3) (fc (f_neg pa three t1 r4) (fc (f_cap pa three hψ t4 r5) f0))))) (q := .iff (inC as (difM as ψ χ)) (inC as (difM as ψ (capM as ψ χ)))) (by ty) (by tauto5)
  exact ⟨qtrace_predicative.mp a, qtrace_predicative.mp b, qtrace_predicative.mp c, qtrace_predicative.mp d, qtrace_predicative.mp (c20_43' rich cc pa three mm t3 t5 r3 r5 d)⟩
end Rest

/-! ## 7. A class as apparent variable: ∗22·6, ·94, ·95

"(γ) . fγ" is "(φ) . f{ẑ(φ!z)}" by ∗20·07, and "(∃γ)" by ∗20·071, so the variable class is one that a
predicative function determines. α ∪ β and − α are not given so. To take one of them for γ is then not
∗10·1 but ∗20·17, as PM explain on p. 206, and has ∗12·1 at the function in question. -/

/-- "x" or "x, y": a way of putting names for the arguments. -/
structure AtNames (G : RCtx) (Ax : RF → Prop) (as : Args) (U : RF → RF) : Prop where
  imp : ∀ p q, U (.imp p q) = .imp (U p) (U q)
  ty : ∀ {B p}, TY G (pushN as B) p → TY G B (U p)
  inst : ∀ {p}, TY G (pushN as rnil) p → Pr G Ax (.imp (allN as p) (U p))
  opened : ∀ g p, rat g (U p) = U (rapply (undN (lenA as) (openA (free g))) p)
theorem at_1 {a : RTy} (pa : Predicative a) {x : Nat} (hx : G x = some a) : AtNames G Ax (A1 a) (rat x) where
  imp _ _ := rfl
  ty h := qtyped_apply (open_maps hx) h
  inst h := .inst hx h pa
  opened g p := by
    let e : Action := ⟨free, fun i => match i with | 0 => free x | 1 => free g | i+2 => bound i⟩
    have h1 : Then (openA (free x)) (openA (free g)) e := ⟨fun _ => rfl, fun i => by cases i with | zero => rfl | succ i => cases i <;> rfl⟩
    have h2 : Then (under (openA (free g))) (openA (free x)) e := ⟨fun _ => rfl, fun i => by cases i with | zero => rfl | succ i => cases i <;> rfl⟩
    exact (rapply_then h1).trans (rapply_then h2).symm
theorem at_2 {a b : RTy} (cc : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) {x y : Nat} (hx : G x = some a) (hy : G y = some b) : AtNames G Ax (A2 a b) (rat2 x y) where
  imp _ _ := rfl
  ty h := qtyped_apply (open_maps hy) (qtyped_apply (rmaps_under (open_maps hx) b) h)
  inst h := at_two cc pa pb h hx hy
  opened g p := by
    let e : Action := ⟨free, fun i => match i with | 0 => free y | 1 => free x | 2 => free g | i+3 => bound i⟩
    let e1 : Action := ⟨free, fun i => match i with | 0 => free y | 1 => free x | i+2 => bound i⟩
    let e2 : Action := ⟨free, fun i => match i with | 0 => bound 0 | 1 => free x | 2 => free g | i+3 => bound (i+1)⟩
    have h1 : Then (under (openA (free x))) (openA (free y)) e1 := ⟨fun _ => rfl, fun i => by cases i with | zero => rfl | succ i => cases i <;> rfl⟩
    have h2 : Then e1 (openA (free g)) e := ⟨fun _ => rfl, fun i => by cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i <;> rfl⟩
    have h3 : Then (under (under (openA (free g)))) (under (openA (free x))) e2 := ⟨fun _ => rfl, fun i => by cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i <;> rfl⟩
    have h4 : Then e2 (openA (free y)) e := ⟨fun _ => rfl, fun i => by cases i with | zero => rfl | succ i => cases i with | zero => rfl | succ i => cases i <;> rfl⟩
    exact ((congrArg (rapply _) (rapply_then h1)).trans (rapply_then h2)).trans ((congrArg (rapply _) (rapply_then h3)).trans (rapply_then h4)).symm

section Bound
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) (three : Three G Ax as) (mm : Leib G Ax as) {ψ χ f : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ) (hf : TY G (rpush (cl as) rnil) f)
/-- "α ⊂ γ . β ⊂ γ .⊃. x ∈ γ", γ the loose variable, ẑ(φ!z). -/
abbrev upF (as : Args) (U : RF → RF) (ψ χ : RF) : RF := .imp (.conj (SubC as (lN as ψ) (cv as)) (SubC as (lN as χ) (cv as))) (U (inC as (cv as)))
theorem open_SubV (as : Args) (g : Nat) (ψ : RF) : rat g (SubC as (lN as ψ) (cv as)) = SubC as ψ (lett as g) := by
  show rapply _ (allN as _) = _
  rw [apply_allN]
  show allN as (.imp (rapply _ (inC as (lN as ψ))) (rapply _ (inC as (cv as)))) = _
  rw [apply_inC, apply_inC, open_lN, open_cv]
theorem open_upF {U : RF → RF} (u : AtNames G Ax as U) (g : Nat) (ψ χ : RF) : rat g (upF as U ψ χ) = .imp (.conj (SubC as ψ (lett as g)) (SubC as χ (lett as g))) (U (inC as (lett as g))) := by
  show RF.imp (.conj (rat g (SubC as (lN as ψ) (cv as))) (rat g (SubC as (lN as χ) (cv as)))) (rat g (U (inC as (cv as)))) = _
  rw [open_SubV, open_SubV, u.opened, apply_inC, open_cv]
/-- The lines of ∗22·6. U puts x (or x, y) for the arguments; γ in lines a and b is a name. -/
structure Lines22_6 (G : RCtx) (Ax : RF → Prop) (as : Args) (U : RF → RF) (ψ χ : RF) : Prop where
  /-- α ⊂ γ . β ⊂ γ .⊃: x ∈ α ∪ β .⊃. x ∈ γ [∗22·59] -/
  a : ∀ g, G g = some (cl as) → HTrace G Ax (.imp (.conj (SubC as ψ (lett as g)) (SubC as χ (lett as g))) (.imp (U (inC as (cupM as ψ χ))) (U (inC as (lett as g)))))
  /-- x ∈ α ∪ β .⊃: α ⊂ γ . β ⊂ γ .⊃. x ∈ γ [Comm] -/
  b : ∀ g, G g = some (cl as) → HTrace G Ax (.imp (U (inC as (cupM as ψ χ))) (.imp (.conj (SubC as ψ (lett as g)) (SubC as χ (lett as g))) (U (inC as (lett as g)))))
  /-- x ∈ α ∪ β .⊃: α ⊂ γ . β ⊂ γ .⊃_γ. x ∈ γ [∗10·11·21] -/
  one : HTrace G Ax (.imp (U (inC as (cupM as ψ χ))) (.all (cl as) (upF as U ψ χ)))
  /-- α ⊂ γ . β ⊂ γ .⊃_γ. x ∈ γ :⊃: α ⊂ α ∪ β . β ⊂ α ∪ β .⊃. x ∈ α ∪ β [∗10·1, that is ∗20·17] -/
  c : HTrace G Ax (.imp (.all (cl as) (upF as U ψ χ)) (.imp (.conj (SubC as ψ (cupM as ψ χ)) (SubC as χ (cupM as ψ χ))) (U (inC as (cupM as ψ χ)))))
  /-- ⊃: x ∈ α ∪ β [∗22·58] -/
  two : HTrace G Ax (.imp (.all (cl as) (upF as U ψ χ)) (U (inC as (cupM as ψ χ))))
  /-- [(1) . (2)] -/
  prop : HTrace G Ax (.iff (U (inC as (cupM as ψ χ))) (.all (cl as) (upF as U ψ χ)))
include rich cc pa three
include hψ hχ in
/-- **∗22·6**: x ∈ α ∪ β .≡: α ⊂ γ . β ⊂ γ .⊃_γ. x ∈ γ. Line c is done with the φ!ẑ that ∗12·1 gives at α ∪ β. -/
theorem p22_6 {U : RF → RF} (u : AtNames G Ax as U) (r : RedAt G Ax as (cupM as ψ χ)) : Lines22_6 G Ax as U ψ χ := by
  have pc := cl_pred pa
  have t := ty_cup (G := G) pa hψ hχ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have n := in_typed pa t
  have oU : OK G (U (inC as (cupM as ψ χ))) := u.ty n
  have v := in_typed (G := G) pa (cv_typed as rnil)
  have s1 : TY G (rpush (cl as) rnil) (SubC as (lN as ψ) (cv as)) := allN_q pa (p := .imp _ _) ⟨in_typed pa (q_lN hψ _), v⟩
  have s2 : TY G (rpush (cl as) rnil) (SubC as (lN as χ) (cv as)) := allN_q pa (p := .imp _ _) ⟨in_typed pa (q_lN hχ _), v⟩
  have tF : TY G (rpush (cl as) rnil) (upF as U ψ χ) := ⟨⟨s1, s2⟩, u.ty v⟩
  have oA : OK G (.all (cl as) (upF as U ψ χ)) := ⟨pc, tF⟩
  have a : ∀ g, G g = some (cl as) → Pr G Ax (.imp (.conj (SubC as ψ (lett as g)) (SubC as χ (lett as g))) (.imp (U (inC as (cupM as ψ χ))) (U (inC as (lett as g))))) := fun g hg => by
    have g' := q_lett (G := G) hg
    have k := u.inst (p := .imp (inC as (cupM as ψ χ)) (inC as (lett as g))) ⟨n, in_typed pa g'⟩
    rw [u.imp] at k
    have o1 := ok_sub (G := G) pa hψ g'; have o2 := ok_sub (G := G) pa hχ g'; have o3 := ok_sub (G := G) pa t g'; have o4 : OK G (U (inC as (lett as g))) := u.ty (in_typed pa g')
    exact line [qtrace_predicative.mpr (p22_59 (Ax := Ax) rich cc pa three hψ hχ g' r).prop, k]
  have b : ∀ g, G g = some (cl as) → Pr G Ax (.imp (U (inC as (cupM as ψ χ))) (.imp (.conj (SubC as ψ (lett as g)) (SubC as χ (lett as g))) (U (inC as (lett as g))))) := fun g hg => by
    have g' := q_lett (G := G) hg
    have o1 := ok_sub (G := G) pa hψ g'; have o2 := ok_sub (G := G) pa hχ g'; have o4 : OK G (U (inC as (lett as g))) := u.ty (in_typed pa g')
    exact line [a g hg]
  have one : Pr G Ax (.imp (U (inC as (cupM as ψ χ))) (.all (cl as) (upF as U ψ χ))) := genC rich pc oU tF fun g hg => by
    rw [open_upF u]; exact b g hg
  have o5 := ok_sub (G := G) pa hψ t; have o6 := ok_sub (G := G) pa hχ t
  have c : Pr G Ax (.imp (.all (cl as) (upF as U ψ χ)) (.imp (.conj (SubC as ψ (cupM as ψ χ)) (SubC as χ (cupM as ψ χ))) (U (inC as (cupM as ψ χ))))) :=
    red_some rich cc pa t r ⟨oA, ⟨o5, o6⟩, oU⟩ fun g hg => by
      have g' := q_lett (G := G) hg; have m := in_typed pa g'
      have fs := fc (f_in (Ax := Ax) pa three t r) (fc (f_in (Ax := Ax) pa three g' (red_predicative pa rich cc hg)) f0)
      have k := QTrace.inst (Ax := Ax) hg tF pc
      have k : Pr G Ax (.imp _ (rat g (upF as U ψ χ))) := k
      rw [open_upF u] at k
      have k1 := lines_two rich cc pa fs (p := .iff (lett as g) (cupM as ψ χ)) (q := .imp (inC as ψ) (inC as (cupM as ψ χ))) (r := .imp (inC as ψ) (inC as (lett as g))) (by ty) (by ty) (by ty) (by tauto5)
      have k2 := lines_two rich cc pa fs (p := .iff (lett as g) (cupM as ψ χ)) (q := .imp (inC as χ) (inC as (cupM as ψ χ))) (r := .imp (inC as χ) (inC as (lett as g))) (by ty) (by ty) (by ty) (by tauto5)
      have k3 := lines_imp rich cc pa fs (p := .iff (lett as g) (cupM as ψ χ)) (q := .imp (inC as (lett as g)) (inC as (cupM as ψ χ))) (by ty) (by ty) (by tauto5)
      have k4 := u.inst (p := .imp (inC as (lett as g)) (inC as (cupM as ψ χ))) ⟨m, n⟩
      rw [u.imp] at k4
      have o1 := ok_sub (G := G) pa hψ g'; have o2 := ok_sub (G := G) pa hχ g'; have o3 := ok_sub (G := G) pa g' t; have o4 : OK G (U (inC as (lett as g))) := u.ty m
      have o7 := ok_same pa g' t
      exact line [k, k1, k2, k3, k4]
  have two : Pr G Ax (.imp (.all (cl as) (upF as U ψ χ)) (U (inC as (cupM as ψ χ)))) := line [c, p22_58 (Ax := Ax) rich cc pa three hψ hχ r]
  have prop : Pr G Ax (.iff (U (inC as (cupM as ψ χ))) (.all (cl as) (upF as U ψ χ))) := line [one, two]
  exact ⟨fun g h => qtrace_predicative.mp (a g h), fun g h => qtrace_predicative.mp (b g h), qtrace_predicative.mp one, qtrace_predicative.mp c, qtrace_predicative.mp two, qtrace_predicative.mp prop⟩

/-- "fα" and "f(− α)", α the loose variable, ẑ(φ!z); f is any function of functions. -/
abbrev fV (as : Args) (f : RF) : RF := cel (clv as (.base f))
abbrev fNegV (as : Args) (f : RF) : RF := Cl0 as (negM as (cv as)) (lift1 f)
omit rich cc pa three in
theorem open_fNegV (as : Args) (g : Nat) (f : RF) : rat g (fNegV as f) = Cl0 as (negM as (lett as g)) f := by
  show rapply _ (Cl0 as _ _) = _
  rw [open_Cl0, open_lift1]
  show Cl0 as (.neg (rapply _ (inC as (cv as)))) f = _
  rw [apply_inC, open_cv]
omit rich cc three pa in
theorem ty_fNegV (pa : PredicativeA as) (hf : TY G (rpush (cl as) rnil) f) : TY G (rpush (cl as) rnil) (fNegV as f) := q_Cl0 pa (in_typed (ψ := cv as) pa (cv_typed as rnil)) (q_lift hf _)
omit rich cc three pa in
/-- p or ∼p, by b. -/
theorem sgn_ty {B : RCtx} {b : Bool} {p : RF} (h : TY G B p) : TY G B (sgn b p) := by cases b <;> exact h
omit rich cc three pa in
theorem open_sgn (g : Nat) (b : Bool) (p : RF) : rat g (sgn b p) = sgn b (rat g p) := by cases b <;> rfl
omit rich three pa in
theorem sgn_iff {b : Bool} {p q : RF} (o1 : OK G p) (o2 : OK G q) (d : Pr G Ax (.iff p q)) : Pr G Ax (.imp (sgn b p) (sgn b q)) := by
  cases b
  · show Pr G Ax (.imp (.neg p) (.neg q)); exact line [d]
  · show Pr G Ax (.imp p q); exact line [d]
omit three in
include hψ hf in
/-- ∗20·17 for fα and for ∼fα, the class in the smallest scope each time. Printed "∗10·1". -/
theorem c20_17 (b : Bool) (r : RedAt G Ax as ψ) : Pr G Ax (.imp (.all (cl as) (sgn b (fV as f))) (sgn b (Cl0 as ψ f))) := by
  have pc := cl_pred pa
  have te : TY G (rpush (cl as) rnil) (sgn b (fV as f)) := sgn_ty (cel_typed (t_clv (f := .base f) pa hf))
  have o1 : OK G (.all (cl as) (sgn b (fV as f))) := ⟨pc, te⟩
  have o2 : OK G (sgn b (Cl0 as ψ f)) := sgn_ty (q_Cl0 pa hψ hf)
  refine red_some rich cc pa hψ r ⟨o1, o2⟩ fun g hg => ?_
  have g' := q_lett (G := G) hg
  have k := QTrace.inst (Ax := Ax) hg te pc
  have k : Pr G Ax (.imp _ (rat g (sgn b (fV as f)))) := k
  rw [open_sgn, open_clv] at k
  have o3 := ok_same pa g' hψ
  have o4 : OK G (Cl0 as (lett as g) f) := q_Cl0 pa g' hf; have o5 : OK G (Cl0 as ψ f) := q_Cl0 pa hψ hf
  have e := p20_11 (Ax := Ax) rich cc pa g' hψ hf
  cases b
  · have k : Pr G Ax (.imp _ (.neg (Cl0 as (lett as g) f))) := k
    show Pr G Ax (.imp _ (.imp _ (.neg (Cl0 as ψ f))))
    exact line [k, e]
  · have k : Pr G Ax (.imp _ (Cl0 as (lett as g) f)) := k
    show Pr G Ax (.imp _ (.imp _ (Cl0 as ψ f)))
    exact line [k, e]
/-- The lines of ∗22·94, for f (b true) and for ∼f (b false); α in lines a, c and d is a name g. -/
structure Lines22_94 (G : RCtx) (Ax : RF → Prop) (as : Args) (f : RF) (b : Bool) : Prop where
  /-- (α) . fα .⊃. f(− α) [∗10·1, that is ∗20·17] -/
  a : ∀ g, G g = some (cl as) → HTrace G Ax (.imp (.all (cl as) (sgn b (fV as f))) (sgn b (Cl0 as (negM as (lett as g)) f)))
  /-- (α) . fα .⊃. (α) . f(− α) [∗10·11·21] -/
  one : HTrace G Ax (.imp (.all (cl as) (sgn b (fV as f))) (.all (cl as) (sgn b (fNegV as f))))
  /-- (α) . f(− α) .⊃. f{− (− α)} [∗10·1, that is ∗20·17] -/
  c : ∀ g, G g = some (cl as) → HTrace G Ax (.imp (.all (cl as) (sgn b (fNegV as f))) (sgn b (Cl0 as (negM as (negM as (lett as g))) f)))
  /-- ⊃. fα [∗22·8 . ∗20·18] -/
  d : ∀ g, G g = some (cl as) → HTrace G Ax (.imp (.all (cl as) (sgn b (fNegV as f))) (sgn b (Cl0 as (lett as g) f)))
  /-- (α) . f(− α) .⊃. (α) . fα [∗10·11·21] -/
  two : HTrace G Ax (.imp (.all (cl as) (sgn b (fNegV as f))) (.all (cl as) (sgn b (fV as f))))
  /-- [(1) . (2)] -/
  prop : HTrace G Ax (.iff (.all (cl as) (sgn b (fV as f))) (.all (cl as) (sgn b (fNegV as f))))
include mm hf
/-- **∗22·94**: (α) . fα .≡. (α) . f(− α), and the same with ∼f. ∗12·1 is wanted at − α and − (− α) for the
    variable class α. -/
theorem p22_94 (b : Bool) (r1 : ∀ g, G g = some (cl as) → RedAt G Ax as (negM as (lett as g))) (r2 : ∀ g, G g = some (cl as) → RedAt G Ax as (negM as (negM as (lett as g)))) : Lines22_94 G Ax as f b := by
  have pc := cl_pred pa
  have t1 : TY G (rpush (cl as) rnil) (sgn b (fV as f)) := sgn_ty (cel_typed (t_clv (f := .base f) pa hf))
  have t2 : TY G (rpush (cl as) rnil) (sgn b (fNegV as f)) := sgn_ty (ty_fNegV pa hf)
  have o1 : OK G (.all (cl as) (sgn b (fV as f))) := ⟨pc, t1⟩
  have o2 : OK G (.all (cl as) (sgn b (fNegV as f))) := ⟨pc, t2⟩
  have a : ∀ g, G g = some (cl as) → Pr G Ax (.imp (.all (cl as) (sgn b (fV as f))) (sgn b (Cl0 as (negM as (lett as g)) f))) := fun g hg => c20_17 rich cc pa (ty_neg pa (q_lett hg)) hf b (r1 g hg)
  have one : Pr G Ax (.imp (.all (cl as) (sgn b (fV as f))) (.all (cl as) (sgn b (fNegV as f)))) := genC rich pc o1 t2 fun g hg => by
    rw [open_sgn, open_fNegV]; exact a g hg
  have c : ∀ g, G g = some (cl as) → Pr G Ax (.imp (.all (cl as) (sgn b (fNegV as f))) (sgn b (Cl0 as (negM as (negM as (lett as g))) f))) := fun g hg => by
    have g' := q_lett (G := G) hg; have n1 := ty_neg (G := G) pa g'; have n2 := ty_neg (G := G) pa n1
    have o3 : OK G (Cl0 as (negM as (negM as (lett as g))) f) := q_Cl0 pa n2 hf
    have o4 : OK G (sgn b (Cl0 as (negM as (negM as (lett as g))) f)) := sgn_ty o3
    refine red_some rich cc pa n1 (r1 g hg) ⟨o2, o4⟩ fun h hh => ?_
    have h' := q_lett (G := G) hh; have m1 := ty_neg (G := G) pa h'
    have k := QTrace.inst (Ax := Ax) hh t2 pc
    have k : Pr G Ax (.imp _ (rat h (sgn b (fNegV as f)))) := k
    rw [open_sgn, open_fNegV] at k
    have i1 := in_typed pa h'; have i2 := in_typed pa n1
    have e1 := lines_imp rich cc pa (fc (f_in (Ax := Ax) pa three h' (red_predicative pa rich cc hh)) (fc (f_in (Ax := Ax) pa three n1 (r1 g hg)) f0))
      (p := .iff (lett as h) (negM as (lett as g))) (q := .iff (negM as (lett as h)) (negM as (negM as (lett as g)))) (by ty) (by ty) (by tauto5)
    have e2 := p20_11 (Ax := Ax) rich cc pa m1 n2 hf
    have o5 := ok_same pa h' n1; have o6 := ok_same pa m1 n2; have o7 : OK G (Cl0 as (negM as (lett as h)) f) := q_Cl0 pa m1 hf
    cases b
    · have k : Pr G Ax (.imp _ (.neg (Cl0 as (negM as (lett as h)) f))) := k
      show Pr G Ax (.imp _ (.imp _ (.neg (Cl0 as (negM as (negM as (lett as g))) f))))
      exact line [k, e1, e2]
    · have k : Pr G Ax (.imp _ (Cl0 as (negM as (lett as h)) f)) := k
      show Pr G Ax (.imp _ (.imp _ (Cl0 as (negM as (negM as (lett as g))) f)))
      exact line [k, e1, e2]
  have d : ∀ g, G g = some (cl as) → Pr G Ax (.imp (.all (cl as) (sgn b (fNegV as f))) (sgn b (Cl0 as (lett as g) f))) := fun g hg => by
    have g' := q_lett (G := G) hg; have n2 := ty_neg (G := G) pa (ty_neg (G := G) pa g')
    have o3 : OK G (Cl0 as (negM as (negM as (lett as g))) f) := q_Cl0 pa n2 hf; have o4 : OK G (Cl0 as (lett as g) f) := q_Cl0 pa g' hf
    have o5 : OK G (sgn b (Cl0 as (negM as (negM as (lett as g))) f)) := sgn_ty o3; have o6 : OK G (sgn b (Cl0 as (lett as g) f)) := sgn_ty o4
    have e := QTrace.mp (p22_8 (Ax := Ax) rich cc pa three mm g' (red_predicative pa rich cc hg) (r1 g hg) (r2 g hg)) (p20_18 (Ax := Ax) rich cc pa n2 g' (leib_subs rich cc pa n2 mm) hf)
    exact line [c g hg, sgn_iff (Ax := Ax) (b := b) cc o3 o4 e]
  have two : Pr G Ax (.imp (.all (cl as) (sgn b (fNegV as f))) (.all (cl as) (sgn b (fV as f)))) := genC rich pc o2 t1 fun g hg => by
    rw [open_sgn, open_clv]; exact d g hg
  have prop : Pr G Ax (.iff (.all (cl as) (sgn b (fV as f))) (.all (cl as) (sgn b (fNegV as f)))) := line [one, two]
  exact ⟨fun g h => qtrace_predicative.mp (a g h), qtrace_predicative.mp one, fun g h => qtrace_predicative.mp (c g h), fun g h => qtrace_predicative.mp (d g h), qtrace_predicative.mp two, qtrace_predicative.mp prop⟩
omit three mm hf in
/-- ∗20·6 for any formula with a variable class: (∃α) . u .≡. ∼{(α) . ∼u}. -/
theorem c20_6 {u : RF} (hu : TY G (rpush (cl as) rnil) u) : Pr G Ax (.iff (.ex (cl as) u) (.neg (.all (cl as) (.neg u)))) := by
  have pc := cl_pred pa
  have hu' : TY G (rpush (cl as) rnil) (.neg u) := hu
  have o1 : OK G (.ex (cl as) u) := ⟨pc, hu⟩
  have o2 : OK G (.all (cl as) (.neg u)) := ⟨pc, hu⟩
  have k1 : Pr G Ax (.imp (.ex (cl as) u) (.neg (.all (cl as) (.neg u)))) := exE rich pc o2 hu fun g hg => by
    have k : Pr G Ax (.imp _ (.neg (rat g u))) := QTrace.inst (Ax := Ax) hg hu' pc
    have o3 := qrat_ok hg hu
    exact line [k]
  have k2 : Pr G Ax (.imp (.neg (.ex (cl as) u)) (.all (cl as) (.neg u))) := genC rich pc o1 hu' fun g hg => by
    have k := QTrace.exI (Ax := Ax) hg hu pc
    have o3 := qrat_ok hg hu
    show Pr G Ax (.imp _ (.neg (rat g u)))
    exact line [k]
  exact line [k1, k2]
/-- The lines of ∗22·95. -/
structure Lines22_95 (G : RCtx) (Ax : RF → Prop) (as : Args) (f : RF) : Prop where
  /-- (α) . ∼fα .≡. (α) . ∼f(− α) [∗22·94] -/
  one : HTrace G Ax (.iff (.all (cl as) (.neg (fV as f))) (.all (cl as) (.neg (fNegV as f))))
  /-- (∃α) . fα .≡. (∃α) . f(− α) [(1) . Transp . ∗20·6] -/
  prop : HTrace G Ax (.iff (.ex (cl as) (fV as f)) (.ex (cl as) (fNegV as f)))
/-- **∗22·95**: (∃α) . fα .≡. (∃α) . f(− α). -/
theorem p22_95 (r1 : ∀ g, G g = some (cl as) → RedAt G Ax as (negM as (lett as g))) (r2 : ∀ g, G g = some (cl as) → RedAt G Ax as (negM as (negM as (lett as g)))) : Lines22_95 G Ax as f := by
  have pc := cl_pred pa
  have t1 : TY G (rpush (cl as) rnil) (fV as f) := cel_typed (t_clv (f := .base f) pa hf)
  have t2 : TY G (rpush (cl as) rnil) (fNegV as f) := ty_fNegV pa hf
  have one : Pr G Ax (.iff (.all (cl as) (.neg (fV as f))) (.all (cl as) (.neg (fNegV as f)))) := qtrace_predicative.mpr (p22_94 (Ax := Ax) rich cc pa three mm hf false r1 r2).prop
  have o1 : OK G (.all (cl as) (.neg (fV as f))) := ⟨pc, t1⟩; have o2 : OK G (.all (cl as) (.neg (fNegV as f))) := ⟨pc, t2⟩
  have o3 : OK G (.ex (cl as) (fV as f)) := ⟨pc, t1⟩; have o4 : OK G (.ex (cl as) (fNegV as f)) := ⟨pc, t2⟩
  exact ⟨qtrace_predicative.mp one, qtrace_predicative.mp (line [one, c20_6 (Ax := Ax) rich cc pa t1, c20_6 (Ax := Ax) rich cc pa t2])⟩
end Bound

/-! ## 8. ∗22·71 -/

/-- **∗22·71**: α ∪ β ∪ γ is (α ∪ β) ∪ γ. -/
abbrev cup3 (as : Args) (ψ χ θ : RF) : RF := cupM as (cupM as ψ χ) θ
theorem star22_71 (as : Args) (ψ χ θ : RF) : cup3 as ψ χ θ = cupM as (cupM as ψ χ) θ := rfl
/-- "(α) . f(− α)" is ∗20·07 with "f(− α)", written with ẑ and ∈ and then freed of classes. -/
theorem star22_94_read (as : Args) (f : RF) : cel (.cls as (.neg (.cls as (.base (lNs as (lenA as) (cv as))) (.base (.atom (sp1 (lenA as) (bound 0)))))) (.base (lift1 f))) = fNegV as f :=
  (cel_inside as _ _).trans (p20_1 as _ _)
end M3

#print axioms M3.f0
#print axioms M3.fc
#print axioms M3.lines
#print axioms M3.lines_imp
#print axioms M3.lines_iff
#print axioms M3.lines_two
#print axioms M3.n10_411
#print axioms M3.open_subL
#print axioms M3.open_subR
#print axioms M3.f_cap
#print axioms M3.f_cup
#print axioms M3.f_neg
#print axioms M3.f_in
#print axioms M3.ty_dif
#print axioms M3.scope_L
#print axioms M3.scope_R
#print axioms M3.p22_54
#print axioms M3.p22_55
#print axioms M3.eq_turn
#print axioms M3.eq_join
#print axioms M3.eq_subL
#print axioms M3.eq_subR
#print axioms M3.p22_551
#print axioms M3.p22_56
#print axioms M3.p22_57
#print axioms M3.p22_58
#print axioms M3.p22_59
#print axioms M3.p22_61
#print axioms M3.p22_62
#print axioms M3.p22_621
#print axioms M3.p22_63
#print axioms M3.p22_631
#print axioms M3.p22_632
#print axioms M3.p22_633
#print axioms M3.p22_64
#print axioms M3.p22_65
#print axioms M3.p22_66
#print axioms M3.p22_68
#print axioms M3.p22_69
#print axioms M3.p22_7
#print axioms M3.p22_72
#print axioms M3.p22_73
#print axioms M3.p22_74
#print axioms M3.p22_8
#print axioms M3.p22_81
#print axioms M3.p22_811
#print axioms M3.p22_82
#print axioms M3.p22_83
#print axioms M3.p22_831
#print axioms M3.p22_84
#print axioms M3.p22_85
#print axioms M3.p22_86
#print axioms M3.p22_87
#print axioms M3.p22_88
#print axioms M3.p22_89
#print axioms M3.p22_9
#print axioms M3.p22_91
#print axioms M3.p22_92
#print axioms M3.p22_93
#print axioms M3.at_1
#print axioms M3.at_2
#print axioms M3.open_SubV
#print axioms M3.open_upF
#print axioms M3.p22_6
#print axioms M3.open_fNegV
#print axioms M3.ty_fNegV
#print axioms M3.sgn_ty
#print axioms M3.open_sgn
#print axioms M3.sgn_iff
#print axioms M3.c20_17
#print axioms M3.p22_94
#print axioms M3.c20_6
#print axioms M3.p22_95
#print axioms M3.star22_71
#print axioms M3.star22_94_read
