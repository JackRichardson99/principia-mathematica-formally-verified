import Research.M3.Membership
import Research.M3.Star14PrintedTwo
/-
CC-111, CC-112, CC-115, CC-116 · The printed demonstrations of ∗20 and ∗21.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

Each `p20_N` follows the lines printed for ∗20·N, and the citations; since `as` is any
list of arguments, it is at the same time the omitted demonstration of ∗21·N, which PM say
is "exactly analogous … merely substituting ∗12·11 for ∗12·1, and propositions in ∗11 for
propositions in ∗10" (p. 212). No use is made of the completeness theorem, except for
`leib_subs`, which is about ∗13·101 and not about classes. Propositional steps are checked
by `line`, and steps under (x) or (x, y) by `under1`, `under2` (∗10·11·27, ∗11·11·32).

What is not taken from PM:
 * "∗13·195" in ∗20·14 is applied to "ψx .≡ₓ. φ!x" as a function of φ, and so needs ∗13·101
   there (`subs`); `leib_subs` gets it from Leib.
 * In ∗20·25 "∗10·1" is applied with ẑ(φz), φ not predicative, for α. That is not a case
   of ∗10·1 but of ∗20·17, as PM explain on p. 206; it costs ∗12·1 at φ.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. Steps under (x), or (x, y) -/

theorem pv_apply (v : RF → Prop) (s : Action) : ∀ p : RF, pv v (rapply s p) ↔ pv (fun q => v (rapply s q)) p
  | .neg p => not_congr (pv_apply v s p)
  | .disj p r => or_congr (pv_apply v s p) (pv_apply v s r)
  | .atom _ => .rfl
  | .bind _ _ _ => .rfl
section Under
variable (rich : Rich G) (cl : Closed Predicative G Ax)
include rich cl
omit cl in
/-- ∗10·11, ∗11·11: what is propositional holds for all x. -/
theorem necN : ∀ {as : Args} {p : RF}, PredicativeA as → TY G (pushN as rnil) p → (∀ v, pv v p) → Pr G Ax (allN as p)
  | .nil, _, _, h, k => lin0 h k
  | .cons a r, p, pa, h, k => gen0 rich pa.1 fun y hy => by
      show Pr G Ax (rapply _ (allN r p))
      rw [apply_allN]
      exact necN pa.2 (qtyped_apply (maps_undN r (open_maps hy)) h) fun v => (pv_apply v _ p).mpr (k _)
/-- ∗10·27, ∗11·32. -/
theorem kN : ∀ {as : Args} {p q : RF}, PredicativeA as → TY G (pushN as rnil) p → TY G (pushN as rnil) q → Pr G Ax (.imp (allN as (.imp p q)) (.imp (allN as p) (allN as q)))
  | .nil, p, q, _, h, k => by
      show Pr G Ax (.imp (.imp p q) (.imp p q))
      exact lin0 ⟨⟨h, k⟩, h, k⟩ (by prop)
  | .cons a r, p, q, pa, h, k => by
      have t1 : TY G (rpush a rnil) (allN r (.imp p q)) := allN_q pa.2 ⟨h, k⟩
      have t2 : TY G (rpush a rnil) (allN r p) := allN_q pa.2 h
      have t3 : TY G (rpush a rnil) (allN r q) := allN_q pa.2 k
      have p1 := pa.1
      have o1 : OK G (.all a (allN r (.imp p q))) := ⟨p1, t1⟩
      have o2 : OK G (.all a (allN r p)) := ⟨p1, t2⟩
      have g := genC (Ax := Ax) rich p1 (C := .conj (.all a (allN r (.imp p q))) (.all a (allN r p))) ⟨o1, o2⟩ t3 fun y hy => by
        have i := kN (as := r) (p := rapply (undN (lenA r) (openA (free y))) p) (q := rapply (undN (lenA r) (openA (free y))) q) pa.2 (qtyped_apply (maps_undN r (open_maps hy)) h) (qtyped_apply (maps_undN r (open_maps hy)) k)
        have i : Pr G Ax (.imp (rat y (allN r (.imp p q))) (.imp (rat y (allN r p)) (rat y (allN r q)))) := by
          show Pr G Ax (.imp (rapply _ _) (.imp (rapply _ _) (rapply _ _)))
          rw [apply_allN, apply_allN, apply_allN]; exact i
        have j := QTrace.inst (Ax := Ax) hy t1 p1
        have l := QTrace.inst (Ax := Ax) hy t2 p1
        have o3 := qrat_ok hy t1; have o4 := qrat_ok hy t2; have o5 := qrat_ok hy t3
        exact line [i, j, l]
      have o3 : OK G (.all a (allN r q)) := ⟨p1, t3⟩
      show Pr G Ax (.imp (.all a (allN r (.imp p q))) (.imp (.all a (allN r p)) (.all a (allN r q))))
      exact line [g]
variable {as : Args} (pa : PredicativeA as) {p q r : RF} (hp : TY G (pushN as rnil) p) (hq : TY G (pushN as rnil) q) (hr : TY G (pushN as rnil) r)
include pa hp hq
theorem under1 (h : ∀ v, pv v p → pv v q) : Pr G Ax (.imp (allN as p) (allN as q)) := by
  have n := necN (Ax := Ax) rich pa (p := .imp p q) ⟨hp, hq⟩ fun v => (pv_imp v p q).mpr (h v)
  exact .mp n (kN rich cl pa hp hq)
include hr
theorem under2 (h : ∀ v, pv v p → pv v q → pv v r) : Pr G Ax (.imp (.conj (allN as p) (allN as q)) (allN as r)) := by
  have o1 : OK G (allN as p) := allN_q pa hp
  have o2 : OK G (allN as q) := allN_q pa hq
  have o3 : OK G (allN as r) := allN_q pa hr
  have o4 : OK G (allN as (.imp q r)) := allN_q pa ⟨hq, hr⟩
  have k1 := under1 rich cl pa hp (q := .imp q r) ⟨hq, hr⟩ fun v x => (pv_imp v q r).mpr (h v x)
  have k2 := kN rich cl pa hq hr
  exact line [k1, k2]
end Under
/-- "ψx .≡ₓ. χx". -/
abbrev Coex (as : Args) (ψ χ : RF) : RF := allN as (.iff ψ χ)
section Coex
variable (rich : Rich G) (cl : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {p q r : RF} (hp : TY G (pushN as rnil) p) (hq : TY G (pushN as rnil) q) (hr : TY G (pushN as rnil) r)
include rich cl pa hp
omit cl in
/-- ∗4·2 . ∗10·11. -/
theorem sm_refl : Pr G Ax (Coex as p p) := necN rich pa ⟨⟨hp, hp⟩, hp, hp⟩ (by prop)
include hq
/-- ∗10·32. -/
theorem sm_symm : Pr G Ax (.imp (Coex as p q) (Coex as q p)) := under1 rich cl pa (p := .iff p q) (q := .iff q p) ⟨⟨hp, hq⟩, hq, hp⟩ ⟨⟨hq, hp⟩, hp, hq⟩ fun v => by rw [pv_iff, pv_iff]; exact Iff.symm
include hr
/-- ∗10·301. -/
theorem sm_trans : Pr G Ax (.imp (.conj (Coex as p q) (Coex as q r)) (Coex as p r)) :=
  under2 rich cl pa (p := .iff p q) (q := .iff q r) (r := .iff p r) ⟨⟨hp, hq⟩, hq, hp⟩ ⟨⟨hq, hr⟩, hr, hq⟩ ⟨⟨hp, hr⟩, hr, hp⟩ fun v => by rw [pv_iff, pv_iff, pv_iff]; exact Iff.trans
end Coex

/-! ## 2. The defining formulas, opened -/

/-- f{ẑ(ψz)} as ∗20·01 has it. -/
abbrev Cl0 (as : Args) (ψ f : RF) : RF := .ex (cl as) (.conj (fitF as ψ) f)
/-- **∗20·1, ∗21·1**, as an identity of formulas: "∗4·2.(∗20·01)". -/
theorem p20_1 (as : Args) (ψ f : RF) : cel (.cls as (.base ψ) (.base f)) = Cl0 as ψ f := by
  show RF.ex _ (.conj (elim (allD as _)) f) = _
  rw [elim_allD]; rfl
/-- ẑ(ψz) = ẑ(χz), ∗20·1 twice. -/
abbrev Eq0 (as : Args) (ψ χ : RF) : RF := Cl0 as ψ (Cl0 as (lN as χ) (identT (cl as) (bound 1) (bound 0)))
theorem cel_eqC (as : Args) (ψ χ : RF) : cel (eqC as ψ χ) = Eq0 as ψ χ := by
  show RF.ex _ (.conj (elim (allD as _)) (.ex _ (.conj (elim (allD as _)) _))) = _
  rw [elim_allD, elim_allD]; rfl
theorem rapply_same : ∀ (p : RF) (s : Action), (∀ z, s.name z = free z) → (∀ i, s.idx i = bound i) → rapply s p = p := by
  have at' : ∀ (t : T) (s : Action), (∀ z, s.name z = free z) → (∀ i, s.idx i = bound i) → act s t = t := by
    intro t
    induction t with
    | free z => exact fun s h _ => h z
    | bound i => exact fun s _ h => h i
    | app t u ih jh => exact fun s h k => congrArg₂ T.app (ih s h k) (jh s h k)
    | all a _ ih => exact fun s h k => congrArg (T.all a) (ih _ (fun z => by show liftT (s.name z) = _; rw [h z]; rfl) fun i => by
        cases i with | zero => rfl | succ j => show liftT (s.idx j) = _; rw [k j]; rfl)
  intro p
  induction p with
  | atom t => exact fun s h k => congrArg RF.atom (at' t s h k)
  | neg _ ih => exact fun s h k => congrArg RF.neg (ih s h k)
  | disj _ _ ih jh => exact fun s h k => by show RF.disj _ _ = _; rw [ih s h k, jh s h k]
  | bind q a _ ih => exact fun s h k => congrArg (RF.bind q a) (ih _ (fun z => by show liftT _ = _; rw [h]; rfl) fun i => by
      cases i with
      | zero => rfl
      | succ i => show liftT _ = _; rw [k]; rfl)
theorem same_undN : ∀ (k : Nat) (s : Action), (∀ z, s.name z = free z) → (∀ i, s.idx i = bound i) → (∀ z, (undN k s).name z = free z) ∧ (∀ i, (undN k s).idx i = bound i)
  | 0, _, h, k => ⟨h, k⟩
  | n+1, s, h, k => same_undN n (under s) (fun z => by show liftT _ = _; rw [h]; rfl) fun i => by
      cases i with
      | zero => rfl
      | succ i => show liftT _ = _; rw [k]; rfl
theorem open_lN (as : Args) (y : Nat) (p : RF) : rapply (undN (lenA as) (openA (free y))) (lN as p) = p := by
  have a1 : Then weak (openA (free y)) ⟨free, bound⟩ := ⟨fun _ => rfl, fun _ => rfl⟩
  have a2 := same_undN (lenA as) ⟨free, bound⟩ (fun _ => rfl) fun _ => rfl
  exact (rapply_then (then_undN (lenA as) a1)).trans (rapply_same p _ a2.1 a2.2)
/-- "φ!x", φ a name. -/
abbrev lett (as : Args) (y : Nat) : RF := .atom (sp (lenA as) (free y))
theorem open_cv (as : Args) (y : Nat) : rapply (undN (lenA as) (openA (free y))) (cv as) = lett as y := by
  show RF.atom (act _ _) = _
  rw [act_sp _ _ _ fun _ h => undN_lt _ h]
  exact congrArg (fun t => RF.atom (sp _ t)) (undN_free (lenA as) (openA (free y)) 0 y rfl)
theorem open_fit (as : Args) (y : Nat) (ψ : RF) : rat y (fitF as ψ) = Coex as (lett as y) ψ := by
  show rapply _ (allN as _) = _
  rw [apply_allN]
  show allN as (.iff (rapply _ (cv as)) (rapply _ (lN as ψ))) = _
  rw [open_cv, open_lN]
/-- Substitution inside "φ!x .≡ₓ. ψx". -/
theorem fit_under (as : Args) (s : Action) (p : RF) : rapply (under s) (fitF as p) = fitF as (rapply (undN (lenA as) s) p) := by
  show rapply _ (allN as _) = _
  rw [apply_allN]
  let e : Action := ⟨fun z => liftT (s.name z), fun i => liftT (s.idx i)⟩
  have h : Then weak (under s) e := ⟨fun _ => rfl, fun _ => rfl⟩
  have j : Then s weak e := ⟨fun _ => act_weak' _, fun _ => act_weak' _⟩
  have a1 : rapply (undN (lenA as) (under s)) (cv as) = cv as := by
    show RF.atom (act _ _) = _
    rw [act_sp _ _ _ fun _ h => undN_lt _ h]
    exact congrArg (fun t => RF.atom (sp _ t)) (undN_bound (lenA as) (under s) 0 0 rfl)
  show allN as (.iff (rapply _ (cv as)) (rapply _ (lN as p))) = _
  rw [a1, (rapply_then (then_undN (lenA as) h)).trans (rapply_then (then_undN (lenA as) j)).symm]
theorem apply_Cl0 (as : Args) (s : Action) (p f : RF) : rapply s (Cl0 as p f) = Cl0 as (rapply (undN (lenA as) s) p) (rapply (under s) f) := by
  show RF.ex _ (.conj (rapply (under _) (fitF as p)) _) = _
  rw [fit_under]
theorem apply_lN (as : Args) (s : Action) (p : RF) : rapply (undN (lenA as) (under s)) (lN as p) = lN as (rapply (undN (lenA as) s) p) := by
  let e : Action := ⟨fun z => liftT (s.name z), fun i => liftT (s.idx i)⟩
  have h : Then weak (under s) e := ⟨fun _ => rfl, fun _ => rfl⟩
  have j : Then s weak e := ⟨fun _ => act_weak' _, fun _ => act_weak' _⟩
  exact (rapply_then (then_undN (lenA as) h)).trans (rapply_then (then_undN (lenA as) j)).symm
theorem open_Cl0 (as : Args) (g : Nat) (p f : RF) : rapply (openA (free g)) (Cl0 as p f) = Cl0 as (rapply (undN (lenA as) (openA (free g))) p) (rapply (under (openA (free g))) f) := by
  show RF.ex _ (.conj (rapply (under _) (fitF as p)) _) = _
  rw [fit_under]
theorem open_Eq (as : Args) (g : Nat) (χ : RF) : rat g (Cl0 as (lN as χ) (identT (cl as) (bound 1) (bound 0))) = Cl0 as χ (identT (cl as) (free g) (bound 0)) := by
  show rapply _ _ = _
  rw [open_Cl0, open_lN, r_ident]; rfl
/-- g{ẑ(φ!z)} with φ the name g. -/
theorem open_clv (as : Args) (g : Nat) (f : RF) : rat g (cel (clv as (.base f))) = Cl0 as (lett as g) f := by
  show rat g (cel (.cls as (.base (cv as)) (.base (lift1 f)))) = _
  rw [p20_1]
  show rapply _ _ = _
  rw [open_Cl0, open_cv, open_lift1]

/-! ## 3. The first set -/

section Props
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ χ φ : RF} {f : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ) (hφ : TY G (pushN as rnil) φ) (hf : TY G (rpush (cl as) rnil) f)
theorem q_lett {y : Nat} (hy : G y = some (cl as)) : TY G (pushN as rnil) (lett as y) := ⟨_, sp_has as (.var hy)⟩
theorem ok_same {p q : RF} (pa : PredicativeA as) (h : TY G (pushN as rnil) p) (k : TY G (pushN as rnil) q) : OK G (Coex as p q) := q_co pa h k
theorem q_Cl0 {B : RCtx} {p r : RF} (pa : PredicativeA as) (h : TY G (pushN as B) p) (k : TY G (rpush (cl as) B) r) : TY G B (Cl0 as p r) := ⟨cl_pred pa, q_fit pa h, k⟩
theorem q_idb {g : Nat} (pa : PredicativeA as) (hg : G g = some (cl as)) : TY G (rpush (cl as) rnil) (identT (cl as) (free g) (bound 0)) := q_ident (cl_pred pa) (.var hg) (.idx rfl)
theorem q_id2 (pa : PredicativeA as) : TY G (rpush (cl as) (rpush (cl as) rnil)) (identT (cl as) (bound 1) (bound 0)) := q_ident (cl_pred pa) (.idx rfl) (.idx rfl)
theorem ok_Eq0 (pa : PredicativeA as) (h : TY G (pushN as rnil) ψ) (k : TY G (pushN as rnil) χ) : OK G (Eq0 as ψ χ) := q_Cl0 pa h (q_Cl0 pa (q_lN k _) (q_id2 pa))
include rich cc pa
omit cc in
/-- ∗20·1 used to open f{ẑ(ψz)}: ∗10·11·23 and ∗10·24. -/
theorem cl_E {C : RF} (hC : OK G C) (hp : TY G (pushN as rnil) ψ) (hf : TY G (rpush (cl as) rnil) f)
    (d : ∀ g, G g = some (cl as) → Pr G Ax (.imp (.conj (Coex as (lett as g) ψ) (rat g f)) C)) : Pr G Ax (.imp (Cl0 as ψ f) C) :=
  exE rich (cl_pred pa) hC (u := .conj (fitF as ψ) f) ⟨q_fit pa hp, hf⟩ fun g hg => by
    show Pr G Ax (.imp (.conj (rat g (fitF as ψ)) (rat g f)) C)
    rw [open_fit]; exact d g hg
omit rich cc in
theorem cl_I (hp : TY G (pushN as rnil) ψ) (hf : TY G (rpush (cl as) rnil) f) {g : Nat} (hg : G g = some (cl as)) :
    Pr G Ax (.imp (.conj (Coex as (lett as g) ψ) (rat g f)) (Cl0 as ψ f)) := by
  have k := QTrace.exI (Ax := Ax) hg (u := .conj (fitF as ψ) f) ⟨q_fit pa hp, hf⟩ (cl_pred pa)
  have k : Pr G Ax (.imp (.conj (rat g (fitF as ψ)) (rat g f)) (Cl0 as ψ f)) := k
  rw [open_fit] at k; exact k
include hψ
/-- ∗12·1 at ψ in the form (∃φ) . φ!x ≡ₓ ψx, by ∗10·32. -/
theorem red_some (r : RedAt G Ax as ψ) {C : RF} (hC : OK G C) (d : ∀ g, G g = some (cl as) → Pr G Ax (.imp (Coex as (lett as g) ψ) C)) : Pr G Ax C := by
  have r := qtrace_predicative.mpr r
  have t : TY G (rpush (cl as) rnil) (allN as (.iff (lN as ψ) (cv as))) := allN_q pa ⟨⟨q_lN hψ _, cv_typed as _⟩, cv_typed as _, q_lN hψ _⟩
  refine .mp r (exE rich (cl_pred pa) hC t fun g hg => ?_)
  have e : rat g (allN as (.iff (lN as ψ) (cv as))) = Coex as ψ (lett as g) := by
    show rapply _ (allN as _) = _
    rw [apply_allN]
    show allN as (.iff (rapply _ (lN as ψ)) (rapply _ (cv as))) = _
    rw [open_cv, open_lN]
  rw [e]
  have l := q_lett hg
  have o1 := ok_same pa hψ l; have o2 := ok_same pa l hψ
  exact line [sm_symm (Ax := Ax) rich cc pa hψ l, d g hg]
include hχ
omit rich in
/-- Two uses of ∗20·1 for ẑ(ψz) = ẑ(χz). -/
theorem eq_I {g h : Nat} (hg : G g = some (cl as)) (hh : G h = some (cl as)) : Pr G Ax (.imp (.conj (Coex as (lett as g) ψ) (.conj (Coex as (lett as h) χ) (ident' (cl as) g h))) (Eq0 as ψ χ)) := by
  have ti := q_idb pa hg
  have k1 := cl_I (Ax := Ax) pa hψ (q_Cl0 pa (q_lN hχ _) (q_id2 pa)) hg
  rw [open_Eq] at k1
  have k2 := cl_I (Ax := Ax) pa hχ ti hh
  have e : rat h (identT (cl as) (free g) (bound 0)) = ident' (cl as) g h := by show rapply _ _ = _; rw [r_ident]; rfl
  rw [e] at k2
  have o1 := ok_same pa (q_lett hg) hψ; have o2 := ok_same pa (q_lett hh) hχ
  have o3 : OK G (ident' (cl as) g h) := q_ident (cl_pred pa) (.var hg) (.var hh)
  have o4 := ok_Eq0 pa hψ hχ
  have o5 : OK G (Cl0 as χ (identT (cl as) (free g) (bound 0))) := q_Cl0 pa hχ ti
  exact line [k1, k2]
theorem eq_E {C : RF} (hC : OK G C) (d : ∀ g h, G g = some (cl as) → G h = some (cl as) → Pr G Ax (.imp (.conj (Coex as (lett as g) ψ) (.conj (Coex as (lett as h) χ) (ident' (cl as) g h))) C)) : Pr G Ax (.imp (Eq0 as ψ χ) C) := by
  refine cl_E rich pa hC hψ (q_Cl0 pa (q_lN hχ _) (q_id2 pa)) fun g hg => ?_
  rw [open_Eq]
  have o1 := ok_same pa (q_lett hg) hψ
  have o5 : OK G (Cl0 as χ (identT (cl as) (free g) (bound 0))) := q_Cl0 pa hχ (q_idb pa hg)
  have k := cl_E (Ax := Ax) rich pa (C := .imp (Coex as (lett as g) ψ) C) ⟨o1, hC⟩ hχ (q_idb pa hg) fun h hh => by
    have e : rat h (identT (cl as) (free g) (bound 0)) = ident' (cl as) g h := by show rapply _ _ = _; rw [r_ident]; rfl
    rw [e]
    have o2 := ok_same pa (q_lett hh) hχ
    have o3 : OK G (ident' (cl as) g h) := q_ident (cl_pred pa) (.var hg) (.var hh)
    exact line [d g h hg hh]
  exact line [k]

/-- **∗20·11** [∗4·86 . ∗4·36 . ∗10·281 . ∗20·1]. -/
theorem p20_11 (hf : TY G (rpush (cl as) rnil) f) : Pr G Ax (.imp (Coex as ψ χ) (.iff (Cl0 as ψ f) (Cl0 as χ f))) := by
  have oH := ok_same pa hψ hχ
  refine ex_iffC rich cc (cl_pred pa) oH (u := .conj (fitF as ψ) f) (w := .conj (fitF as χ) f) ⟨q_fit pa hψ, hf⟩ ⟨q_fit pa hχ, hf⟩ fun g hg => ?_
  show Pr G Ax (.imp _ (.iff (.conj (rat g (fitF as ψ)) (rat g f)) (.conj (rat g (fitF as χ)) (rat g f))))
  rw [open_fit, open_fit]
  have l := q_lett hg
  have o1 := ok_same pa l hψ; have o2 := ok_same pa l hχ; have o3 := qrat_ok hg hf
  -- ∗4·86
  have l1 := sm_trans (Ax := Ax) rich cc pa l hψ hχ
  have l2 := sm_trans (Ax := Ax) rich cc pa l hχ hψ
  have l3 := sm_symm (Ax := Ax) rich cc pa hψ hχ
  have o4 := ok_same pa hχ hψ
  exact line [l1, l2, l3]
/-- **∗20·13** [∗12·1 . ∗10·321 . ∗13·195 . ∗20·1]. -/
theorem p20_13 (r : RedAt G Ax as ψ) : Pr G Ax (.imp (Coex as ψ χ) (Eq0 as ψ χ)) := by
  have oH := ok_same pa hψ hχ; have oE := ok_Eq0 pa hψ hχ
  refine red_some rich cc pa hψ r ⟨oH, oE⟩ fun g hg => ?_
  have l := q_lett hg
  have o1 := ok_same pa l hψ; have o2 := ok_same pa l hχ
  have o3 : OK G (ident' (cl as) g g) := q_ident (cl_pred pa) (.var hg) (.var hg)
  -- ∗10·321: φ!x ≡ₓ ψx . φ!x ≡ₓ χx, with the same φ
  have l1 := sm_trans (Ax := Ax) rich cc pa l hψ hχ
  -- ∗13·195: φ = φ
  exact line [l1, eq_I (Ax := Ax) cc pa hψ hχ hg hg, q_refl (Ax := Ax) rich (cl_pred pa) hg]
/-- **∗20·14** [∗20·1 . ∗13·195 . ∗10·322]; ∗13·101 is used at "ψx .≡ₓ. φ!x", of φ. -/
theorem p20_14 (sb : HSubs G Ax (cl as) (fitF as ψ)) : Pr G Ax (.imp (Eq0 as ψ χ) (Coex as ψ χ)) := by
  have oH := ok_same pa hψ hχ
  refine eq_E rich cc pa hψ hχ oH fun g h hg hh => ?_
  have l := q_lett hg; have l' := q_lett hh
  have o1 := ok_same pa l hψ; have o2 := ok_same pa l' hψ; have o4 := ok_same pa l' hχ; have o5 := ok_same pa hψ l'
  have o3 : OK G (ident' (cl as) g h) := q_ident (cl_pred pa) (.var hg) (.var hh)
  have k := qtrace_predicative.mpr (sb hg hh)
  have k : Pr G Ax (.imp (ident' (cl as) g h) (.imp (rat g (fitF as ψ)) (rat h (fitF as ψ)))) := k
  rw [open_fit, open_fit] at k
  -- ∗10·322
  exact line [k, sm_symm (Ax := Ax) rich cc pa l' hψ, sm_trans (Ax := Ax) rich cc pa hψ l' hχ]
/-- **∗20·15** [∗20·13·14]. -/
theorem p20_15 (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) : Pr G Ax (.iff (Coex as ψ χ) (Eq0 as ψ χ)) := by
  have oH := ok_same pa hψ hχ; have oE := ok_Eq0 pa hψ hχ
  exact line [p20_13 (Ax := Ax) rich cc pa hψ hχ r, p20_14 (Ax := Ax) rich cc pa hψ hχ sb]
/-- **∗20·18** [∗20·11·15]. -/
theorem p20_18 (sb : HSubs G Ax (cl as) (fitF as ψ)) (hf : TY G (rpush (cl as) rnil) f) : Pr G Ax (.imp (Eq0 as ψ χ) (.iff (Cl0 as ψ f) (Cl0 as χ f))) := by
  have oH := ok_same pa hψ hχ; have oE := ok_Eq0 pa hψ hχ
  have o1 : OK G (Cl0 as ψ f) := q_Cl0 pa hψ hf
  have o2 : OK G (Cl0 as χ f) := q_Cl0 pa hχ hf
  exact line [p20_11 (Ax := Ax) rich cc pa hψ hχ hf, p20_14 (Ax := Ax) rich cc pa hψ hχ sb]
/-- **∗20·21** [∗20·15 . ∗10·32]. So demonstrated it asks for ∗12·1 at φ and at ψ; `g_21`
    does without. -/
theorem p20_21 (r : RedAt G Ax as ψ) (r' : RedAt G Ax as χ) (sb : HSubs G Ax (cl as) (fitF as ψ)) (sb' : HSubs G Ax (cl as) (fitF as χ)) : Pr G Ax (.iff (Eq0 as ψ χ) (Eq0 as χ ψ)) := by
  have oH := ok_same pa hψ hχ; have oE := ok_Eq0 pa hψ hχ; have oH' := ok_same pa hχ hψ; have oE' := ok_Eq0 pa hχ hψ
  exact line [p20_15 (Ax := Ax) rich cc pa hψ hχ r sb, p20_15 (Ax := Ax) rich cc pa hχ hψ r' sb', sm_symm (Ax := Ax) rich cc pa hψ hχ, sm_symm (Ax := Ax) rich cc pa hχ hψ]
omit hχ
/-- **∗20·2** [∗20·15 . ∗4·2 . ∗10·11]. -/
theorem p20_2 (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) : Pr G Ax (Eq0 as ψ ψ) := by
  have oH := ok_same pa hψ hψ; have oE := ok_Eq0 pa hψ hψ
  exact line [p20_15 (Ax := Ax) rich cc pa hψ hψ r sb, sm_refl (Ax := Ax) rich pa hψ]
/-- **∗20·12** [∗20·11 . ∗12·1]. -/
theorem p20_12 (r : RedAt G Ax as ψ) (hf : TY G (rpush (cl as) rnil) f) : Pr G Ax (.ex (cl as) (.conj (fitF as ψ) (.iff (Cl0 as (lN as ψ) (lift1 f)) (cel (clv as (.base f)))))) := by
  have te : TY G (rpush (cl as) rnil) (cel (clv as (.base f))) := cel_typed (t_clv (f := .base f) pa hf)
  have t1 : TY G (rpush (cl as) rnil) (Cl0 as (lN as ψ) (lift1 f)) := q_Cl0 pa (q_lN hψ _) (q_lift hf _)
  have t : TY G (rpush (cl as) rnil) (.conj (fitF as ψ) (.iff (Cl0 as (lN as ψ) (lift1 f)) (cel (clv as (.base f))))) := ⟨q_fit pa hψ, ⟨t1, te⟩, te, t1⟩
  have oP : OK G (.ex (cl as) (.conj (fitF as ψ) (.iff (Cl0 as (lN as ψ) (lift1 f)) (cel (clv as (.base f)))))) := ⟨cl_pred pa, t⟩
  refine red_some rich cc pa hψ r oP fun g hg => ?_
  have k := QTrace.exI (Ax := Ax) hg t (cl_pred pa)
  have k : Pr G Ax (.imp (.conj (rat g (fitF as ψ)) (.iff (rapply (openA (free g)) (Cl0 as (lN as ψ) (lift1 f))) (rat g (cel (clv as (.base f)))))) _) := k
  rw [open_fit, open_Cl0, open_lN, open_lift1, open_clv] at k
  have l := q_lett hg
  have o1 := ok_same pa l hψ
  have o2 : OK G (Cl0 as ψ f) := q_Cl0 pa hψ hf
  have o3 : OK G (Cl0 as (lett as g) f) := q_Cl0 pa l hf
  exact line [k, p20_11 (Ax := Ax) rich cc pa l hψ hf]
/-- **∗20·16** [∗20·12]. -/
theorem p20_16 (r : RedAt G Ax as ψ) (hf : TY G (rpush (cl as) rnil) f) : Pr G Ax (.ex (cl as) (.iff (Cl0 as (lN as ψ) (lift1 f)) (cel (clv as (.base f))))) := by
  have te : TY G (rpush (cl as) rnil) (cel (clv as (.base f))) := cel_typed (t_clv (f := .base f) pa hf)
  have t1 : TY G (rpush (cl as) rnil) (Cl0 as (lN as ψ) (lift1 f)) := q_Cl0 pa (q_lN hψ _) (q_lift hf _)
  refine .mp (p20_12 rich cc pa hψ r hf) (ex_imp rich cc (cl_pred pa) ⟨q_fit pa hψ, ⟨t1, te⟩, te, t1⟩ (w := .iff _ _) ⟨⟨t1, te⟩, te, t1⟩ fun g hg => ?_)
  have o1 := qrat_ok hg (q_fit pa hψ); have o2 := qrat_ok hg te; have o3 := qrat_ok hg t1
  show Pr G Ax (.imp (.conj (rat g (fitF as ψ)) (.iff (rat g (Cl0 as (lN as ψ) (lift1 f))) (rat g (cel (clv as (.base f)))))) (.iff (rat g (Cl0 as (lN as ψ) (lift1 f))) (rat g (cel (clv as (.base f))))))
  exact line []
/-- **∗20·17** [∗20·16 . ∗10·1]. -/
theorem p20_17 (r : RedAt G Ax as ψ) (hf : TY G (rpush (cl as) rnil) f) : Pr G Ax (.imp (.all (cl as) (cel (clv as (.base f)))) (Cl0 as ψ f)) := by
  have te : TY G (rpush (cl as) rnil) (cel (clv as (.base f))) := cel_typed (t_clv (f := .base f) pa hf)
  have t1 : TY G (rpush (cl as) rnil) (Cl0 as (lN as ψ) (lift1 f)) := q_Cl0 pa (q_lN hψ _) (q_lift hf _)
  have o1 : OK G (.all (cl as) (cel (clv as (.base f)))) := ⟨cl_pred pa, te⟩
  have o2 : OK G (Cl0 as ψ f) := q_Cl0 pa hψ hf
  refine .mp (p20_16 rich cc pa hψ r hf) (exE rich (cl_pred pa) ⟨o1, o2⟩ ⟨⟨t1, te⟩, te, t1⟩ fun g hg => ?_)
  show Pr G Ax (.imp (.iff (rapply (openA (free g)) (Cl0 as (lN as ψ) (lift1 f))) (rat g (cel (clv as (.base f))))) _)
  rw [open_Cl0, open_lN, open_lift1]
  have k := QTrace.inst (Ax := Ax) hg te (cl_pred pa)
  have o3 := qrat_ok hg te
  exact line [k]
/-- "(∃φ) . ẑ(ψz) = ẑ(φ!z)". -/
abbrev someEq (as : Args) (ψ : RF) : RF := .ex (cl as) (cel (eqC as (lN as ψ) (cv as)))
omit rich cc pa hψ in
theorem open_someEq (as : Args) (g : Nat) (ψ : RF) : rat g (cel (eqC as (lN as ψ) (cv as))) = Eq0 as ψ (lett as g) := by
  refine (cel_apply (eqC as (lN as ψ) (cv as)) (openA (free g))).symm.trans ?_
  show cel (.cls as (.base (rapply _ (lN as ψ))) (.cls as (.base (rapply (undN (lenA as) (under (openA (free g)))) (lN as (cv as)))) (.base (rapply (under (under _)) (identT _ _ _))))) = _
  have e : rapply (undN (lenA as) (under (openA (free g)))) (lN as (cv as)) = lN as (rapply (undN (lenA as) (openA (free g))) (cv as)) := by
    let e : Action := ⟨fun z => liftT ((openA (free g)).name z), fun i => liftT ((openA (free g)).idx i)⟩
    have h : Then weak (under (openA (free g))) e := ⟨fun _ => rfl, fun _ => rfl⟩
    have j : Then (openA (free g)) weak e := ⟨fun _ => act_weak' _, fun _ => act_weak' _⟩
    exact (rapply_then (then_undN (lenA as) h)).trans (rapply_then (then_undN (lenA as) j)).symm
  rw [e, open_lN, open_cv, r_ident]
  exact cel_eqC as ψ (lett as g)
/-- **∗20·151** [∗20·15 . ∗10·11·28 . ∗12·1]. -/
theorem p20_151 (r : RedAt G Ax as ψ) : Pr G Ax (someEq as ψ) := by
  have t : TY G (rpush (cl as) rnil) (cel (eqC as (lN as ψ) (cv as))) := cel_typed (t_eqC pa (q_lN hψ _) (cv_typed as _))
  have oP : OK G (someEq as ψ) := ⟨cl_pred pa, t⟩
  refine red_some rich cc pa hψ r oP fun g hg => ?_
  have k := QTrace.exI (Ax := Ax) hg t (cl_pred pa)
  rw [open_someEq] at k
  have l := q_lett hg
  have o1 := ok_same pa l hψ; have o2 := ok_same pa hψ l; have o3 := ok_Eq0 pa hψ l
  exact line [k, p20_13 (Ax := Ax) rich cc pa hψ l r, sm_symm (Ax := Ax) rich cc pa l hψ]
include hχ hφ
/-- **∗20·22** [∗20·15 . ∗10·301]. -/
theorem p20_22 (r : RedAt G Ax as φ) (sb : HSubs G Ax (cl as) (fitF as φ)) (sb' : HSubs G Ax (cl as) (fitF as ψ)) :
    Pr G Ax (.imp (.conj (Eq0 as φ ψ) (Eq0 as ψ χ)) (Eq0 as φ χ)) := by
  have o1 := ok_same pa hφ hψ; have o2 := ok_same pa hψ hχ; have o3 := ok_same pa hφ hχ
  have e1 := ok_Eq0 pa hφ hψ; have e2 := ok_Eq0 pa hψ hχ; have e3 := ok_Eq0 pa hφ hχ
  exact line [p20_14 (Ax := Ax) rich cc pa hφ hψ sb, p20_14 (Ax := Ax) rich cc pa hψ hχ sb', sm_trans (Ax := Ax) rich cc pa hφ hψ hχ, p20_13 (Ax := Ax) rich cc pa hφ hχ r]
/-- **∗20·23** [∗20·21·22]. -/
theorem p20_23 (r : RedAt G Ax as φ) (r' : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as φ)) (sb' : HSubs G Ax (cl as) (fitF as ψ)) :
    Pr G Ax (.imp (.conj (Eq0 as φ ψ) (Eq0 as φ χ)) (Eq0 as ψ χ)) := by
  have e1 := ok_Eq0 pa hφ hψ; have e2 := ok_Eq0 pa hψ hφ; have e3 := ok_Eq0 pa hφ hχ; have e4 := ok_Eq0 pa hψ hχ
  exact line [p20_21 (Ax := Ax) rich cc pa hφ hψ r r' sb sb', p20_22 (Ax := Ax) rich cc pa hφ hχ hψ r' sb' sb]
/-- **∗20·24** [∗20·21·22]. -/
theorem p20_24 (r : RedAt G Ax as φ) (r' : RedAt G Ax as ψ) (r'' : RedAt G Ax as χ) (sb : HSubs G Ax (cl as) (fitF as φ)) (sb' : HSubs G Ax (cl as) (fitF as ψ)) (sb'' : HSubs G Ax (cl as) (fitF as χ)) :
    Pr G Ax (.imp (.conj (Eq0 as ψ φ) (Eq0 as χ φ)) (Eq0 as ψ χ)) := by
  have e1 := ok_Eq0 pa hψ hφ; have e2 := ok_Eq0 pa hχ hφ; have e3 := ok_Eq0 pa hφ hχ; have e4 := ok_Eq0 pa hψ hχ
  exact line [p20_21 (Ax := Ax) rich cc pa hφ hχ r r'' sb sb'', p20_22 (Ax := Ax) rich cc pa hφ hχ hψ r' sb' sb]
end Props

/-! ## 4. Membership -/

section Three
variable {a b : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) {ψ : RF}
/-- **∗20·3**, the five printed lines [∗20·1 . (∗20·02) . ∗10·43 . ∗10·35 . ∗12·1]. ∗12·1 enters in
    the last alone, and says there that some φ!ẑ has the extension of ψ. -/
structure Lines3 (G : RCtx) (Ax : RF → Prop) (as : Args) (m s ψx : RF) (ψ : RF) (at' : Nat → RF) : Prop where
  /-- x ∈ ẑ(ψz) .≡ : (∃φ) : ψy ≡ φ!y : φ!x -/
  two : HTrace G Ax (.iff m s)
  /-- ψy ≡ φ!y . φ!x .≡. ψy ≡ φ!y . ψx, for every φ -/
  three : ∀ g, G g = some (cl as) → HTrace G Ax (.iff (.conj (Coex as (lett as g) ψ) (at' g)) (.conj (Coex as (lett as g) ψ) ψx))
  /-- (∃φ) : ψy ≡ φ!y : ψx .≡ : (∃φ) : ψy ≡ φ!y :. ψx -/
  four : HTrace G Ax (.iff (.ex (cl as) (.conj (fitF as ψ) (rshift ψx))) (.conj (.ex (cl as) (fitF as ψ)) ψx))
  /-- the last line -/
  five : HTrace G Ax (.iff m ψx)
include rich cc
/-- The common form: `at'` is the value of φ at the arguments, ψx that of ψ. -/
theorem lines3 {as : Args} (pas : PredicativeA as) (hψ : TY G (pushN as rnil) ψ) {u : RF} {ψx : RF} (hu : TY G (rpush (cl as) rnil) u) (hx : OK G ψx)
    (inst : ∀ g, G g = some (cl as) → Pr G Ax (.imp (Coex as (lett as g) ψ) (.iff (rat g u) ψx))) (r : RedAt G Ax as ψ) :
    Lines3 G Ax as (Cl0 as ψ u) (Cl0 as ψ u) ψx ψ (fun g => rat g u) := by
  have o1 : OK G (Cl0 as ψ u) := q_Cl0 pas hψ hu
  have ts : TY G (rpush (cl as) rnil) (.conj (fitF as ψ) (rshift ψx)) := ⟨q_fit pas hψ, q_shift hx _⟩
  have o2 : OK G (.ex (cl as) (.conj (fitF as ψ) (rshift ψx))) := ⟨cl_pred pas, ts⟩
  have o3 : OK G (.ex (cl as) (fitF as ψ)) := ⟨cl_pred pas, q_fit pas hψ⟩
  have three : ∀ g, G g = some (cl as) → Pr G Ax (.iff (.conj (Coex as (lett as g) ψ) (rat g u)) (.conj (Coex as (lett as g) ψ) ψx)) := fun g hg => by
    have o4 := ok_same pas (q_lett hg) hψ; have o5 := qrat_ok hg hu
    exact line [inst g hg]
  -- ∗10·281 at (3)
  have l3 : Pr G Ax (.iff (Cl0 as ψ u) (.ex (cl as) (.conj (fitF as ψ) (rshift ψx)))) := ex_iff rich cc (cl_pred pas) ⟨q_fit pas hψ, hu⟩ ts fun g hg => by
    show Pr G Ax (.iff (.conj (rat g (fitF as ψ)) (rat g u)) (.conj (rat g (fitF as ψ)) (rat g (rshift ψx))))
    rw [open_fit, ratShift]; exact three g hg
  -- ∗10·35
  have f1 : Pr G Ax (.imp (.ex (cl as) (.conj (fitF as ψ) (rshift ψx))) (.conj (.ex (cl as) (fitF as ψ)) ψx)) := exE rich (cl_pred pas) ⟨o3, hx⟩ ts fun g hg => by
    have k := QTrace.exI (Ax := Ax) hg (q_fit pas hψ) (cl_pred pas)
    show Pr G Ax (.imp (.conj (rat g (fitF as ψ)) (rat g (rshift ψx))) _)
    rw [ratShift]
    have o4 := qrat_ok hg (q_fit pas hψ)
    exact line [k]
  have f2 : Pr G Ax (.imp (.ex (cl as) (fitF as ψ)) (.imp ψx (.ex (cl as) (.conj (fitF as ψ) (rshift ψx))))) := exE rich (cl_pred pas) ⟨hx, o2⟩ (q_fit pas hψ) fun g hg => by
    have k := QTrace.exI (Ax := Ax) hg ts (cl_pred pas)
    have k : Pr G Ax (.imp (.conj (rat g (fitF as ψ)) (rat g (rshift ψx))) (.ex (cl as) (.conj (fitF as ψ) (rshift ψx)))) := k
    rw [ratShift] at k
    have o4 := qrat_ok hg (q_fit pas hψ)
    exact line [k]
  have four : Pr G Ax (.iff (.ex (cl as) (.conj (fitF as ψ) (rshift ψx))) (.conj (.ex (cl as) (fitF as ψ)) ψx)) := line [f1, f2]
  -- ∗12·1
  have some : Pr G Ax (.ex (cl as) (fitF as ψ)) := red_some rich cc pas hψ r o3 fun g hg => by
    have k := QTrace.exI (Ax := Ax) hg (q_fit pas hψ) (cl_pred pas)
    rw [open_fit] at k; exact k
  have five : Pr G Ax (.iff (Cl0 as ψ u) ψx) := line [l3, four, some]
  have two : Pr G Ax (.iff (Cl0 as ψ u) (Cl0 as ψ u)) := line []
  exact ⟨qtrace_predicative.mp two, fun g hg => qtrace_predicative.mp (three g hg), qtrace_predicative.mp four, qtrace_predicative.mp five⟩
end Three

section Pilots
variable {a b : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) {ψ : RF}
include rich cc pa
/-- **CC-111. ∗20·3 at a name x**, p. 203. -/
theorem p20_3 (hψ : TY G (rpush a rnil) ψ) {x : Nat} (hx : G x = some a) (r : RedAt G Ax (A1 a) ψ) :
    Lines3 G Ax (A1 a) (cel (mem1 a ψ (free x))) (Cl0 (A1 a) ψ (.atom (app (bound 0) (free x)))) (rat x ψ) ψ (fun g => .atom (app (free g) (free x))) :=
  lines3 (as := A1 a) rich cc (pa1 pa) hψ (u := .atom (app (bound 0) (free x))) ⟨_, .ap (.idx rfl) (.var hx)⟩ (qrat_ok hx hψ) (fun g hg => by
    have t : TY G (rpush a rnil) (.iff (lett (A1 a) g) ψ) := ⟨⟨q_lett hg, hψ⟩, hψ, q_lett hg⟩
    exact .inst (Ax := Ax) hx t pa) r
include pb
/-- **CC-115. ∗21·3 at names x, y**, p. 214 [∗21·1·02 . ∗10·43·35 . ∗12·11]: the same lines, with
    ∗12·11 for ∗12·1 and ∗11·1 for ∗10·1. ∗12·1 is not used. -/
theorem p21_3 (hψ : TY G (rpush b (rpush a rnil)) ψ) {x y : Nat} (hx : G x = some a) (hy : G y = some b) (r : RedAt G Ax (A2 a b) ψ) :
    Lines3 G Ax (A2 a b) (cel (.cls (A2 a b) (.base ψ) (.base (.atom (app (app (bound 0) (free x)) (free y)))))) (Cl0 (A2 a b) ψ (.atom (app (app (bound 0) (free x)) (free y)))) (rat2 x y ψ) ψ
      (fun g => .atom (app (app (free g) (free x)) (free y))) :=
  lines3 (as := A2 a b) rich cc (pa2 pa pb) hψ (u := .atom (app (app (bound 0) (free x)) (free y))) ⟨_, .ap (.ap (.idx rfl) (.var hx)) (.var hy)⟩ (ok_at2 hψ hx hy) (fun g hg => by
    have t : TY G (rpush b (rpush a rnil)) (.iff (lett (A2 a b) g) ψ) := ⟨⟨q_lett (as := A2 a b) hg, hψ⟩, hψ, q_lett (as := A2 a b) hg⟩
    exact at_two cc pa pb t hx hy) r
omit pb
/-- ∗20·3 for all x, by ∗10·11. -/
theorem p20_3all (hψ : TY G (rpush a rnil) ψ) (r : RedAt G Ax (A1 a) ψ) : Pr G Ax (Coex (A1 a) (inC (A1 a) ψ) ψ) :=
  gen0 rich pa fun x hx => by
    have k := qtrace_predicative.mpr (p20_3 rich cc pa hψ hx r).five
    have e : rat x (inC (A1 a) ψ) = Cl0 (A1 a) ψ (.atom (app (bound 0) (free x))) := by
      rw [show inC (A1 a) ψ = Cl0 (A1 a) (lN (A1 a) ψ) (.atom (app (bound 0) (bound 1))) from p20_1 _ _ _]
      exact (apply_Cl0 _ _ _ _).trans (by rw [open_lN]; rfl)
    show Pr G Ax (.iff (rat x (inC (A1 a) ψ)) (rat x ψ))
    rw [e]; exact k
include pb
/-- ∗21·3 for all x and y, by ∗11·11. -/
theorem p21_3all (hψ : TY G (rpush b (rpush a rnil)) ψ) (r : RedAt G Ax (A2 a b) ψ) : Pr G Ax (Coex (A2 a b) (inC (A2 a b) ψ) ψ) :=
  gen0 rich pa fun x hx => gen0 (u := rapply (under (openA (free x))) (.iff (inC (A2 a b) ψ) ψ)) rich pb fun y hy => by
    have k := qtrace_predicative.mpr (p21_3 rich cc pa pb hψ hx hy r).five
    have e : rat2 x y (inC (A2 a b) ψ) = Cl0 (A2 a b) ψ (.atom (app (app (bound 0) (free x)) (free y))) := by
      rw [show inC (A2 a b) ψ = Cl0 (A2 a b) (lN (A2 a b) (lN (A2 a b) ψ)) (.atom (app (app (bound 0) (bound 2)) (bound 1))) from p20_1 _ _ _]
      show rapply _ (rapply _ _) = _
      rw [apply_Cl0, apply_Cl0, apply_lN, open_lN, open_lN]; rfl
    show Pr G Ax (.iff (rat2 x y (inC (A2 a b) ψ)) (rat2 x y ψ))
    rw [e]; exact k
end Pilots

section Four
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ χ φ : RF} {f : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ) (hφ : TY G (pushN as rnil) φ)
  (three : Pr G Ax (Coex as (inC as ψ) ψ)) (three' : Pr G Ax (Coex as (inC as χ) χ))
include rich cc pa hψ three
/-- **∗20·32, and ∗20·42** [∗20·3·15]. ∗20·3 is a hypothesis here, being proved above for one and for
    two arguments. As printed the route takes ∗12·1 at "x ∈ ẑ(φz)"; `m_32` takes it at φ. -/
theorem p20_32 (r' : RedAt G Ax as (inC as ψ)) : Pr G Ax (Eq0 as (inC as ψ) ψ) := by
  have t := in_typed pa hψ
  have o1 := ok_same pa t hψ; have o2 := ok_Eq0 pa t hψ
  exact line [three, p20_13 (Ax := Ax) rich cc pa t hψ r']
include hχ
/-- **∗20·33** [∗20·31 . ∗20·3]. -/
theorem p20_33 (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) : Pr G Ax (.iff (Eq0 as ψ χ) (Coex as (inC as ψ) χ)) := by
  have t := in_typed pa hψ
  have o1 := ok_same pa t hψ; have o2 := ok_same pa hψ hχ; have o3 := ok_same pa t hχ; have o4 := ok_Eq0 pa hψ hχ; have o5 := ok_same pa hψ t
  exact line [three, p20_15 (Ax := Ax) rich cc pa hψ hχ r sb, sm_symm (Ax := Ax) rich cc pa t hψ, sm_trans (Ax := Ax) rich cc pa t hψ hχ, sm_trans (Ax := Ax) rich cc pa hψ t hχ]
include three'
/-- **∗20·31, and ∗20·43** [∗20·15·3]. -/
theorem p20_31 (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) : Pr G Ax (.iff (Eq0 as ψ χ) (Coex as (inC as ψ) (inC as χ))) := by
  have t := in_typed pa hψ; have t' := in_typed pa hχ
  have o1 := ok_same pa t hχ; have o2 := ok_same pa t' hχ; have o3 := ok_same pa t t'; have o4 := ok_Eq0 pa hψ hχ; have o5 := ok_same pa hχ t'
  exact line [three', p20_33 (Ax := Ax) rich cc pa hψ hχ three r sb, sm_symm (Ax := Ax) rich cc pa t' hχ, sm_trans (Ax := Ax) rich cc pa t hχ t', sm_trans (Ax := Ax) rich cc pa t t' hχ]
end Four

/-! ## 5. The rest of the printed routes -/

section Five
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ χ φ : RF} {f g' : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ) (hf : TY G (rpush (cl as) rnil) f) (hg' : TY G (rpush (cl as) rnil) g')
/-- α = ẑ(ψz), α being ẑ(φ!z) with φ the name g. -/
theorem open_eqV (as : Args) (g : Nat) (ψ : RF) : rat g (cel (eqC as (cv as) (lN as ψ))) = Eq0 as (lett as g) ψ := by
  refine (cel_apply (eqC as (cv as) (lN as ψ)) (openA (free g))).symm.trans ?_
  show cel (.cls as (.base (rapply _ (cv as))) (.cls as (.base (rapply (undN (lenA as) (under (openA (free g)))) (lN as (lN as ψ)))) (.base (rapply (under (under _)) (identT _ _ _))))) = _
  rw [apply_lN, open_lN, open_cv, r_ident]
  exact cel_eqC as (lett as g) ψ
include rich cc pa
section
include hψ hχ
/-- **∗20·25** [∗10·1 . ∗20·2 : ∗20·22 : …]. The first step applies ∗10·1 with ẑ(φz) for α, which is
    ∗20·17; done here by the φ!ẑ that ∗12·1 gives. -/
theorem p20_25 (r : RedAt G Ax as ψ) (r' : RedAt G Ax as χ) (sb : ∀ p, TY G (pushN as rnil) p → HSubs G Ax (cl as) (fitF as p)) :
    Pr G Ax (.iff (.all (cl as) (.iff (cel (eqC as (cv as) (lN as ψ))) (cel (eqC as (cv as) (lN as χ))))) (Eq0 as ψ χ)) := by
  have pc := cl_pred pa
  have t1 : TY G (rpush (cl as) rnil) (cel (eqC as (cv as) (lN as ψ))) := cel_typed (t_eqC pa (cv_typed as _) (q_lN hψ _))
  have t2 : TY G (rpush (cl as) rnil) (cel (eqC as (cv as) (lN as χ))) := cel_typed (t_eqC pa (cv_typed as _) (q_lN hχ _))
  have t : TY G (rpush (cl as) rnil) (.iff (cel (eqC as (cv as) (lN as ψ))) (cel (eqC as (cv as) (lN as χ)))) := ⟨⟨t1, t2⟩, t2, t1⟩
  have oA : OK G (.all (cl as) (.iff (cel (eqC as (cv as) (lN as ψ))) (cel (eqC as (cv as) (lN as χ))))) := ⟨pc, t⟩
  have oE := ok_Eq0 pa hψ hχ
  have one : Pr G Ax (.imp (.all (cl as) (.iff (cel (eqC as (cv as) (lN as ψ))) (cel (eqC as (cv as) (lN as χ))))) (Eq0 as ψ χ)) :=
    red_some rich cc pa hψ r ⟨oA, oE⟩ fun g hg => by
      have k := QTrace.inst (Ax := Ax) hg t pc
      have k : Pr G Ax (.imp _ (.iff (rat g (cel (eqC as (cv as) (lN as ψ)))) (rat g (cel (eqC as (cv as) (lN as χ)))))) := k
      rw [open_eqV, open_eqV] at k
      have l := q_lett hg
      have rg : RedAt G Ax as (lett as g) := red_predicative pa rich cc hg
      have o1 := ok_same pa l hψ; have o2 := ok_Eq0 pa l hψ; have o3 := ok_Eq0 pa l hχ
      exact line [k, p20_13 (Ax := Ax) rich cc pa l hψ rg, p20_23 (Ax := Ax) rich cc pa hψ hχ l rg r (sb _ l) (sb _ hψ)]
  have two : Pr G Ax (.imp (Eq0 as ψ χ) (.all (cl as) (.iff (cel (eqC as (cv as) (lN as ψ))) (cel (eqC as (cv as) (lN as χ)))))) :=
    genC rich pc oE t fun g hg => by
      show Pr G Ax (.imp _ (.iff (rat g (cel (eqC as (cv as) (lN as ψ)))) (rat g (cel (eqC as (cv as) (lN as χ))))))
      rw [open_eqV, open_eqV]
      have l := q_lett hg
      have rg : RedAt G Ax as (lett as g) := red_predicative pa rich cc hg
      have o2 := ok_Eq0 pa l hψ; have o3 := ok_Eq0 pa l hχ; have o4 := ok_Eq0 pa hχ hψ
      exact line [p20_22 (Ax := Ax) rich cc pa hψ hχ l rg (sb _ l) (sb _ hψ), p20_22 (Ax := Ax) rich cc pa hχ hψ l rg (sb _ l) (sb _ hχ), p20_21 (Ax := Ax) rich cc pa hψ hχ r r' (sb _ hψ) (sb _ hχ)]
  exact line [one, two]
/-- "f!ẑ(ψz)", f the loose variable, a function of the predicative functions φ!ẑ. -/
abbrev atF (as : Args) (ψ : RF) : RF := Cl0 as (lN as ψ) (.atom (app (bound 1) (bound 0)))
omit rich cc pa hψ hχ in
theorem open_atF (as : Args) (F : Nat) (ψ : RF) : rat F (atF as ψ) = Cl0 as ψ (.atom (app (free F) (bound 0))) := by
  show rapply _ _ = _
  rw [open_Cl0, open_lN]; rfl
/-- **∗20·19** [∗20·18 . ∗10·11·21 : … ∗20·112 . ∗10·1 . ∗4·2 . ∗10·301·32 . ∗20·15 . ∗10·11·23·35 . ∗12·1].
    `red2` is the case of ∗12·1 behind ∗20·112: φ!x ≡ₓ θ!x as a function of φ̂. -/
theorem p20_19 (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) (red2 : ∀ g, G g = some (cl as) → RedAt G Ax (A1 (cl as)) (fitF as (lett as g))) :
    Pr G Ax (.iff (Eq0 as ψ χ) (.all (cl (A1 (cl as))) (.imp (atF as ψ) (atF as χ)))) := by
  have pc := cl_pred pa
  have pP := cl_pred (pa1 pc)
  have a1 : ∀ {p}, TY G (pushN as rnil) p → TY G (rpush (cl (A1 (cl as))) rnil) (atF as p) := fun h => q_Cl0 pa (q_lN h _) ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  have t : TY G (rpush (cl (A1 (cl as))) rnil) (.imp (atF as ψ) (atF as χ)) := ⟨a1 hψ, a1 hχ⟩
  have oE := ok_Eq0 pa hψ hχ
  have oA : OK G (.all (cl (A1 (cl as))) (.imp (atF as ψ) (atF as χ))) := ⟨pP, t⟩
  have one : Pr G Ax (.imp (Eq0 as ψ χ) (.all (cl (A1 (cl as))) (.imp (atF as ψ) (atF as χ)))) := genC rich pP oE t fun F hF => by
    show Pr G Ax (.imp _ (.imp (rat F (atF as ψ)) (rat F (atF as χ))))
    rw [open_atF, open_atF]
    have tF : TY G (rpush (cl as) rnil) (.atom (app (free F) (bound 0))) := ⟨_, .ap (.var hF) (.idx rfl)⟩
    have o1 : OK G (Cl0 as ψ (.atom (app (free F) (bound 0)))) := q_Cl0 pa hψ tF
    have o2 : OK G (Cl0 as χ (.atom (app (free F) (bound 0)))) := q_Cl0 pa hχ tF
    exact line [p20_18 (Ax := Ax) rich cc pa hψ hχ sb tF]
  have two : Pr G Ax (.imp (.all (cl (A1 (cl as))) (.imp (atF as ψ) (atF as χ))) (Eq0 as ψ χ)) := red_some rich cc pa hψ r ⟨oA, oE⟩ fun g hg => by
    have l := q_lett hg
    have tg : TY G (rpush (cl as) rnil) (fitF as (lett as g)) := q_fit pa l
    have o1 := ok_same pa l hψ
    refine red_some rich cc (as := A1 (cl as)) (pa1 pc) tg (red2 g hg) ⟨o1, oA, oE⟩ fun F hF => ?_
    -- F!φ .≡. φ!x ≡ₓ g!x
    have tF : TY G (rpush (cl as) rnil) (.atom (app (free F) (bound 0))) := ⟨_, .ap (.var hF) (.idx rfl)⟩
    have tH : TY G (rpush (cl as) rnil) (.iff (lett (A1 (cl as)) F) (fitF as (lett as g))) := ⟨⟨tF, tg⟩, tg, tF⟩
    have oH : OK G (Coex (A1 (cl as)) (lett (A1 (cl as)) F) (fitF as (lett as g))) := ⟨pc, tH⟩
    have at' : ∀ u, G u = some (cl as) → Pr G Ax (.imp (Coex (A1 (cl as)) (lett (A1 (cl as)) F) (fitF as (lett as g))) (.iff (.atom (app (free F) (free u))) (Coex as (lett as u) (lett as g)))) := fun u hu => by
      have k := QTrace.inst (Ax := Ax) hu tH pc
      have k : Pr G Ax (.imp _ (.iff (.atom (app (free F) (free u))) (rat u (fitF as (lett as g))))) := k
      rw [open_fit] at k; exact k
    have k := QTrace.inst (Ax := Ax) hF t pP
    have k : Pr G Ax (.imp _ (.imp (rat F (atF as ψ)) (rat F (atF as χ)))) := k
    rw [open_atF, open_atF] at k
    have o2 : OK G (Cl0 as ψ (.atom (app (free F) (bound 0)))) := q_Cl0 pa hψ tF
    have o3 : OK G (Cl0 as χ (.atom (app (free F) (bound 0)))) := q_Cl0 pa hχ tF
    have o4 : OK G (.atom (app (free F) (free g))) := ⟨_, .ap (.var hF) (.var hg)⟩
    have o5 := ok_same pa l l
    -- F!ẑ(ψz), by ∗4·2
    have i1 : Pr G Ax (.imp (.conj (Coex as (lett as g) ψ) (.atom (app (free F) (free g)))) (Cl0 as ψ (.atom (app (free F) (bound 0))))) := cl_I (Ax := Ax) pa hψ tF hg
    -- F!ẑ(χz) .⊃. g!x ≡ₓ χx, by ∗10·301·32
    have o6 := ok_same pa l hχ; have o7 := ok_same pa hψ hχ; have o8 := ok_same pa hψ l
    have i2 : Pr G Ax (.imp (Cl0 as χ (.atom (app (free F) (bound 0)))) (.imp (Coex (A1 (cl as)) (lett (A1 (cl as)) F) (fitF as (lett as g))) (Coex as (lett as g) χ))) := cl_E rich pa ⟨oH, o6⟩ hχ tF fun u hu => by
      show Pr G Ax (.imp (.conj _ (.atom (app (free F) (free u)))) _)
      have l' := q_lett hu
      have o9 : OK G (.atom (app (free F) (free u))) := ⟨_, .ap (.var hF) (.var hu)⟩
      have q1 := ok_same pa l' hχ; have q2 := ok_same pa l' l; have q3 := ok_same pa l l'
      exact line [at' u hu, sm_symm (Ax := Ax) rich cc pa l' l, sm_trans (Ax := Ax) rich cc pa l l' hχ]
    exact line [at' g hg, k, i1, i2, sm_refl (Ax := Ax) rich pa l, sm_symm (Ax := Ax) rich cc pa l hψ, sm_trans (Ax := Ax) rich cc pa hψ l hχ, p20_13 (Ax := Ax) rich cc pa hψ hχ r]
  exact line [one, two]
end
include hf
/-- **∗20·6** [(∗20·071) . (∗10·01) . (∗20·07)]. -/
theorem p20_6 : Pr G Ax (.iff (.ex (cl as) (cel (clv as (.base f)))) (.neg (.all (cl as) (.neg (cel (clv as (.base f))))))) := by
  have t : TY G (rpush (cl as) rnil) (cel (clv as (.base f))) := cel_typed (t_clv (f := .base f) pa hf)
  have pc := cl_pred pa
  have t' : TY G (rpush (cl as) rnil) (.neg (cel (clv as (.base f)))) := t
  have o1 : OK G (.ex (cl as) (cel (clv as (.base f)))) := ⟨pc, t⟩
  have o2 : OK G (.all (cl as) (.neg (cel (clv as (.base f))))) := ⟨pc, t⟩
  have k1 : Pr G Ax (.imp (.ex (cl as) (cel (clv as (.base f)))) (.neg (.all (cl as) (.neg (cel (clv as (.base f))))))) := exE rich pc o2 t fun g hg => by
    have k := QTrace.inst (Ax := Ax) hg t' pc
    have k : Pr G Ax (.imp _ (.neg (rat g (cel (clv as (.base f)))))) := k
    have o3 := qrat_ok hg t
    exact line [k]
  have k2 : Pr G Ax (.imp (.neg (.ex (cl as) (cel (clv as (.base f))))) (.all (cl as) (.neg (cel (clv as (.base f)))))) := genC rich pc o1 t' fun g hg => by
    have k := QTrace.exI (Ax := Ax) hg t pc
    have o3 := qrat_ok hg t
    show Pr G Ax (.imp _ (.neg (rat g (cel (clv as (.base f))))))
    exact line [k]
  exact line [k1, k2]
omit rich cc in
/-- **∗20·61** [∗10·1 . (∗20·07)]. -/
theorem p20_61 {y : Nat} (hy : G y = some (cl as)) : Pr G Ax (.imp (.all (cl as) (cel (clv as (.base f)))) (Cl0 as (lett as y) f)) := by
  have k := QTrace.inst (Ax := Ax) hy (cel_typed (t_clv (f := .base f) pa hf)) (cl_pred pa)
  have k : Pr G Ax (.imp _ (rat y (cel (clv as (.base f))))) := k
  rw [open_clv] at k; exact k
include hg'
omit rich in
/-- **∗20·64** [(∗20·07) . ∗10·14]. -/
theorem p20_64 {y : Nat} (hy : G y = some (cl as)) : Pr G Ax (.imp (.conj (.all (cl as) (cel (clv as (.base f)))) (.all (cl as) (cel (clv as (.base g'))))) (.conj (Cl0 as (lett as y) f) (Cl0 as (lett as y) g'))) := by
  have o1 : OK G (.all (cl as) (cel (clv as (.base f)))) := ⟨cl_pred pa, cel_typed (t_clv (f := .base f) pa hf)⟩
  have o2 : OK G (.all (cl as) (cel (clv as (.base g')))) := ⟨cl_pred pa, cel_typed (t_clv (f := .base g') pa hg')⟩
  have o3 : OK G (Cl0 as (lett as y) f) := q_Cl0 pa (q_lett hy) hf
  have o4 : OK G (Cl0 as (lett as y) g') := q_Cl0 pa (q_lett hy) hg'
  exact line [p20_61 (Ax := Ax) pa hf hy, p20_61 (Ax := Ax) pa hg' hy]
/-- **∗20·111** [Fact . ∗10·11·21 . ∗10·281 . ∗20·1 . ∗10·11·21]. -/
theorem p20_111 : Pr G Ax (.imp (.all (cl as) (.iff f g')) (.all (cl as) (.iff (cel (clv as (.base f))) (cel (clv as (.base g')))))) := by
  have pc := cl_pred pa
  have t1 := cel_typed (t_clv (f := .base f) pa hf); have t2 := cel_typed (t_clv (f := .base g') pa hg')
  have tH : TY G (rpush (cl as) rnil) (.iff f g') := ⟨⟨hf, hg'⟩, hg', hf⟩
  have oH : OK G (.all (cl as) (.iff f g')) := ⟨pc, tH⟩
  refine genC rich pc oH ⟨⟨t1, t2⟩, t2, t1⟩ fun g hg => ?_
  show Pr G Ax (.imp _ (.iff (rat g (cel (clv as (.base f)))) (rat g (cel (clv as (.base g'))))))
  rw [open_clv, open_clv]
  have l := q_lett hg
  refine ex_iffC rich cc pc oH (u := .conj (fitF as (lett as g)) f) (w := .conj (fitF as (lett as g)) g') ⟨q_fit pa l, hf⟩ ⟨q_fit pa l, hg'⟩ fun h hh => ?_
  have k := QTrace.inst (Ax := Ax) hh tH pc
  have k : Pr G Ax (.imp _ (.iff (rat h f) (rat h g'))) := k
  have o1 := qrat_ok hh hf; have o2 := qrat_ok hh hg'; have o3 := qrat_ok hh (q_fit pa l)
  show Pr G Ax (.imp _ (.iff (.conj (rat h (fitF as (lett as g))) (rat h f)) (.conj (rat h (fitF as (lett as g))) (rat h g'))))
  exact line [k]
end Five

section Six
variable {a : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a)
include rich cc pa
/-- **∗20·34** [∗4·2.(∗20·07) . ∗20·3 . ∗13·1]. ∗20·3 is used at φ!ẑ, where ∗12·1 is not wanted. -/
theorem p20_34 {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    Pr G Ax (.iff (ident' a x y) (.all (cl (A1 a)) (.imp (cel (memV a (free x))) (cel (memV a (free y)))))) := by
  have pc := cl_pred (pa1 pa)
  have t1 : ∀ {z}, G z = some a → TY G (rpush (cl (A1 a)) rnil) (cel (memV a (free z))) := fun hz => cel_typed (memV_typed (.var hz) pa)
  have t2 : ∀ {z}, G z = some a → TY G (rpush (cl (A1 a)) rnil) (.atom (app (bound 0) (free z))) := fun hz => ⟨_, .ap (.idx rfl) (.var hz)⟩
  have e : ident' a x y = .all (cl (A1 a)) (.imp (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y)))) := by
    show RF.all (P1 a) _ = _; rw [cl_P1]; rfl
  rw [e]
  refine all_iff rich cc pc ⟨t2 hx, t2 hy⟩ ⟨t1 hx, t1 hy⟩ fun g hg => ?_
  have l : TY G (rpush a rnil) (lett (A1 a) g) := q_lett (as := A1 a) hg
  have three : ∀ z, G z = some a → Pr G Ax (.iff (rat g (cel (memV a (free z)))) (.atom (app (free g) (free z)))) := fun z hz => by
    have k := qtrace_predicative.mpr (p20_3 (ψ := lett (A1 a) g) rich cc pa l hz (red_predicative (pa1 pa) rich cc hg)).five
    exact k
  have o1 := qrat_ok hg (t1 hx); have o2 := qrat_ok hg (t1 hy); have o3 := qrat_ok hg (t2 hx); have o4 := qrat_ok hg (t2 hy)
  show Pr G Ax (.iff (.imp (rat g (.atom (app (bound 0) (free x)))) (rat g (.atom (app (bound 0) (free y))))) (.imp (rat g (cel (memV a (free x)))) (rat g (cel (memV a (free y))))))
  have k1 : Pr G Ax (.iff (rat g (cel (memV a (free x)))) (rat g (.atom (app (bound 0) (free x))))) := three x hx
  have k2 : Pr G Ax (.iff (rat g (cel (memV a (free y)))) (rat g (.atom (app (bound 0) (free y))))) := three y hy
  exact line [k1, k2]
end Six

/-- What ∗13·101 has to give in ∗20·14: from Leib. -/
theorem leib_subs (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ : RF} (hψ : TY G (pushN as rnil) ψ) (mm : Leib G Ax as) : HSubs G Ax (cl as) (fitF as ψ) := fun {x y} hx hy => by
  have t := q_fit pa hψ
  refine d_valid (d := .base (sub101 (cl as) (fitF as ψ) x y)) rich cc ⟨q_ident (cl_pred pa) (.var hx) (.var hy), qrat_ok hx t, qrat_ok hy t⟩ fun M v σ m ρ => ?_
  show M.tru σ _ ρ
  rw [tru_imp, tru_imp, tru_open, tru_open, tru_fit, tru_fit]
  exact fun e k => agS_coS k (same_co mm v m (m x _ hx) (m y _ hy) ((tru_identT _ _ _ _).mp e))
end M3

#print axioms M3.pv_apply
#print axioms M3.necN
#print axioms M3.kN
#print axioms M3.under1
#print axioms M3.under2
#print axioms M3.sm_refl
#print axioms M3.sm_symm
#print axioms M3.sm_trans
#print axioms M3.p20_1
#print axioms M3.cel_eqC
#print axioms M3.rapply_same
#print axioms M3.same_undN
#print axioms M3.open_lN
#print axioms M3.open_cv
#print axioms M3.open_fit
#print axioms M3.fit_under
#print axioms M3.apply_Cl0
#print axioms M3.apply_lN
#print axioms M3.open_Cl0
#print axioms M3.open_Eq
#print axioms M3.open_clv
#print axioms M3.q_lett
#print axioms M3.ok_same
#print axioms M3.q_Cl0
#print axioms M3.q_idb
#print axioms M3.q_id2
#print axioms M3.ok_Eq0
#print axioms M3.cl_E
#print axioms M3.cl_I
#print axioms M3.red_some
#print axioms M3.eq_I
#print axioms M3.eq_E
#print axioms M3.p20_11
#print axioms M3.p20_13
#print axioms M3.p20_14
#print axioms M3.p20_15
#print axioms M3.p20_18
#print axioms M3.p20_21
#print axioms M3.p20_2
#print axioms M3.p20_12
#print axioms M3.p20_16
#print axioms M3.p20_17
#print axioms M3.open_someEq
#print axioms M3.p20_151
#print axioms M3.p20_22
#print axioms M3.p20_23
#print axioms M3.p20_24
#print axioms M3.lines3
#print axioms M3.p20_3
#print axioms M3.p21_3
#print axioms M3.p20_3all
#print axioms M3.p21_3all
#print axioms M3.p20_32
#print axioms M3.p20_33
#print axioms M3.p20_31
#print axioms M3.open_eqV
#print axioms M3.p20_25
#print axioms M3.open_atF
#print axioms M3.p20_19
#print axioms M3.p20_6
#print axioms M3.p20_61
#print axioms M3.p20_64
#print axioms M3.p20_111
#print axioms M3.p20_34
#print axioms M3.leib_subs
