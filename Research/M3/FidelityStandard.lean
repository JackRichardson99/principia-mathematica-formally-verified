import Research.M3.Star14Audited
import Research.M3.Star20AuditedB
import Research.M3.Star20Audited
/-
The approved CC-126 standard of historical fidelity, version 2: what Lean can check of it.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

 1. The permitted uncited quantifier steps, T3-01 to T3-10 of `handover/fidelity-standard/T3-RULES.csv`,
    hold in every domain, *also in an empty one*. So none brings in that something exists (condition 3).
    They are stated for plain Lean predicates: this is about what the rules say, and the derivations in
    the calculus are the lemmas named in the table. ∗10·25, which does need a member, is not on the list.
 2. Citations discharged by definition (T2): the two sides are one formula.
 3. ∗10·271 for any number of arguments, and the routes that used ∗10·301 for it.
 4. "≡ₓ" turned round under "(∃φ)", where PM print it so.
 5. ∗20·701, ∗20·702 and ∗21·701: the exchange ∗11·2, stated by itself wherever it is used.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

/-! ## 1. The rules of T3, in any domain, empty or not -/

section Rules
variable {α : Type} {φ ψ : α → Prop} {p : Prop}
/-- T3-01, ∗10·11. -/
theorem T3_01 (h : ∀ y, φ y) : ∀ x, φ x := h
/-- T3-02, ∗10·11·21. -/
theorem T3_02 (h : ∀ y, p → φ y) : p → ∀ x, φ x := fun k y => h y k
/-- T3-03, ∗10·1, at a y already spoken of. -/
theorem T3_03 (y : α) : (∀ x, φ x) → φ y := fun h => h y
/-- T3-04, ∗10·11·23. -/
theorem T3_04 (h : ∀ y, φ y → p) : (∃ x, φ x) → p := fun ⟨y, k⟩ => h y k
/-- T3-05, ∗10·24, at a y already spoken of. -/
theorem T3_05 (y : α) : φ y → ∃ x, φ x := fun h => ⟨y, h⟩
/-- T3-06, ∗10·27. -/
theorem T3_06 : (∀ x, φ x → ψ x) → (∀ x, φ x) → ∀ x, ψ x := fun h k x => h x (k x)
/-- T3-07, ∗10·271. -/
theorem T3_07 : (∀ x, φ x ↔ ψ x) → ((∀ x, φ x) ↔ ∀ x, ψ x) := forall_congr'
/-- T3-08, ∗10·28. -/
theorem T3_08 : (∀ x, φ x → ψ x) → (∃ x, φ x) → ∃ x, ψ x := fun h ⟨x, k⟩ => ⟨x, h x k⟩
/-- T3-09, ∗10·281. -/
theorem T3_09 : (∀ x, φ x ↔ ψ x) → ((∃ x, φ x) ↔ ∃ x, ψ x) := exists_congr
/-- T3-10, ∗10·32. -/
theorem T3_10 : (∀ x, φ x ↔ ψ x) ↔ ∀ x, ψ x ↔ φ x := ⟨fun h x => (h x).symm, fun h x => (h x).symm⟩
/-- ∗10·25 does bring in that something exists: it fails in an empty domain. -/
theorem not_star10_25 : ¬ ∀ (α : Type) (φ : α → Prop), (∀ x, φ x) → ∃ x, φ x :=
  fun h => (h Empty (fun _ => True) fun _ => trivial).elim fun x _ => x.elim
end Rules

/-! ## 2. Discharged by definition -/

/-- ∗14·1, ∗14·101: "∗4·2.(∗14·01)". -/
theorem def_14_1 (a : RTy) (φ ψ : RF) : elim (.scope a (.base φ) (.base ψ)) = .ex a (.conj (isThe a φ) ψ) := rfl
/-- ∗14·11: "∗4·2.(∗14·02)". -/
theorem def_14_11 (a : RTy) (φ : RF) : elim (.E a (.base φ)) = .ex a (isThe a φ) := rfl
/-- ∗20·07, ∗21·07: (α) . fα is (φ) . f{ẑ(φ!z)}. -/
theorem def_20_07 (as : Args) (f : CF) : cel (allC as f) = .all (cl as) (cel (clv as f)) := rfl
/-- ∗20·071, ∗21·071. -/
theorem def_20_071 (as : Args) (f : CF) : cel (exC as f) = .ex (cl as) (cel (clv as f)) := rfl
/-- ∗20·07 at a name: fα for α = ẑ(φ!z) is f{ẑ(φ!z)}, written out by ∗20·01. -/
theorem def_20_07_at (as : Args) (g : Nat) (f : RF) : rat g (cel (clv as (.base f))) = Cl0 as (lett as g) f := open_clv as g f

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 3. ∗10·271 for a list of arguments -/

section Under
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as)
include rich cc pa
/-- T3-07 [∗10·271, ∗11·33]: px ≡ qx .≡ₓ … :⊃: (x) . px .≡. (x) . qx. -/
theorem all_iffN {p q : RF} (hp : TY G (pushN as rnil) p) (hq : TY G (pushN as rnil) q) : Pr G Ax (.imp (allN as (.iff p q)) (.iff (allN as p) (allN as q))) := by
  have t : TY G (pushN as rnil) (.iff p q) := ⟨⟨hp, hq⟩, hq, hp⟩
  have o1 : OK G (allN as p) := allN_q pa hp
  have o2 : OK G (allN as q) := allN_q pa hq
  have o3 : OK G (allN as (.iff p q)) := allN_q pa t
  have k1 := under2 (Ax := Ax) rich cc pa t hp hq fun v h k => ((pv_iff v p q).mp h).mp k
  have k2 := under2 (Ax := Ax) rich cc pa t hq hp fun v h k => ((pv_iff v p q).mp h).mpr k
  exact line [k1, k2]
variable {ψ χ φ f : RF} (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ)
include hψ hχ
/-- ∗20·11, first line, at a name φ [∗4·86, with ∗10·11·27·271 as cited in ∗14·271]. `p20_11_a` had
    ∗10·301 and ∗10·32 for this. -/
theorem p20_11_at (hφ : TY G (pushN as rnil) φ) : Pr G Ax (.imp (Coex as ψ χ) (.iff (Coex as φ ψ) (Coex as φ χ))) := by
  have t1 : TY G (pushN as rnil) (.iff ψ χ) := ⟨⟨hψ, hχ⟩, hχ, hψ⟩
  have t2 : TY G (pushN as rnil) (.iff φ ψ) := ⟨⟨hφ, hψ⟩, hψ, hφ⟩
  have t3 : TY G (pushN as rnil) (.iff φ χ) := ⟨⟨hφ, hχ⟩, hχ, hφ⟩
  have o1 := ok_same pa hψ hχ; have o2 := ok_same pa hφ hψ; have o3 := ok_same pa hφ hχ
  have o4 : OK G (allN as (.iff (.iff φ ψ) (.iff φ χ))) := allN_q pa ⟨⟨t2, t3⟩, t3, t2⟩
  have k1 := under1 (Ax := Ax) rich cc pa t1 (q := .iff (.iff φ ψ) (.iff φ χ)) ⟨⟨t2, t3⟩, t3, t2⟩ fun v h => by
    rw [pv_iff] at h; rw [pv_iff, pv_iff, pv_iff, h]
  exact line [k1, all_iffN rich cc pa t2 t3]
/-- ∗20·11, first line, "≡_φ" being ∗10·11·21. -/
theorem p20_11_all : Pr G Ax (.imp (Coex as ψ χ) (.all (cl as) (.iff (fitF as ψ) (fitF as χ)))) := by
  have t1 := q_fit (G := G) (B := rnil) pa hψ; have t2 := q_fit (G := G) (B := rnil) pa hχ
  refine genC rich (cl_pred pa) (ok_same pa hψ hχ) (u := .iff (fitF as ψ) (fitF as χ)) ⟨⟨t1, t2⟩, t2, t1⟩ fun g hg => ?_
  show Pr G Ax (.imp _ (.iff (rat g (fitF as ψ)) (rat g (fitF as χ))))
  rw [open_fit, open_fit]
  exact p20_11_at rich cc pa hψ hχ (q_lett hg)
variable (three : Pr G Ax (Coex as (inC as ψ) ψ)) (three' : Pr G Ax (Coex as (inC as χ) χ))
include three'
omit hψ in
/-- ∗20·3 on the right under "≡ₓ" [∗10·11·271]: φx .≡ₓ. x ∈ ẑ(χz) :≡: φx .≡ₓ. χx. -/
theorem in_right (hφ : TY G (pushN as rnil) φ) : Pr G Ax (.iff (Coex as φ (inC as χ)) (Coex as φ χ)) := by
  have t' := in_typed pa hχ
  have o1 := ok_same pa t' hχ; have o2 := ok_same pa hφ t'; have o3 := ok_same pa hφ hχ
  exact line [three', p20_11_at (Ax := Ax) rich cc pa t' hχ hφ]
include three
/-- ∗20·3 on both sides under "≡ₓ" [∗10·11·271]: x ∈ ẑ(ψz) .≡ₓ. x ∈ ẑ(χz) :≡: ψx .≡ₓ. χx. -/
theorem in_both : Pr G Ax (.iff (Coex as (inC as ψ) (inC as χ)) (Coex as ψ χ)) := by
  have t := in_typed pa hψ; have t' := in_typed pa hχ
  have a1 : TY G (pushN as rnil) (.iff (inC as ψ) ψ) := ⟨⟨t, hψ⟩, hψ, t⟩
  have a2 : TY G (pushN as rnil) (.iff (inC as χ) χ) := ⟨⟨t', hχ⟩, hχ, t'⟩
  have a3 : TY G (pushN as rnil) (.iff (inC as ψ) (inC as χ)) := ⟨⟨t, t'⟩, t', t⟩
  have a4 : TY G (pushN as rnil) (.iff ψ χ) := ⟨⟨hψ, hχ⟩, hχ, hψ⟩
  have o1 := ok_same pa t hψ; have o2 := ok_same pa t' hχ; have o3 := ok_same pa t t'; have o4 := ok_same pa hψ hχ
  have o5 : OK G (allN as (.iff (.iff (inC as ψ) (inC as χ)) (.iff ψ χ))) := allN_q pa ⟨⟨a3, a4⟩, a4, a3⟩
  have k := under2 (Ax := Ax) rich cc pa a1 a2 (r := .iff (.iff (inC as ψ) (inC as χ)) (.iff ψ χ)) ⟨⟨a3, a4⟩, a4, a3⟩ fun v h h' => by
    rw [pv_iff] at h h'; rw [pv_iff, pv_iff, pv_iff, h, h']
  exact line [three, three', k, all_iffN rich cc pa a3 a4]
/-- **∗20·31, ∗20·43, ∗21·31, ∗21·43** [∗20·15·3], with T3-07 as recorded. -/
theorem p20_31_std (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) : Pr G Ax (.iff (Eq0 as ψ χ) (Coex as (inC as ψ) (inC as χ))) := by
  have t := in_typed pa hψ; have t' := in_typed pa hχ
  have o1 := ok_same pa hψ hχ; have o2 := ok_same pa t t'; have o3 := ok_Eq0 pa hψ hχ
  exact line [p20_15 (Ax := Ax) rich cc pa hψ hχ r sb, in_both rich cc pa hψ hχ three three']
/-- **∗20·33, ∗21·33** [(1) . ∗20·3], (1) being ∗20·31, with T3-07 as recorded. -/
theorem p20_33_std (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) : Pr G Ax (.iff (Eq0 as ψ χ) (Coex as (inC as ψ) χ)) := by
  have t := in_typed pa hψ; have t' := in_typed pa hχ
  have o1 := ok_same pa t hχ; have o2 := ok_same pa t t'; have o3 := ok_Eq0 pa hψ hχ
  exact line [p20_31_std rich cc pa hψ hχ three three' r sb, in_right rich cc pa hχ three' (φ := inC as ψ) t]
end Under

/-! ## 4. "≡ₓ" turned round under "(∃φ)" [∗10·32, T3-10, and ∗10·11·281, T3-09]

∗20·01 has φ!x .≡ₓ. ψx, and ∗12·1 has φx .≡ₓ. f!x. PM print now the one order and now the other. -/

/-- "ψx .≡ₓ. φ!x", φ at the place 0: the sides of `fitF` turned. -/
abbrev fitT (as : Args) (ψ : RF) : RF := allN as (.iff (lN as ψ) (cv as))
theorem open_fitT (as : Args) (y : Nat) (ψ : RF) : rat y (fitT as ψ) = Coex as ψ (lett as y) := by
  show rapply _ (allN as _) = _
  rw [apply_allN]
  show allN as (.iff (rapply _ (lN as ψ)) (rapply _ (cv as))) = _
  rw [open_cv, open_lN]
theorem q_fitT {G : RCtx} {as : Args} {B : RCtx} {p : RF} (pa : PredicativeA as) (h : TY G (pushN as B) p) : TY G (rpush (cl as) B) (fitT as p) :=
  allN_q pa ⟨⟨q_lN h _, cv_typed as B⟩, cv_typed as B, q_lN h _⟩
section Turned
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as)
include rich cc pa
/-- **∗20·3, line 1; ∗21·3**: f{ẑ(ψz)} .≡: (∃φ) : ψx .≡ₓ. φ!x : f{φ!ẑ}, where ∗20·1 has φ!x .≡ₓ. ψx. -/
theorem p20_1_turned {ψ u : RF} (hψ : TY G (pushN as rnil) ψ) (hu : TY G (rpush (cl as) rnil) u) :
    Pr G Ax (.iff (Cl0 as ψ u) (.ex (cl as) (.conj (fitT as ψ) u))) := by
  have t1 := q_fit (G := G) (B := rnil) pa hψ; have t2 := q_fitT (G := G) (B := rnil) pa hψ
  refine ex_iff rich cc (cl_pred pa) (u := .conj (fitF as ψ) u) (w := .conj (fitT as ψ) u) ⟨t1, hu⟩ ⟨t2, hu⟩ fun g hg => ?_
  show Pr G Ax (.iff (.conj (rat g (fitF as ψ)) (rat g u)) (.conj (rat g (fitT as ψ)) (rat g u)))
  rw [open_fit, open_fitT]
  have l := q_lett (as := as) hg
  have o1 := ok_same pa l hψ; have o2 := ok_same pa hψ l; have o3 := qrat_ok hg hu
  exact line [sm_symm (Ax := Ax) rich cc pa l hψ, sm_symm (Ax := Ax) rich cc pa hψ l]
/-- **∗20·703, line (1), and ∗21·703 to ·705**: "φ!x ≡ₓ χ!x . ψ!x ≡ₓ θ!x" for "χ!x ≡ₓ φ!x . θ!x ≡ₓ ψ!x", under "(∃χ, θ)" (∗11·11·341). -/
theorem p20_703_turned {bs : Args} (pb : PredicativeA bs) {f : RF} {p q : Nat} (hf : TY G (rpush (cl bs) (rpush (cl as) rnil)) f) (hp : G p = some (cl as)) (hq : G q = some (cl bs)) :
    Pr G Ax (.iff (.ex (cl as) (.ex (cl bs) (Both as bs p q f))) (.ex (cl as) (.ex (cl bs) (.conj (.conj (rshift (fitT as (lett as p))) (lift1 (fitT bs (lett bs q)))) f)))) := by
  have qa := cl_pred pa; have qb := cl_pred pb
  have t1 := q_Both (G := G) pa pb hf hp hq
  have t2 : TY G (rpush (cl bs) (rpush (cl as) rnil)) (.conj (.conj (rshift (fitT as (lett as p))) (lift1 (fitT bs (lett bs q)))) f) :=
    ⟨⟨q_shift (q_fitT pa (q_lett hp)) _, q_lift (q_fitT pb (q_lett hq)) _⟩, hf⟩
  refine ex_iff rich cc qa ⟨qb, t1⟩ ⟨qb, t2⟩ fun h hh => ?_
  refine ex_iff rich cc qb (q_at t1 hh) (q_at t2 hh) fun k hk => ?_
  show Pr G Ax (.iff (rat2 h k (Both as bs p q f)) (.conj (.conj (rat k (rapply (under (openA (free h))) (rshift (fitT as (lett as p))))) (rat k (rapply (under (openA (free h))) (lift1 (fitT bs (lett bs q)))))) (rat2 h k f)))
  rw [open_Both, under_shift, ratShift, open_lift1, open_fitT,
    show rapply (openA (free h)) (fitT as (lett as p)) = Coex as (lett as p) (lett as h) from open_fitT as h (lett as p)]
  have a := q_lett (as := as) hh; have a' := q_lett (as := as) hp; have b := q_lett (as := bs) hk; have b' := q_lett (as := bs) hq
  have o1 := ok_same pa a a'; have o2 := ok_same pa a' a; have o3 := ok_same pb b b'; have o4 := ok_same pb b' b
  have o5 := ok_at2 hf hh hk
  exact line [sm_symm (Ax := Ax) rich cc pa a a', sm_symm (Ax := Ax) rich cc pa a' a, sm_symm (Ax := Ax) rich cc pb b b', sm_symm (Ax := Ax) rich cc pb b' b]
end Turned
/-- **∗14·17, line (4); ∗14·171**: (∃χ) : χ!x .≡ₓ. x = b, from ∗12·1, which gives (∃χ) : x = b .≡ₓ. χ!x. -/
theorem line4_turned (rich : Rich G) (cc : Closed Predicative G Ax) {a : RTy} (pa : Predicative a) {x : Nat} (hx : G x = some a) :
    Pr G Ax (.imp (some17 a x) (.ex (P1 a) (.all a (.iff (.atom (app (bound 1) (bound 0))) (lift1 (eqz a x)))))) := by
  have hP : Predicative (P1 a) := pred_one pa
  have te : TY G (rpush a rnil) (eqz a x) := by typ2
  refine ex_imp rich cc hP (a := P1 a) (u := .all a (.iff (lift1 (eqz a x)) (.atom (app (bound 1) (bound 0))))) (w := .all a (.iff (.atom (app (bound 1) (bound 0))) (lift1 (eqz a x)))) (by typ2) (by typ2) fun f hf => ?_
  exact sm_symm (Ax := Ax) (as := A1 a) rich cc (pa1 pa) (p := eqz a x) (q := .atom (app (free f) (bound 0))) te (by typ2)

/-! ## 5. The forced exchange -/

section Exchange
variable {a b : RTy}
theorem exch_exch (p : RF) : exch (exch p) = p := by
  refine (rapply_then (e := ⟨free, bound⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans (rapply_same p _ (fun _ => rfl) fun _ => rfl)
variable (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) {p : RF} (hp : TY G (rpush b (rpush a rnil)) p)
include rich cc pa pb hp
/-- **∗11·2**: (x, y) . φ(x, y) .≡. (y, x) . φ(x, y). -/
theorem cite11_2 : Pr G Ax (.iff (.all a (.all b p)) (.all b (.all a (exch p)))) := by
  have o1 : OK G (.all a (.all b p)) := ⟨pa, pb, hp⟩
  have o2 : OK G (.all b (.all a (exch p))) := ⟨pb, pa, q_swap hp⟩
  have k := cite11_07 (Ax := Ax) rich cc pb pa (p := exch p) (q_swap hp)
  rw [exch_exch] at k
  exact line [cite11_07 (Ax := Ax) rich cc pa pb hp, k]
end Exchange

section Forced
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {b : RTy} (qb : Predicative b) {f g : RF}
include rich cc pa qb
/-- ∗20·111 under a second variable x, *which must be the outer one*: ∗20·111 has the one hypothesis
    "≡_φ", so that it applies to f(φ!ẑ, x) only with x fixed.
    (x) : f(φ!ẑ, x) .≡_φ. g(φ!ẑ, x) :⊃: (x) : f{ẑ(φ!z), x} .≡_φ. g{ẑ(φ!z), x}. No exchange here.
    f and g have φ as the inner variable, 0, and x as 1. -/
theorem p20_111_under (hf : TY G (rpush (cl as) (rpush b rnil)) f) (hg : TY G (rpush (cl as) (rpush b rnil)) g) :
    Pr G Ax (.imp (.all b (.all (cl as) (.iff f g))) (.all b (.all (cl as) (.iff (cel (clv as (.base f))) (cel (clv as (.base g))))))) := by
  have qa := cl_pred pa
  have t : TY G (rpush b rnil) (.all (cl as) (.iff f g)) := ⟨qa, ⟨hf, hg⟩, hg, hf⟩
  have c1 : TY G (rpush (cl as) (rpush b rnil)) (cel (clv as (.base f))) := cel_typed (t_clv (f := .base f) pa hf)
  have c2 : TY G (rpush (cl as) (rpush b rnil)) (cel (clv as (.base g))) := cel_typed (t_clv (f := .base g) pa hg)
  have t' : TY G (rpush b rnil) (.all (cl as) (.iff (cel (clv as (.base f))) (cel (clv as (.base g))))) := ⟨qa, ⟨c1, c2⟩, c2, c1⟩
  refine genC rich qb ⟨qb, t⟩ t' fun x hx => ?_
  have i := QTrace.inst (Ax := Ax) hx t qb
  have k := p20_111_lines (Ax := Ax) rich cc pa (q_at hf hx) (q_at hg hx)
  have e : ∀ u, rapply (under (openA (free x))) (cel (clv as (.base u))) = cel (clv as (.base (rapply (under (openA (free x))) u))) := fun u => by
    rw [← cel_apply]
    show cel (.cls as (.base (rapply _ (cv as))) (.base (rapply _ (lift1 u)))) = _
    rw [lift1_under]
    refine congrArg (fun q => cel (.cls as (.base q) _)) ?_
    show RF.atom (act _ (sp _ _)) = _
    rw [act_sp _ _ _ fun _ h => undN_lt _ h]
    exact congrArg (fun t => RF.atom (sp _ t)) (undN_bound (lenA as) (under (openA (free x))) 0 0 rfl)
  have k : Pr G Ax (.imp (rat x (.all (cl as) (.iff f g))) (rat x (.all (cl as) (.iff (cel (clv as (.base f))) (cel (clv as (.base g))))))) := by
    show Pr G Ax (.imp _ (.all (cl as) (.iff (rapply _ (cel (clv as (.base f)))) (rapply _ (cel (clv as (.base g)))))))
    rw [e, e]; exact k
  exact syll cc i k
/-- **∗20·701, ∗21·701**, inside "(∃g)": "≡_{φ,x}" is (φ):(x), by ∗11·01, both in ∗12·11 and in the
    proposition. So ∗11·2 is used twice, to bring (x) outside for ∗20·111 and to take it in again. -/
theorem forced_701 (hf : TY G (rpush b (rpush (cl as) rnil)) f) (hg : TY G (rpush b (rpush (cl as) rnil)) g) :
    Pr G Ax (.imp (.all (cl as) (.all b (.iff f g))) (.all (cl as) (.all b (exch (.iff (cel (clv as (.base (exch f)))) (cel (clv as (.base (exch g))))))))) := by
  have qa := cl_pred pa
  have t : TY G (rpush b (rpush (cl as) rnil)) (.iff f g) := ⟨⟨hf, hg⟩, hg, hf⟩
  have f' := q_swap hf; have g' := q_swap hg
  have c1 : TY G (rpush (cl as) (rpush b rnil)) (cel (clv as (.base (exch f)))) := cel_typed (t_clv (f := .base (exch f)) pa f')
  have c2 : TY G (rpush (cl as) (rpush b rnil)) (cel (clv as (.base (exch g)))) := cel_typed (t_clv (f := .base (exch g)) pa g')
  -- ∗11·2
  have k1 := cite11_07 (Ax := Ax) rich cc qa qb t
  -- ∗20·111, x being fixed
  have k2 := p20_111_under (Ax := Ax) rich cc pa qb f' g'
  -- ∗11·2
  have k3 := cite11_07 (Ax := Ax) rich cc qb qa (p := .iff (cel (clv as (.base (exch f)))) (cel (clv as (.base (exch g))))) ⟨⟨c1, c2⟩, c2, c1⟩
  exact syll cc k1 (syll cc k2 k3)
/-- **∗20·702**, inside "(∃g)": ∗12·11 at f(x, φ!ẑ) gives (x):(φ), so that ∗20·111 applies at once. The
    proposition is printed with "≡_{φ,x}", which is (φ):(x): one use of ∗11·2, after it. -/
theorem forced_702 (hf : TY G (rpush (cl as) (rpush b rnil)) f) (hg : TY G (rpush (cl as) (rpush b rnil)) g) :
    Pr G Ax (.imp (.all b (.all (cl as) (.iff f g))) (.all (cl as) (.all b (exch (.iff (cel (clv as (.base f))) (cel (clv as (.base g)))))))) := by
  have c1 : TY G (rpush (cl as) (rpush b rnil)) (cel (clv as (.base f))) := cel_typed (t_clv (f := .base f) pa hf)
  have c2 : TY G (rpush (cl as) (rpush b rnil)) (cel (clv as (.base g))) := cel_typed (t_clv (f := .base g) pa hg)
  exact syll cc (p20_111_under (Ax := Ax) rich cc pa qb hf hg)
    (cite11_07 (Ax := Ax) rich cc qb (cl_pred pa) (p := .iff (cel (clv as (.base f))) (cel (clv as (.base g)))) ⟨⟨c1, c2⟩, c2, c1⟩)
omit rich cc pa qb in
/-- The classes in `Has701` and `Has702` are those of `forced_701` and `forced_702`. -/
theorem cls_forced (s : Action) (h : s.idx 1 = bound 1) (u w : RF) (e : rapply (under s) u = rapply (under swapA) (lift1 w)) :
    rapply s (cel (.cls as (.base (lN as (cv as))) (.base u))) = exch (cel (clv as (.base w))) := by
  show _ = rapply swapA (cel (.cls as (.base (cv as)) (.base (lift1 w))))
  rw [apply_cls, apply_cls, e, lN_cv, lettB_bound as s h]
  exact congrArg (fun p => Cl0 as p _) (lettB_bound as swapA (i := 0) (j := 1) rfl).symm
/-- **∗20·701, ∗21·701**, "(1) . ∗20·111 .⊃⊢. Prop", (1) being ∗12·11 at f: the two exchanges are
    `forced_701`, and "(∃g)" is ∗10·11·28 (T3-08). -/
theorem p20_701_std (hf : TY G (rpush b (rpush (cl as) rnil)) f) : Pr G Ax (.imp (compN (A2 (cl as) b) (maxOrder (A2 (cl as) b) + 1) f) (cel (Has701 as b f))) := by
  have qa := cl_pred pa
  have p2 := pa2 qa qb
  have o := (pr_ok cc (p20_701b (Ax := Ax) rich cc pa qb hf))
  refine ex_imp rich cc (cl_pred p2) o.1.2 o.2.2 fun F hF => ?_
  have e0 : rat F (allN (A2 (cl as) b) (.iff (lN (A2 (cl as) b) f) (cv (A2 (cl as) b)))) = RF.all (cl as) (.all b (.iff f (.atom (app (app (free F) (bound 1)) (bound 0))))) := by
    show rapply _ (allN _ _) = _
    rw [apply_allN]
    show allN (A2 (cl as) b) (.iff (rapply _ (lN (A2 (cl as) b) f)) (rapply _ (cv (A2 (cl as) b)))) = _
    rw [open_cv, open_lN]; rfl
  have k := forced_701 (Ax := Ax) rich cc pa qb hf (g := .atom (app (app (free F) (bound 1)) (bound 0))) (q_lett (as := A2 (cl as) b) hF)
  have k : Pr G Ax (.imp (RF.all (cl as) (.all b (.iff f (.atom (app (app (free F) (bound 1)) (bound 0)))))) (.all (cl as) (.all b (.iff (exch (cel (clv as (.base (exch f))))) (exch (cel (clv as (.base (exch (.atom (app (app (free F) (bound 1)) (bound 0)))))))))))) := k
  rw [← cls_forced (as := as) (under (under (openA (free F)))) rfl (rapply ⟨free, fun i => match i with | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+4)⟩ f) (exch f)
      (by
        refine (rapply_then (e := ⟨free, fun | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+3)⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans ?_
        have h1 : lift1 (exch f) = rapply ⟨free, fun | 0 => bound 2 | 1 => bound 0 | i+2 => bound (i+3)⟩ f :=
          rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
        rw [h1]
        exact (rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).symm),
    ← cls_forced (as := as) (under (under (openA (free F)))) rfl (.atom (app (app (bound 3) (bound 0)) (bound 1))) (exch (.atom (app (app (free F) (bound 1)) (bound 0)))) rfl] at k
  rw [e0]; exact k
/-- **∗20·702**, likewise, with the one exchange of `forced_702`. -/
theorem p20_702_std (hf : TY G (rpush (cl as) (rpush b rnil)) f) : Pr G Ax (.imp (compN (A2 b (cl as)) (maxOrder (A2 b (cl as)) + 1) f) (cel (Has702 as b f))) := by
  have qa := cl_pred pa
  have p2 := pa2 qb qa
  have o := (pr_ok cc (p20_702b (Ax := Ax) rich cc pa qb hf))
  refine ex_imp rich cc (cl_pred p2) o.1.2 o.2.2 fun F hF => ?_
  have e0 : rat F (allN (A2 b (cl as)) (.iff (lN (A2 b (cl as)) f) (cv (A2 b (cl as))))) = RF.all b (.all (cl as) (.iff f (.atom (app (app (free F) (bound 1)) (bound 0))))) := by
    show rapply _ (allN _ _) = _
    rw [apply_allN]
    show allN (A2 b (cl as)) (.iff (rapply _ (lN (A2 b (cl as)) f)) (rapply _ (cv (A2 b (cl as))))) = _
    rw [open_cv, open_lN]; rfl
  have k := forced_702 (Ax := Ax) rich cc pa qb hf (g := .atom (app (app (free F) (bound 1)) (bound 0))) (q_lett (as := A2 b (cl as)) hF)
  have k : Pr G Ax (.imp (RF.all b (.all (cl as) (.iff f (.atom (app (app (free F) (bound 1)) (bound 0)))))) (.all (cl as) (.all b (.iff (exch (cel (clv as (.base f)))) (exch (cel (clv as (.base (.atom (app (app (free F) (bound 1)) (bound 0))))))))))) := k
  rw [← cls_forced (as := as) (under (under (openA (free F)))) rfl (rapply ⟨free, fun i => match i with | 0 => bound 0 | 1 => bound 1 | i+2 => bound (i+4)⟩ f) f
      (by
        refine (rapply_then (e := ⟨free, fun | 0 => bound 0 | 1 => bound 1 | i+2 => bound (i+3)⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans ?_
        exact (rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).symm),
    ← cls_forced (as := as) (under (under (openA (free F)))) rfl (.atom (app (app (bound 3) (bound 1)) (bound 0))) (.atom (app (app (free F) (bound 1)) (bound 0))) rfl] at k
  rw [e0]; exact k
end Forced
end M3

#print axioms M3.T3_01
#print axioms M3.T3_02
#print axioms M3.T3_03
#print axioms M3.T3_04
#print axioms M3.T3_05
#print axioms M3.T3_06
#print axioms M3.T3_07
#print axioms M3.T3_08
#print axioms M3.T3_09
#print axioms M3.T3_10
#print axioms M3.not_star10_25
#print axioms M3.def_14_1
#print axioms M3.def_14_11
#print axioms M3.def_20_07
#print axioms M3.def_20_071
#print axioms M3.def_20_07_at
#print axioms M3.all_iffN
#print axioms M3.p20_11_at
#print axioms M3.p20_11_all
#print axioms M3.in_right
#print axioms M3.in_both
#print axioms M3.p20_31_std
#print axioms M3.p20_33_std
#print axioms M3.open_fitT
#print axioms M3.q_fitT
#print axioms M3.p20_1_turned
#print axioms M3.p20_703_turned
#print axioms M3.line4_turned
#print axioms M3.exch_exch
#print axioms M3.cite11_2
#print axioms M3.p20_111_under
#print axioms M3.forced_701
#print axioms M3.forced_702
#print axioms M3.cls_forced
#print axioms M3.p20_701_std
#print axioms M3.p20_702_std
