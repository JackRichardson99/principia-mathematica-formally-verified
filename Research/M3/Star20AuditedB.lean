import Research.M3.Star20PrintedB
import Research.M3.Star14PrintedPairs
/-
Audit of the 34 routes of ∗20 and the 30 of ∗21 that PR #186 calls exact: printed lines that were
steps inside a proof, or were passed over, are stated here as theorems, and routes that used
another citation than the printed one are proved again with the printed one.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

As in `Star20Printed`, `as` is any list of arguments, so that each theorem serves ∗20·N (one
argument) and ∗21·N (two). `p20_N_k` is a line, k being PM's number for it, or a letter where PM
give none; `p20_N_lines` is the proposition.

 * ∗20·18 and ∗20·22 are now from ∗20·15, as printed, and not from ∗20·13·14; ∗20·151, ·32, ·42 and
   ·8 likewise. ∗20·15 needs ∗13·101 and ∗12·1 where ∗20·13 or ·14 alone did not, so these routes
   have a premiss more than the older proofs.
 * ∗20·31 is from ∗20·15·3 and ∗20·33 from ∗20·31. The older proofs had them the other way round.
 * ∗20·35 is from ∗13·11, and ∗20·64 from ∗10·14.
 * `p20_13_1` shows what the second line of ∗20·13 and of ∗20·14 takes, namely ∗11·55 (that is,
   ∗10·35), which PM do not cite there.
 * `p20_63_b` is the printed "≡", which ∗10·12 does not give and ∗10·2 does.

`handover/audit-186/` says which class each route has and why.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. Propositions of ∗10 and ∗13, as cited -/

section Ten
variable {a : RTy} (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) {u v : RF}
include cl pa in
/-- ∗10·14: (x) . φx : (x) . ψx :⊃. φy . ψy. -/
theorem cite10_14 (hu : TY G (rpush a rnil) u) (hv : TY G (rpush a rnil) v) {y : Nat} (hy : G y = some a) :
    Pr G Ax (.imp (.conj (.all a u) (.all a v)) (.conj (rat y u) (rat y v))) := by
  have o1 : OK G (.all a u) := ⟨pa, hu⟩; have o2 : OK G (.all a v) := ⟨pa, hv⟩
  have o3 := qrat_ok hy hu; have o4 := qrat_ok hy hv
  exact line [.inst hy hu pa, .inst hy hv pa]
include rich cl pa
/-- ∗10·2: (x) . p ∨ φx .≡: p .∨. (x) . φx. -/
theorem cite10_2 {p : RF} (hp : OK G p) (hu : TY G (rpush a rnil) u) : Pr G Ax (.iff (.all a (.disj (rshift p) u)) (.disj p (.all a u))) := by
  have t : TY G (rpush a rnil) (.disj (rshift p) u) := ⟨q_shift hp _, hu⟩
  have o1 : OK G (.all a u) := ⟨pa, hu⟩; have o2 : OK G (.all a (.disj (rshift p) u)) := ⟨pa, t⟩
  have k : Pr G Ax (.imp (.disj p (.all a u)) (.all a (.disj (rshift p) u))) := genC rich pa ⟨hp, o1⟩ t fun y hy => by
    show Pr G Ax (.imp _ (.disj (rat y (rshift p)) (rat y u)))
    rw [ratShift]
    have o3 := qrat_ok hy hu
    exact line [.inst hy hu pa]
  exact line [k, .dist pa hp hu]
/-- ∗13·11: x = y .≡: φ!x .≡_φ. φ!y, from ∗13·01 and what gives ∗13·16. -/
theorem cite13_11 (sy : HSymm G Ax a) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    Pr G Ax (.iff (ident' a x y) (.all (P1 a) (.iff (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y)))))) := by
  have hP := pred_one pa
  have t : ∀ {z}, G z = some a → TY G (rpush (P1 a) rnil) (.atom (app (bound 0) (free z))) := fun hz => ⟨_, .ap (.idx rfl) (.var hz)⟩
  have o1 : OK G (ident' a x y) := q_ident pa (.var hx) (.var hy)
  have o2 : OK G (ident' a y x) := q_ident pa (.var hy) (.var hx)
  have o3 : OK G (.all (P1 a) (.iff (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y))))) := ⟨hP, ⟨t hx, t hy⟩, t hy, t hx⟩
  have k := all_conj (Ax := Ax) rich cl hP (u := .imp (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y)))) (w := .imp (.atom (app (bound 0) (free y))) (.atom (app (bound 0) (free x)))) ⟨t hx, t hy⟩ ⟨t hy, t hx⟩
  have k : Pr G Ax (.iff (.all (P1 a) (.iff (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y))))) (.conj (ident' a x y) (ident' a y x))) := k
  exact line [k, cite16 cl sy hx hy]
end Ten

/-! ## 2. ∗20·11 to ∗20·22 -/

section Props
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ χ φ : RF} {f g' : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ) (hφ : TY G (pushN as rnil) φ) (hf : TY G (rpush (cl as) rnil) f) (hg' : TY G (rpush (cl as) rnil) g')
include rich cc pa
section
include hψ hχ
/-- ∗20·11, first line [∗4·86], with ∗10·11·21 for "≡_φ", not cited: Hp .⊃:. φ!x .≡ₓ. ψx :≡_φ: φ!x .≡ₓ. χx. -/
theorem p20_11_a : Pr G Ax (.imp (Coex as ψ χ) (.all (cl as) (.iff (fitF as ψ) (fitF as χ)))) := by
  have t1 := q_fit (G := G) (B := rnil) pa hψ; have t2 := q_fit (G := G) (B := rnil) pa hχ
  have oH := ok_same pa hψ hχ
  refine genC rich (cl_pred pa) oH (u := .iff (fitF as ψ) (fitF as χ)) ⟨⟨t1, t2⟩, t2, t1⟩ fun g hg => ?_
  show Pr G Ax (.imp _ (.iff (rat g (fitF as ψ)) (rat g (fitF as χ))))
  rw [open_fit, open_fit]
  have l := q_lett hg
  have o1 := ok_same pa l hψ; have o2 := ok_same pa l hχ; have o4 := ok_same pa hχ hψ
  exact line [sm_trans (Ax := Ax) rich cc pa l hψ hχ, sm_trans (Ax := Ax) rich cc pa l hχ hψ, sm_symm (Ax := Ax) rich cc pa hψ hχ]
include hf
/-- Second line [∗4·36]: … φ!x .≡ₓ. ψx : f(φ!ẑ) :≡_φ: φ!x .≡ₓ. χx : f(φ!ẑ). -/
theorem p20_11_b : Pr G Ax (.imp (Coex as ψ χ) (.all (cl as) (.iff (.conj (fitF as ψ) f) (.conj (fitF as χ) f)))) := by
  have t1 := q_fit (G := G) (B := rnil) pa hψ; have t2 := q_fit (G := G) (B := rnil) pa hχ
  have pc := cl_pred pa
  have oH := ok_same pa hψ hχ
  have t : TY G (rpush (cl as) rnil) (.iff (fitF as ψ) (fitF as χ)) := ⟨⟨t1, t2⟩, t2, t1⟩
  have oA : OK G (.all (cl as) (.iff (fitF as ψ) (fitF as χ))) := ⟨pc, t⟩
  have u1 : TY G (rpush (cl as) rnil) (.conj (fitF as ψ) f) := ⟨t1, hf⟩
  have u2 : TY G (rpush (cl as) rnil) (.conj (fitF as χ) f) := ⟨t2, hf⟩
  have tw : TY G (rpush (cl as) rnil) (.iff (.conj (fitF as ψ) f) (.conj (fitF as χ) f)) := ⟨⟨u1, u2⟩, u2, u1⟩
  have oB : OK G (.all (cl as) (.iff (.conj (fitF as ψ) f) (.conj (fitF as χ) f))) := ⟨pc, tw⟩
  have k : Pr G Ax (.imp (.all (cl as) (.iff (fitF as ψ) (fitF as χ))) (.all (cl as) (.iff (.conj (fitF as ψ) f) (.conj (fitF as χ) f)))) := genC rich pc oA tw fun g hg => by
    have i := QTrace.inst (Ax := Ax) hg t pc
    have i : Pr G Ax (.imp _ (.iff (rat g (fitF as ψ)) (rat g (fitF as χ)))) := i
    have o1 := qrat_ok hg t1; have o2 := qrat_ok hg t2; have o3 := qrat_ok hg hf
    show Pr G Ax (.imp _ (.iff (.conj (rat g (fitF as ψ)) (rat g f)) (.conj (rat g (fitF as χ)) (rat g f))))
    generalize rat g (fitF as ψ) = A at *
    generalize rat g (fitF as χ) = B at *
    exact line [i]
  exact line [p20_11_a rich cc pa hψ hχ, k]
/-- **∗20·11** [∗10·281 . ∗20·1]. -/
theorem p20_11_lines : Pr G Ax (.imp (Coex as ψ χ) (.iff (Cl0 as ψ f) (Cl0 as χ f))) := by
  have t1 := q_fit (G := G) (B := rnil) pa hψ; have t2 := q_fit (G := G) (B := rnil) pa hχ
  have pc := cl_pred pa
  have oH := ok_same pa hψ hχ
  have u1 : TY G (rpush (cl as) rnil) (.conj (fitF as ψ) f) := ⟨t1, hf⟩
  have u2 : TY G (rpush (cl as) rnil) (.conj (fitF as χ) f) := ⟨t2, hf⟩
  have tw : TY G (rpush (cl as) rnil) (.iff (.conj (fitF as ψ) f) (.conj (fitF as χ) f)) := ⟨⟨u1, u2⟩, u2, u1⟩
  have oB : OK G (.all (cl as) (.iff (.conj (fitF as ψ) f) (.conj (fitF as χ) f))) := ⟨pc, tw⟩
  have o1 : OK G (Cl0 as ψ f) := ⟨pc, u1⟩; have o2 : OK G (Cl0 as χ f) := ⟨pc, u2⟩
  have k : Pr G Ax (.imp (.all (cl as) (.iff (.conj (fitF as ψ) f) (.conj (fitF as χ) f))) (.iff (Cl0 as ψ f) (Cl0 as χ f))) :=
    ex_iffC rich cc pc oB u1 u2 fun g hg => .inst hg tw pc
  exact line [p20_11_b rich cc pa hψ hχ hf, k]
/-- **∗20·18** [∗20·11·15]. -/
theorem p20_18_lines (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) : Pr G Ax (.imp (Eq0 as ψ χ) (.iff (Cl0 as ψ f) (Cl0 as χ f))) := by
  have oH := ok_same pa hψ hχ; have oE := ok_Eq0 pa hψ hχ
  have o1 : OK G (Cl0 as ψ f) := q_Cl0 pa hψ hf
  have o2 : OK G (Cl0 as χ f) := q_Cl0 pa hχ hf
  exact line [p20_11_lines rich cc pa hψ hχ hf, p20_15 (Ax := Ax) rich cc pa hψ hχ r sb]
end
/-- "(∃φ, θ) :. ψx .≡ₓ. φ!x : χx .≡ₓ. θ!x : φ!ẑ = θ!ẑ", each equivalence in the order of ∗20·01. -/
abbrev Two13 (as : Args) (ψ χ : RF) : RF := .ex (cl as) (.ex (cl as) (.conj (rshift (fitF as ψ)) (.conj (fitF as (lN as χ)) (identT (cl as) (bound 1) (bound 0)))))
section
include hψ hχ
/-- ∗20·13 (1), ∗20·14, second line [∗20·1 twice]: to have both (∃φ) and (∃θ) in front, ∗11·55 is
    wanted, that is, ∗10·35 under (∃φ). PM cite ∗11·55 for the same step in ∗14·111, and here nothing. -/
theorem p20_13_1 : Pr G Ax (.iff (Eq0 as ψ χ) (Two13 as ψ χ)) := by
  have pc := cl_pred pa
  have t1 := q_fit (G := G) (B := rnil) pa hψ
  have t2 : TY G (rpush (cl as) (rpush (cl as) rnil)) (.conj (fitF as (lN as χ)) (identT (cl as) (bound 1) (bound 0))) := ⟨q_fit pa (q_lN hχ _), q_id2 pa⟩
  have u1 : TY G (rpush (cl as) rnil) (.conj (fitF as ψ) (Cl0 as (lN as χ) (identT (cl as) (bound 1) (bound 0)))) := ⟨t1, pc, t2⟩
  have u2 : TY G (rpush (cl as) rnil) (.ex (cl as) (.conj (rshift (fitF as ψ)) (.conj (fitF as (lN as χ)) (identT (cl as) (bound 1) (bound 0))))) := ⟨pc, q_shift t1 _, t2⟩
  refine ex_iff rich cc pc u1 u2 fun g hg => ?_
  have k := cite10_35 rich cc (Ax := Ax) pc (p := rat g (fitF as ψ)) (qrat_ok hg t1) (u := rapply (under (openA (free g))) (.conj (fitF as (lN as χ)) (identT (cl as) (bound 1) (bound 0)))) (q_at t2 hg)
  have e : rat g (.ex (cl as) (.conj (rshift (fitF as ψ)) (.conj (fitF as (lN as χ)) (identT (cl as) (bound 1) (bound 0))))) =
      .ex (cl as) (.conj (rshift (rat g (fitF as ψ))) (rapply (under (openA (free g))) (.conj (fitF as (lN as χ)) (identT (cl as) (bound 1) (bound 0))))) := by
    show RF.ex _ (.conj (rapply (under (openA (free g))) (rshift (fitF as ψ))) _) = _
    rw [under_shift]
  rw [e]; exact k
end
include hψ
/-- ∗20·151, first line [∗20·15]: ψx .≡ₓ. φ!x :⊃. ẑ(ψz) = ẑ(φ!z). -/
theorem p20_151_a (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) {g : Nat} (hg : G g = some (cl as)) : Pr G Ax (.imp (Coex as ψ (lett as g)) (Eq0 as ψ (lett as g))) := by
  have l := q_lett hg
  have o2 := ok_same pa hψ l; have o3 := ok_Eq0 pa hψ l
  exact line [p20_15 (Ax := Ax) rich cc pa hψ l r sb]
/-- ∗20·151 (1) [∗10·11·28]: (∃φ) : ψx .≡ₓ. φ!x :⊃. (∃φ) . ẑ(ψz) = ẑ(φ!z). -/
theorem p20_151_1 (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) : Pr G Ax (.imp (compN as (maxOrder as + 1) ψ) (someEq as ψ)) := by
  have t : TY G (rpush (cl as) rnil) (allN as (.iff (lN as ψ) (cv as))) := allN_q pa ⟨⟨q_lN hψ _, cv_typed as _⟩, cv_typed as _, q_lN hψ _⟩
  have t' : TY G (rpush (cl as) rnil) (cel (eqC as (lN as ψ) (cv as))) := cel_typed (t_eqC pa (q_lN hψ _) (cv_typed as _))
  refine ex_imp rich cc (cl_pred pa) t t' fun g hg => ?_
  have e : rat g (allN as (.iff (lN as ψ) (cv as))) = Coex as ψ (lett as g) := by
    show rapply _ (allN as _) = _
    rw [apply_allN]
    show allN as (.iff (rapply _ (lN as ψ)) (rapply _ (cv as))) = _
    rw [open_cv, open_lN]
  rw [e, open_someEq]
  exact p20_151_a rich cc pa hψ r sb hg
/-- **∗20·151** [(1) . ∗12·1]. -/
theorem p20_151_lines (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) : Pr G Ax (someEq as ψ) :=
  .mp (qtrace_predicative.mpr r) (p20_151_1 rich cc pa hψ r sb)
/-- ∗20·2 (1) [∗20·15]. -/
theorem p20_2_1 (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) : Pr G Ax (.iff (Eq0 as ψ ψ) (Coex as ψ ψ)) := by
  have oH := ok_same pa hψ hψ; have oE := ok_Eq0 pa hψ hψ
  exact line [p20_15 (Ax := Ax) rich cc pa hψ hψ r sb]
include hχ hφ in
/-- **∗20·22** [∗20·15 . ∗10·301]. -/
theorem p20_22_lines (r : RedAt G Ax as φ) (r' : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as φ)) (sb' : HSubs G Ax (cl as) (fitF as ψ)) :
    Pr G Ax (.imp (.conj (Eq0 as φ ψ) (Eq0 as ψ χ)) (Eq0 as φ χ)) := by
  have o1 := ok_same pa hφ hψ; have o2 := ok_same pa hψ hχ; have o3 := ok_same pa hφ hχ
  have e1 := ok_Eq0 pa hφ hψ; have e2 := ok_Eq0 pa hψ hχ; have e3 := ok_Eq0 pa hφ hχ
  exact line [p20_15 (Ax := Ax) rich cc pa hφ hψ r sb, p20_15 (Ax := Ax) rich cc pa hψ hχ r' sb', sm_trans (Ax := Ax) rich cc pa hφ hψ hχ, p20_15 (Ax := Ax) rich cc pa hφ hχ r sb]
omit hψ
include hf hg'
/-- ∗20·111, second line [Fact . ∗10·11·21], φ being the name h:
    Hp .⊃:. φ!x .≡ₓ. ψ!x : f(ψ!ẑ) :≡_ψ: φ!x .≡ₓ. ψ!x : g(ψ!ẑ). -/
theorem p20_111_a {h : Nat} (hh : G h = some (cl as)) :
    Pr G Ax (.imp (.all (cl as) (.iff f g')) (.all (cl as) (.iff (.conj (fitF as (lett as h)) f) (.conj (fitF as (lett as h)) g')))) := by
  have pc := cl_pred pa
  have t1 := q_fit (G := G) (B := rnil) pa (q_lett hh)
  have t : TY G (rpush (cl as) rnil) (.iff f g') := ⟨⟨hf, hg'⟩, hg', hf⟩
  have oA : OK G (.all (cl as) (.iff f g')) := ⟨pc, t⟩
  refine genC rich pc oA (u := .iff (.conj (fitF as (lett as h)) f) (.conj (fitF as (lett as h)) g')) ⟨⟨⟨t1, hf⟩, t1, hg'⟩, ⟨t1, hg'⟩, t1, hf⟩ fun g hg => ?_
  have i := QTrace.inst (Ax := Ax) hg t pc
  have i : Pr G Ax (.imp _ (.iff (rat g f) (rat g g'))) := i
  have o1 := qrat_ok hg t1; have o2 := qrat_ok hg hf; have o3 := qrat_ok hg hg'
  show Pr G Ax (.imp _ (.iff (.conj (rat g (fitF as (lett as h))) (rat g f)) (.conj (rat g (fitF as (lett as h))) (rat g g'))))
  generalize rat g (fitF as (lett as h)) = A at *
  exact line [i]
/-- ∗20·111 (1) [∗10·281 . ∗20·1]: Hp .⊃:. f{ẑ(φ!z)} .≡. g{ẑ(φ!z)}. -/
theorem p20_111_1 {h : Nat} (hh : G h = some (cl as)) : Pr G Ax (.imp (.all (cl as) (.iff f g')) (.iff (Cl0 as (lett as h) f) (Cl0 as (lett as h) g'))) := by
  have pc := cl_pred pa
  have t1 := q_fit (G := G) (B := rnil) pa (q_lett hh)
  have u1 : TY G (rpush (cl as) rnil) (.conj (fitF as (lett as h)) f) := ⟨t1, hf⟩
  have u2 : TY G (rpush (cl as) rnil) (.conj (fitF as (lett as h)) g') := ⟨t1, hg'⟩
  have tw : TY G (rpush (cl as) rnil) (.iff (.conj (fitF as (lett as h)) f) (.conj (fitF as (lett as h)) g')) := ⟨⟨u1, u2⟩, u2, u1⟩
  have oA : OK G (.all (cl as) (.iff f g')) := ⟨pc, ⟨hf, hg'⟩, hg', hf⟩
  have oB : OK G (.all (cl as) (.iff (.conj (fitF as (lett as h)) f) (.conj (fitF as (lett as h)) g'))) := ⟨pc, tw⟩
  have o1 : OK G (Cl0 as (lett as h) f) := ⟨pc, u1⟩; have o2 : OK G (Cl0 as (lett as h) g') := ⟨pc, u2⟩
  have k : Pr G Ax (.imp (.all (cl as) (.iff (.conj (fitF as (lett as h)) f) (.conj (fitF as (lett as h)) g'))) (.iff (Cl0 as (lett as h) f) (Cl0 as (lett as h) g'))) :=
    ex_iffC rich cc pc oB u1 u2 fun g hg => .inst hg tw pc
  exact line [p20_111_a rich cc pa hf hg' hh, k]
/-- **∗20·111** [(1) . ∗10·11·21]. -/
theorem p20_111_lines : Pr G Ax (.imp (.all (cl as) (.iff f g')) (.all (cl as) (.iff (cel (clv as (.base f))) (cel (clv as (.base g')))))) := by
  have t1 := cel_typed (t_clv (f := .base f) pa hf); have t2 := cel_typed (t_clv (f := .base g') pa hg')
  refine genC rich (cl_pred pa) ⟨cl_pred pa, ⟨hf, hg'⟩, hg', hf⟩ ⟨⟨t1, t2⟩, t2, t1⟩ fun h hh => ?_
  show Pr G Ax (.imp _ (.iff (rat h (cel (clv as (.base f)))) (rat h (cel (clv as (.base g'))))))
  rw [open_clv, open_clv]
  exact p20_111_1 rich cc pa hf hg' hh
omit hg'
/-- "(∃g) : f{ẑ(φ!z)} .≡_φ. g!{ẑ(φ!z)}". -/
abbrev Has112 (as : Args) (f : RF) : RF := .ex (cl (A1 (cl as))) (.all (cl as) (.iff (cel (clv as (.base (lift1 f)))) (cel (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0))))))))
/-- ∗20·112, "(1) . ∗20·111 .⊃⊢. Prop", (1) being ∗12·1 at f. It is carried through (∃g) by ∗10·11·28,
    not cited. The older proof turned (1) round and back. -/
theorem p20_112_a : Pr G Ax (.imp (compN (A1 (cl as)) (maxOrder (A1 (cl as)) + 1) f) (Has112 as f)) := by
  have pc := cl_pred pa
  have p1 := pa1 pc
  have t1 : TY G (rpush (cl as) (rpush (cl (A1 (cl as))) rnil)) (cel (clv as (.base (lift1 f)))) := cel_typed (t_clv (f := .base (lift1 f)) pa (q_lift hf _))
  have t2 : TY G (rpush (cl as) (rpush (cl (A1 (cl as))) rnil)) (cel (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0)))))) := cel_typed (c := .cls as (.base _) (.base _)) ⟨pa, cv_typed as _, _, .ap (.idx rfl) (.idx rfl)⟩
  have tW : TY G (rpush (cl (A1 (cl as))) rnil) (.all (cl as) (.iff (cel (clv as (.base (lift1 f)))) (cel (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0)))))))) := ⟨pc, ⟨t1, t2⟩, t2, t1⟩
  have tC : TY G (rpush (cl (A1 (cl as))) rnil) (allN (A1 (cl as)) (.iff (lN (A1 (cl as)) f) (cv (A1 (cl as))))) :=
    allN_q p1 ⟨⟨q_lN (as := A1 (cl as)) hf _, cv_typed _ _⟩, cv_typed _ _, q_lN (as := A1 (cl as)) hf _⟩
  refine ex_imp rich cc (cl_pred p1) tC tW fun F hF => ?_
  have e0 : rat F (allN (A1 (cl as)) (.iff (lN (A1 (cl as)) f) (cv (A1 (cl as))))) = .all (cl as) (.iff f (.atom (app (free F) (bound 0)))) := by
    show rapply _ (allN _ _) = _
    rw [apply_allN]
    show allN (A1 (cl as)) (.iff (rapply _ (lN (A1 (cl as)) f)) (rapply _ (cv (A1 (cl as))))) = _
    rw [open_cv, open_lN]; rfl
  have e : rat F (.all (cl as) (.iff (cel (clv as (.base (lift1 f)))) (cel (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0)))))))) = .all (cl as) (.iff (cel (clv as (.base f))) (cel (clv as (.base (.atom (app (free F) (bound 0))))))) := by
    show RF.all _ (.iff (rapply (under _) _) (rapply (under _) _)) = _
    rw [open_under_clv, open_under_app]
  rw [e0, e]
  exact p20_111_lines rich cc pa hf ⟨_, .ap (.var hF) (.idx rfl)⟩
/-- **∗20·112, ∗20·7, ∗21·112, ∗21·7** [∗12·1 . ∗20·111]. -/
theorem p20_112_lines (r : RedAt G Ax (A1 (cl as)) f) : Pr G Ax (Has112 as f) := .mp (qtrace_predicative.mpr r) (p20_112_a rich cc pa hf)
/-- ∗20·63, second line, with the printed "≡" [∗10·2; PM cite ∗10·12, which gives "⊃" alone]:
    (φ) . p ∨ f{ẑ(φ!z)} .≡: p .∨. (φ) . f{ẑ(φ!z)}. -/
theorem p20_63_b {p : RF} (hp : OK G p) : Pr G Ax (.iff (.all (cl as) (.disj (rshift p) (cel (clv as (.base f))))) (.disj p (.all (cl as) (cel (clv as (.base f)))))) :=
  cite10_2 rich cc (cl_pred pa) hp (cel_typed (t_clv (f := .base f) pa hf))
include hg'
omit rich in
/-- **∗20·64** [(∗20·07) . ∗10·14]. -/
theorem p20_64_lines {y : Nat} (hy : G y = some (cl as)) : Pr G Ax (.imp (.conj (.all (cl as) (cel (clv as (.base f)))) (.all (cl as) (cel (clv as (.base g'))))) (.conj (Cl0 as (lett as y) f) (Cl0 as (lett as y) g'))) := by
  have k := cite10_14 cc (cl_pred pa) (Ax := Ax) (cel_typed (t_clv (f := .base f) pa hf)) (cel_typed (t_clv (f := .base g') pa hg')) hy
  rw [open_clv, open_clv] at k; exact k
end Props

/-! ## 3. Membership -/

section Three
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ χ : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ)
include rich cc pa hψ
/-- ∗20·3, the line got by ∗10·43, with ∗10·11·281 not cited: x ∈ ẑ(ψz) .≡: (∃φ) : ψy ≡ φ!y : ψx. The premiss is
    the field `three` of `Lines3`. -/
theorem p20_3_c {u ψx : RF} (hu : TY G (rpush (cl as) rnil) u) (hx : OK G ψx)
    (three : ∀ g, G g = some (cl as) → HTrace G Ax (.iff (.conj (Coex as (lett as g) ψ) (rat g u)) (.conj (Coex as (lett as g) ψ) ψx))) :
    Pr G Ax (.iff (Cl0 as ψ u) (.ex (cl as) (.conj (fitF as ψ) (rshift ψx)))) :=
  ex_iff rich cc (cl_pred pa) (u := .conj (fitF as ψ) u) ⟨q_fit pa hψ, hu⟩ ⟨q_fit pa hψ, q_shift hx _⟩ fun g hg => by
    show Pr G Ax (.iff (.conj (rat g (fitF as ψ)) (rat g u)) (.conj (rat g (fitF as ψ)) (rat g (rshift ψx))))
    rw [open_fit, ratShift]; exact qtrace_predicative.mpr (three g hg)
variable (three : Pr G Ax (Coex as (inC as ψ) ψ)) (three' : Pr G Ax (Coex as (inC as χ) χ))
include three
/-- **∗20·32, ∗20·42, ∗21·32, ∗21·42** [∗20·3 . ∗20·15]; `three` is "∗20·3 . ∗10·11", the first line of ∗20·42. -/
theorem p20_32_lines (r' : RedAt G Ax as (inC as ψ)) (sb : HSubs G Ax (cl as) (fitF as (inC as ψ))) : Pr G Ax (Eq0 as (inC as ψ) ψ) := by
  have t := in_typed pa hψ
  have o1 := ok_same pa t hψ; have o2 := ok_Eq0 pa t hψ
  exact line [three, p20_15 (Ax := Ax) rich cc pa t hψ r' sb]
include hχ three'
/-- **∗20·31, ∗20·43, ∗21·31, ∗21·43** [∗20·15·3], ∗20·3 being put on each side under "≡ₓ". -/
theorem p20_31_lines (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) : Pr G Ax (.iff (Eq0 as ψ χ) (Coex as (inC as ψ) (inC as χ))) := by
  have t := in_typed pa hψ; have t' := in_typed pa hχ
  have o1 := ok_same pa hψ hχ; have o2 := ok_same pa t t'; have o3 := ok_Eq0 pa hψ hχ
  have o4 := ok_same pa t hψ; have o5 := ok_same pa t' hχ; have o6 := ok_same pa t hχ; have o7 := ok_same pa hχ t'; have o8 := ok_same pa hψ t; have o9 := ok_same pa hψ t'
  exact line [three, three', p20_15 (Ax := Ax) rich cc pa hψ hχ r sb, sm_symm (Ax := Ax) rich cc pa t hψ, sm_symm (Ax := Ax) rich cc pa t' hχ,
    sm_trans (Ax := Ax) rich cc pa t hψ hχ, sm_trans (Ax := Ax) rich cc pa t hχ t', sm_trans (Ax := Ax) rich cc pa hψ t t', sm_trans (Ax := Ax) rich cc pa hψ t' hχ]
/-- **∗20·33, ∗21·33** [(1) . ∗20·3], (1) being ∗20·31. -/
theorem p20_33_lines (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) : Pr G Ax (.iff (Eq0 as ψ χ) (Coex as (inC as ψ) χ)) := by
  have t := in_typed pa hψ; have t' := in_typed pa hχ
  have o2 := ok_same pa t t'; have o3 := ok_Eq0 pa hψ hχ
  have o5 := ok_same pa t' hχ; have o6 := ok_same pa t hχ; have o7 := ok_same pa hχ t'
  exact line [three', p20_31_lines rich cc pa hψ hχ three three' r sb, sm_symm (Ax := Ax) rich cc pa t' hχ, sm_trans (Ax := Ax) rich cc pa t t' hχ, sm_trans (Ax := Ax) rich cc pa t hχ t']
end Three

section Last
variable {a : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a)
include rich cc pa
/-- **∗20·35** [∗20·3 . ∗13·11], ∗20·3 being put on each side under "≡_φ". -/
theorem p20_35_lines (sy : HSymm G Ax a) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    Pr G Ax (.iff (ident' a x y) (.all (cl (A1 a)) (.iff (cel (memV a (free x))) (cel (memV a (free y)))))) := by
  have pc := cl_pred (pa1 pa)
  have t1 : ∀ {z}, G z = some a → TY G (rpush (cl (A1 a)) rnil) (cel (memV a (free z))) := fun hz => cel_typed (memV_typed (.var hz) pa)
  have t2 : ∀ {z}, G z = some a → TY G (rpush (cl (A1 a)) rnil) (.atom (app (bound 0) (free z))) := fun hz => ⟨_, .ap (.idx rfl) (.var hz)⟩
  have u1 : TY G (rpush (cl (A1 a)) rnil) (.iff (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y)))) := ⟨⟨t2 hx, t2 hy⟩, t2 hy, t2 hx⟩
  have u2 : TY G (rpush (cl (A1 a)) rnil) (.iff (cel (memV a (free x))) (cel (memV a (free y)))) := ⟨⟨t1 hx, t1 hy⟩, t1 hy, t1 hx⟩
  have k := all_iff (Ax := Ax) rich cc pc u1 u2 fun g hg => by
    have l : TY G (rpush a rnil) (lett (A1 a) g) := q_lett (as := A1 a) hg
    have three : ∀ z, G z = some a → Pr G Ax (.iff (rat g (cel (memV a (free z)))) (rat g (.atom (app (bound 0) (free z))))) := fun z hz =>
      qtrace_predicative.mpr (p20_3 (ψ := lett (A1 a) g) rich cc pa l hz (red_predicative (pa1 pa) rich cc hg)).five
    have o1 := qrat_ok hg (t1 hx); have o2 := qrat_ok hg (t1 hy); have o3 := qrat_ok hg (t2 hx); have o4 := qrat_ok hg (t2 hy)
    show Pr G Ax (.iff (.iff (rat g (.atom (app (bound 0) (free x)))) (rat g (.atom (app (bound 0) (free y))))) (.iff (rat g (cel (memV a (free x)))) (rat g (cel (memV a (free y))))))
    exact line [three x hx, three y hy]
  have o1 : OK G (ident' a x y) := q_ident pa (.var hx) (.var hy)
  have o2 : OK G (.all (cl (A1 a)) (.iff (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y))))) := ⟨pc, u1⟩
  have o3 : OK G (.all (cl (A1 a)) (.iff (cel (memV a (free x))) (cel (memV a (free y))))) := ⟨pc, u2⟩
  have c := cite13_11 (Ax := Ax) rich cc pa sy hx hy
  rw [← cl_P1] at c
  exact line [c, k]
variable {φ : RF} (hφ : TY G (rpush a rnil) φ)
include hφ
omit cc in
/-- ∗20·8, first line [∗13·3 . ∗10·11·21]: Hp .⊃:. φx ∨ ∼φx .≡ₓ: x = a .∨. x ≠ a. ∗13·3 is the case at a name y. -/
theorem p20_8_a {x : Nat} (hx : G x = some a) : Pr G Ax (.imp (rat x (.disj φ (.neg φ))) (Coex (A1 a) (.disj φ (.neg φ)) (.disj (eqz a x) (.neg (eqz a x))))) := by
  have tz : TY G (rpush a rnil) (eqz a x) := q_ident pa (.idx rfl) (.var hx)
  have t1 : TY G (rpush a rnil) (.disj φ (.neg φ)) := ⟨hφ, hφ⟩
  have t2 : TY G (rpush a rnil) (.disj (eqz a x) (.neg (eqz a x))) := ⟨tz, tz⟩
  refine genC rich pa (qrat_ok hx t1) (u := .iff (.disj φ (.neg φ)) (.disj (eqz a x) (.neg (eqz a x)))) ⟨⟨t1, t2⟩, t2, t1⟩ fun y hy => ?_
  have o1 := qrat_ok hy hφ; have o2 := qrat_ok hy tz; have o3 := qrat_ok hx hφ
  show Pr G Ax (.imp (.disj (rat x φ) (.neg (rat x φ))) (.iff (.disj (rat y φ) (.neg (rat y φ))) (.disj (rat y (eqz a x)) (.neg (rat y (eqz a x))))))
  exact line []
/-- **∗20·8** [∗20·15]. -/
theorem p20_8_lines {x : Nat} (hx : G x = some a) (r : RedAt G Ax (A1 a) (.disj φ (.neg φ))) (sb : HSubs G Ax (cl (A1 a)) (fitF (A1 a) (.disj φ (.neg φ)))) :
    Pr G Ax (.imp (rat x (.disj φ (.neg φ))) (Eq0 (A1 a) (.disj φ (.neg φ)) (.disj (eqz a x) (.neg (eqz a x))))) := by
  have tz : TY G (rpush a rnil) (eqz a x) := q_ident pa (.idx rfl) (.var hx)
  have t1 : TY G (rpush a rnil) (.disj φ (.neg φ)) := ⟨hφ, hφ⟩
  have t2 : TY G (rpush a rnil) (.disj (eqz a x) (.neg (eqz a x))) := ⟨tz, tz⟩
  have oH : OK G (rat x (.disj φ (.neg φ))) := qrat_ok hx t1
  have o4 := ok_same (as := A1 a) (pa1 pa) t1 t2; have o5 := ok_Eq0 (as := A1 a) (pa1 pa) t1 t2
  exact line [p20_8_a rich pa hφ hx, p20_15 (Ax := Ax) rich cc (as := A1 a) (pa1 pa) t1 t2 r sb]
end Last
end M3

#print axioms M3.cite10_14
#print axioms M3.cite10_2
#print axioms M3.cite13_11
#print axioms M3.p20_11_a
#print axioms M3.p20_11_b
#print axioms M3.p20_11_lines
#print axioms M3.p20_18_lines
#print axioms M3.p20_13_1
#print axioms M3.p20_151_a
#print axioms M3.p20_151_1
#print axioms M3.p20_151_lines
#print axioms M3.p20_2_1
#print axioms M3.p20_22_lines
#print axioms M3.p20_111_a
#print axioms M3.p20_111_1
#print axioms M3.p20_111_lines
#print axioms M3.p20_112_a
#print axioms M3.p20_112_lines
#print axioms M3.p20_63_b
#print axioms M3.p20_64_lines
#print axioms M3.p20_3_c
#print axioms M3.p20_32_lines
#print axioms M3.p20_31_lines
#print axioms M3.p20_33_lines
#print axioms M3.p20_35_lines
#print axioms M3.p20_8_a
#print axioms M3.p20_8_lines
