import Research.M3.Star20AuditedB
/-
Audit of the numbers of ∗20 and ∗21 that had no class: ∗20·191, ·25, ·53, ·54, ·71, ·81 and ∗21·191, ·53, ·54, ·71.
Printed lines that were steps inside a proof, or were passed over, are stated here as theorems, in the
printed order and with the printed citations.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

As in `Star20Printed`, `as` is any list of arguments, so that each theorem serves ∗20·N (one argument) and
∗21·N (two). `p20_N_k` is a line, k being PM's number for it, or a letter where PM give none.

 * In ∗20·53 and ∗20·54 the real variable "α" is ẑ(φ!z), as in PM's own proof of ∗20·61. "∗10·1" and "∗10·24" are then
   cases of ∗10·1 and ∗10·24 for φ, by (∗20·07) and (∗20·071), and ∗12·1 is not wanted for them.
 * In ∗20·25 the class is ẑ(φz). `p20_25_wide` is what ∗20·17, the proposition that PM name for this case (p. 206), gives: the
   class with the whole line for its scope. The printed line has it in each equation separately.
 * In ∗20·81 PM use ∗10·121 for the point that "a" is of one type in (1) and (2). `p20_81_type` says it for our calculus.

∗20·19 and ∗21·19 need what PM do not cite; see `handover/fidelity-standard/AUDIT.md` §9.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

section Main
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ χ f : RF}

/-! ## 1. ∗20·191, ∗20·71 -/

section
variable (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ)
include pa in
theorem atF_typed {p : RF} (h : TY G (pushN as rnil) p) : TY G (rpush (cl (A1 (cl as))) rnil) (atF as p) := q_Cl0 pa (q_lN h _) ⟨_, .ap (.idx rfl) (.idx rfl)⟩
include rich cc pa hψ hχ
/-- ∗20·191, from left to right [∗20·18]: ẑ(ψz) = ẑ(χz) .⊃: (f) : f!ẑ(ψz) .≡. f!ẑ(χz). -/
theorem p20_191_a (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) : Pr G Ax (.imp (Eq0 as ψ χ) (.all (cl (A1 (cl as))) (.iff (atF as ψ) (atF as χ)))) := by
  have h1 := atF_typed (G := G) pa hψ; have h2 := atF_typed (G := G) pa hχ
  refine genC rich (cl_pred (pa1 (cl_pred pa))) (ok_Eq0 pa hψ hχ) (u := .iff (atF as ψ) (atF as χ)) ⟨⟨h1, h2⟩, h2, h1⟩ fun F hF => ?_
  show Pr G Ax (.imp _ (.iff (rat F (atF as ψ)) (rat F (atF as χ))))
  rw [open_atF, open_atF]
  exact p20_18_lines rich cc pa hψ hχ (f := .atom (app (free F) (bound 0))) ⟨_, .ap (.var hF) (.idx rfl)⟩ r sb
/-- ∗20·191 [∗10·22]: (f) : f!ẑ(ψz) .≡. f!ẑ(χz) :≡: (f) : f!ẑ(ψz) .⊃. f!ẑ(χz) :. (f) : f!ẑ(χz) .⊃. f!ẑ(ψz). -/
theorem p20_191_b : Pr G Ax (.iff (.all (cl (A1 (cl as))) (.iff (atF as ψ) (atF as χ))) (.conj (.all (cl (A1 (cl as))) (.imp (atF as ψ) (atF as χ))) (.all (cl (A1 (cl as))) (.imp (atF as χ) (atF as ψ))))) := by
  have h1 := atF_typed (G := G) pa hψ; have h2 := atF_typed (G := G) pa hχ
  exact all_conj rich cc (cl_pred (pa1 (cl_pred pa))) (u := .imp (atF as ψ) (atF as χ)) (w := .imp (atF as χ) (atF as ψ)) ⟨h1, h2⟩ ⟨h2, h1⟩
/-- **∗20·191** [∗20·18·19 . ∗10·22]. -/
theorem p20_191_lines (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) (red2 : ∀ g, G g = some (cl as) → RedAt G Ax (A1 (cl as)) (fitF as (lett as g))) :
    Pr G Ax (.iff (Eq0 as ψ χ) (.all (cl (A1 (cl as))) (.iff (atF as ψ) (atF as χ)))) := by
  have h1 := atF_typed (G := G) pa hψ; have h2 := atF_typed (G := G) pa hχ
  have pP := cl_pred (pa1 (cl_pred pa))
  have oE := ok_Eq0 pa hψ hχ
  have oA : OK G (.all (cl (A1 (cl as))) (.iff (atF as ψ) (atF as χ))) := ⟨pP, ⟨h1, h2⟩, h2, h1⟩
  have oB : OK G (.all (cl (A1 (cl as))) (.imp (atF as ψ) (atF as χ))) := ⟨pP, h1, h2⟩
  have oC : OK G (.all (cl (A1 (cl as))) (.imp (atF as χ) (atF as ψ))) := ⟨pP, h2, h1⟩
  exact line [p20_191_a rich cc pa hψ hχ r sb, p20_191_b rich cc pa hψ hχ, p20_19 (Ax := Ax) rich cc pa hψ hχ r sb red2]
/-- **∗21·191** [∗21·18·19]. ∗10·22 is not cited here, and is not used: "≡" gives "⊃" under "(f)" (∗10·11·27). -/
theorem p21_191_lines (r : RedAt G Ax as ψ) (sb : HSubs G Ax (cl as) (fitF as ψ)) (red2 : ∀ g, G g = some (cl as) → RedAt G Ax (A1 (cl as)) (fitF as (lett as g))) :
    Pr G Ax (.iff (Eq0 as ψ χ) (.all (cl (A1 (cl as))) (.iff (atF as ψ) (atF as χ)))) := by
  have h1 := atF_typed (G := G) pa hψ; have h2 := atF_typed (G := G) pa hχ
  have pP := cl_pred (pa1 (cl_pred pa))
  have oE := ok_Eq0 pa hψ hχ
  have t : TY G (rpush (cl (A1 (cl as))) rnil) (.iff (atF as ψ) (atF as χ)) := ⟨⟨h1, h2⟩, h2, h1⟩
  have oA : OK G (.all (cl (A1 (cl as))) (.iff (atF as ψ) (atF as χ))) := ⟨pP, t⟩
  have oB : OK G (.all (cl (A1 (cl as))) (.imp (atF as ψ) (atF as χ))) := ⟨pP, h1, h2⟩
  have k : Pr G Ax (.imp (.all (cl (A1 (cl as))) (.iff (atF as ψ) (atF as χ))) (.all (cl (A1 (cl as))) (.imp (atF as ψ) (atF as χ)))) :=
    genC rich pP oA (u := .imp (atF as ψ) (atF as χ)) ⟨h1, h2⟩ fun F hF => by
      have i := QTrace.inst (Ax := Ax) hF t pP
      have i : Pr G Ax (.imp _ (.iff (rat F (atF as ψ)) (rat F (atF as χ)))) := i
      have o1 := qrat_ok hF h1; have o2 := qrat_ok hF h2
      show Pr G Ax (.imp _ (.imp (rat F (atF as ψ)) (rat F (atF as χ))))
      exact line [i]
  exact line [p20_191_a rich cc pa hψ hχ r sb, k, p20_19 (Ax := Ax) rich cc pa hψ hχ r sb red2]
omit hψ hχ in
/-- **∗20·71, ∗21·71** [∗20·19]: α = β .≡: g!α .⊃_g. g!β, α and β being ẑ(φ!z) and ẑ(θ!z). -/
theorem p20_71_lines {x y : Nat} (hx : G x = some (cl as)) (hy : G y = some (cl as)) (sb : HSubs G Ax (cl as) (fitF as (lett as x)))
    (red2 : ∀ g, G g = some (cl as) → RedAt G Ax (A1 (cl as)) (fitF as (lett as g))) :
    Pr G Ax (.iff (Eq0 as (lett as x) (lett as y)) (.all (cl (A1 (cl as))) (.imp (atF as (lett as x)) (atF as (lett as y))))) :=
  p20_19 (Ax := Ax) rich cc pa (q_lett hx) (q_lett hy) (red_predicative pa rich cc hx) sb red2
/-- ∗20·25, the first step as ∗20·17 gives it: (α) : α = ẑ(ψz) .≡. α = ẑ(χz) :⊃: (∃φ) : φ!x .≡ₓ. ψx : φ!ẑ = ẑ(ψz) .≡. φ!ẑ = ẑ(χz). The printed line
    is "ẑ(ψz) = ẑ(ψz) .≡. ẑ(ψz) = ẑ(χz)", where each equation has its own "(∃φ)". -/
theorem p20_25_wide (r : RedAt G Ax as ψ) : Pr G Ax (.imp (.all (cl as) (cel (clv as (.base (.iff (cel (eqC as (cv as) (lN as ψ))) (cel (eqC as (cv as) (lN as χ)))))))) (Cl0 as ψ (.iff (cel (eqC as (cv as) (lN as ψ))) (cel (eqC as (cv as) (lN as χ)))))) := by
  have t1 : TY G (rpush (cl as) rnil) (cel (eqC as (cv as) (lN as ψ))) := cel_typed (t_eqC pa (cv_typed as _) (q_lN hψ _))
  have t2 : TY G (rpush (cl as) rnil) (cel (eqC as (cv as) (lN as χ))) := cel_typed (t_eqC pa (cv_typed as _) (q_lN hχ _))
  exact p20_17 (Ax := Ax) rich cc pa hψ r ⟨⟨t1, t2⟩, t2, t1⟩
end

/-! ## 2. ∗20·53, ∗20·54 -/

section
variable (hf : TY G (rpush (cl as) rnil) f) {y : Nat} (hy : G y = some (cl as)) (sb : ∀ g, G g = some (cl as) → HSubs G Ax (cl as) (fitF as (lett as g)))
/-- "β = α", β being the variable and α the name y. -/
abbrev isV (as : Args) (y : Nat) : RF := cel (eqC as (cv as) (lN as (lett as y)))
include pa hy in
theorem isV_typed : TY G (rpush (cl as) rnil) (isV as y) := cel_typed (t_eqC pa (cv_typed as _) (q_lN (q_lett hy) _))
include pa hf in
theorem fV_typed : TY G (rpush (cl as) rnil) (cel (clv as (.base f))) := cel_typed (t_clv (f := .base f) pa hf)
include pa hf hy
/-- ∗20·53, first line [∗10·1]: β = α .⊃_β. φβ :⊃: α = α .⊃. φα. -/
theorem p20_53_a : Pr G Ax (.imp (.all (cl as) (.imp (isV as y) (cel (clv as (.base f))))) (.imp (Eq0 as (lett as y) (lett as y)) (Cl0 as (lett as y) f))) := by
  have t : TY G (rpush (cl as) rnil) (.imp (isV as y) (cel (clv as (.base f)))) := ⟨isV_typed pa hy, fV_typed pa hf⟩
  have k := QTrace.inst (Ax := Ax) hy t (cl_pred pa)
  have k : Pr G Ax (.imp _ (.imp (rat y (isV as y)) (rat y (cel (clv as (.base f)))))) := k
  rw [isV, open_eqV, open_clv] at k
  exact k
include rich cc sb
/-- ∗20·53 (1) [∗20·2]: … ⊃: φα. -/
theorem p20_53_1 : Pr G Ax (.imp (.all (cl as) (.imp (isV as y) (cel (clv as (.base f))))) (Cl0 as (lett as y) f)) := by
  have l := q_lett (as := as) hy
  have o1 : OK G (.all (cl as) (.imp (isV as y) (cel (clv as (.base f))))) := ⟨cl_pred pa, isV_typed pa hy, fV_typed pa hf⟩
  have o2 := ok_Eq0 pa l l; have o3 : OK G (Cl0 as (lett as y) f) := q_Cl0 pa l hf
  exact line [p20_53_a (Ax := Ax) pa hf hy, p20_2 (Ax := Ax) rich cc pa l (red_predicative pa rich cc hy) (sb y hy)]
/-- ∗20·53, before (2) [∗20·18·21]: β = α .⊃: φα .⊃. φβ, β being the name g. ∗20·21 turns "β = α" for ∗20·18. -/
theorem p20_53_b {g : Nat} (hg : G g = some (cl as)) : Pr G Ax (.imp (Eq0 as (lett as g) (lett as y)) (.imp (Cl0 as (lett as y) f) (Cl0 as (lett as g) f))) := by
  have l := q_lett (as := as) hy; have l' := q_lett (as := as) hg
  have ry := red_predicative pa rich cc hy; have rg := red_predicative pa rich cc hg
  have o1 := ok_Eq0 pa l' l; have o2 := ok_Eq0 pa l l'
  have o3 : OK G (Cl0 as (lett as y) f) := q_Cl0 pa l hf; have o4 : OK G (Cl0 as (lett as g) f) := q_Cl0 pa l' hf
  exact line [p20_21 (Ax := Ax) rich cc pa l' l rg ry (sb g hg) (sb y hy), p20_18_lines rich cc pa l l' hf ry (sb y hy)]
/-- The next [Comm]: φα .⊃: β = α .⊃. φβ. -/
theorem p20_53_c {g : Nat} (hg : G g = some (cl as)) : Pr G Ax (.imp (Cl0 as (lett as y) f) (.imp (Eq0 as (lett as g) (lett as y)) (Cl0 as (lett as g) f))) := by
  have l := q_lett (as := as) hy; have l' := q_lett (as := as) hg
  have o1 := ok_Eq0 pa l' l
  have o3 : OK G (Cl0 as (lett as y) f) := q_Cl0 pa l hf; have o4 : OK G (Cl0 as (lett as g) f) := q_Cl0 pa l' hf
  exact line [p20_53_b rich cc pa hf hy sb hg]
/-- ∗20·53 (2) [∗10·11·21]: φα .⊃: β = α .⊃_β. φβ. -/
theorem p20_53_2 : Pr G Ax (.imp (Cl0 as (lett as y) f) (.all (cl as) (.imp (isV as y) (cel (clv as (.base f)))))) := by
  refine genC rich (cl_pred pa) (q_Cl0 pa (q_lett hy) hf) (u := .imp (isV as y) (cel (clv as (.base f)))) ⟨isV_typed pa hy, fV_typed pa hf⟩ fun g hg => ?_
  show Pr G Ax (.imp _ (.imp (rat g (isV as y)) (rat g (cel (clv as (.base f))))))
  rw [isV, open_eqV, open_clv]
  exact p20_53_c rich cc pa hf hy sb hg
/-- **∗20·53, ∗21·53** [(1) . (2)]. -/
theorem p20_53_lines : Pr G Ax (.iff (.all (cl as) (.imp (isV as y) (cel (clv as (.base f))))) (Cl0 as (lett as y) f)) := by
  have o1 : OK G (.all (cl as) (.imp (isV as y) (cel (clv as (.base f))))) := ⟨cl_pred pa, isV_typed pa hy, fV_typed pa hf⟩
  have o3 : OK G (Cl0 as (lett as y) f) := q_Cl0 pa (q_lett hy) hf
  exact line [p20_53_1 rich cc pa hf hy sb, p20_53_2 rich cc pa hf hy sb]
/-- ∗20·54, first line [∗20·18 . ∗10·11], at the name g for β: β = α . φβ .⊃. φα. -/
theorem p20_54_a {g : Nat} (hg : G g = some (cl as)) : Pr G Ax (.imp (.conj (Eq0 as (lett as g) (lett as y)) (Cl0 as (lett as g) f)) (Cl0 as (lett as y) f)) := by
  have l := q_lett (as := as) hy; have l' := q_lett (as := as) hg
  have o1 := ok_Eq0 pa l' l
  have o3 : OK G (Cl0 as (lett as y) f) := q_Cl0 pa l hf; have o4 : OK G (Cl0 as (lett as g) f) := q_Cl0 pa l' hf
  exact line [p20_18_lines rich cc pa l' l hf (red_predicative pa rich cc hg) (sb g hg)]
/-- ∗20·54 (1) [∗10·23]: (∃β) . β = α . φβ .⊃. φα. -/
theorem p20_54_1 : Pr G Ax (.imp (.ex (cl as) (.conj (isV as y) (cel (clv as (.base f))))) (Cl0 as (lett as y) f)) := by
  refine exE rich (cl_pred pa) (q_Cl0 pa (q_lett hy) hf) (u := .conj (isV as y) (cel (clv as (.base f)))) ⟨isV_typed pa hy, fV_typed pa hf⟩ fun g hg => ?_
  show Pr G Ax (.imp (.conj (rat g (isV as y)) (rat g (cel (clv as (.base f))))) _)
  rw [isV, open_eqV, open_clv]
  exact p20_54_a rich cc pa hf hy sb hg
/-- ∗20·54, before (2) [∗20·2 . ∗3·2]: φα .⊃. α = α . φα. -/
theorem p20_54_b : Pr G Ax (.imp (Cl0 as (lett as y) f) (.conj (Eq0 as (lett as y) (lett as y)) (Cl0 as (lett as y) f))) := by
  have l := q_lett (as := as) hy
  have o2 := ok_Eq0 pa l l; have o3 : OK G (Cl0 as (lett as y) f) := q_Cl0 pa l hf
  exact line [p20_2 (Ax := Ax) rich cc pa l (red_predicative pa rich cc hy) (sb y hy)]
/-- ∗20·54 (2) [∗10·24]: … ⊃. (∃β) . β = α . φβ. -/
theorem p20_54_2 : Pr G Ax (.imp (Cl0 as (lett as y) f) (.ex (cl as) (.conj (isV as y) (cel (clv as (.base f)))))) := by
  have l := q_lett (as := as) hy
  have t : TY G (rpush (cl as) rnil) (.conj (isV as y) (cel (clv as (.base f)))) := ⟨isV_typed pa hy, fV_typed pa hf⟩
  have k := QTrace.exI (Ax := Ax) hy t (cl_pred pa)
  have k : Pr G Ax (.imp (.conj (rat y (isV as y)) (rat y (cel (clv as (.base f))))) _) := k
  have e : rat y (isV as y) = Eq0 as (lett as y) (lett as y) := open_eqV as y _
  rw [e, open_clv] at k
  have o1 : OK G (.ex (cl as) (.conj (isV as y) (cel (clv as (.base f))))) := ⟨cl_pred pa, t⟩
  have o2 := ok_Eq0 pa l l; have o3 : OK G (Cl0 as (lett as y) f) := q_Cl0 pa l hf
  exact line [p20_54_b rich cc pa hf hy sb, k]
/-- **∗20·54, ∗21·54** [(1) . (2)]. -/
theorem p20_54_lines : Pr G Ax (.iff (.ex (cl as) (.conj (isV as y) (cel (clv as (.base f))))) (Cl0 as (lett as y) f)) := by
  have o1 : OK G (.ex (cl as) (.conj (isV as y) (cel (clv as (.base f))))) := ⟨cl_pred pa, isV_typed pa hy, fV_typed pa hf⟩
  have o3 : OK G (Cl0 as (lett as y) f) := q_Cl0 pa (q_lett hy) hf
  exact line [p20_54_1 rich cc pa hf hy sb, p20_54_2 rich cc pa hf hy sb]
end
end Main

/-! ## 3. ∗20·81 -/

section Last
variable {a b : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) {φ ψ : RF} (hφ : TY G (rpush a rnil) φ) (hψ : TY G (rpush b rnil) ψ)
/-- What PM take from ∗10·121: if the letter "a" of (1) is of the type of the arguments of φ, and the same letter in (2) is of that of ψ,
    the two types are one. In our calculus a name has one type. -/
theorem p20_81_type {x : Nat} (hx : G x = some a) (hx' : G x = some b) : a = b := Option.some.inj (hx.symm.trans hx')
include rich cc pa hφ hψ
/-- ∗20·81, third line [(1) . (2) . ∗10·121·13 . Comp], (1) and (2) being ∗20·8 at φ and at ψ. φ and ψ may be
    of different types to begin with; "a" being an argument of both makes the two types one (`p20_81_type`):
    Hp .⊃. x̂(φx ∨ ∼φx) = x̂(x = a .∨. x ≠ a) . x̂(ψx ∨ ∼ψx) = x̂(x = a .∨. x ≠ a). -/
theorem p20_81_3 {x : Nat} (hx : G x = some a) (hx' : G x = some b) (r : RedAt G Ax (A1 a) (.disj φ (.neg φ))) (r' : RedAt G Ax (A1 b) (.disj ψ (.neg ψ)))
    (sb : ∀ p, TY G (rpush a rnil) p → HSubs G Ax (cl (A1 a)) (fitF (A1 a) p)) :
    Pr G Ax (.imp (.conj (rat x (.disj φ (.neg φ))) (rat x (.disj ψ (.neg ψ))))
      (.conj (Eq0 (A1 a) (.disj φ (.neg φ)) (.disj (eqz a x) (.neg (eqz a x)))) (Eq0 (A1 a) (.disj ψ (.neg ψ)) (.disj (eqz a x) (.neg (eqz a x)))))) := by
  obtain rfl := p20_81_type hx hx'
  have tz : TY G (rpush a rnil) (eqz a x) := q_ident pa (.idx rfl) (.var hx)
  have t1 : TY G (rpush a rnil) (.disj φ (.neg φ)) := ⟨hφ, hφ⟩
  have t2 : TY G (rpush a rnil) (.disj ψ (.neg ψ)) := ⟨hψ, hψ⟩
  have t3 : TY G (rpush a rnil) (.disj (eqz a x) (.neg (eqz a x))) := ⟨tz, tz⟩
  have o1 : OK G (rat x (.disj φ (.neg φ))) := qrat_ok hx t1
  have o2 : OK G (rat x (.disj ψ (.neg ψ))) := qrat_ok hx t2
  have e1 := ok_Eq0 (as := A1 a) (pa1 pa) t1 t3; have e2 := ok_Eq0 (as := A1 a) (pa1 pa) t2 t3
  exact line [p20_8_lines (Ax := Ax) rich cc pa hφ hx r (sb _ t1), p20_8_lines (Ax := Ax) rich cc pa hψ hx r' (sb _ t2)]
/-- **∗20·81** [∗20·24]. The route wants ∗12·1 at "x = a .∨. x ≠ a" also. -/
theorem p20_81_lines {x : Nat} (hx : G x = some a) (hx' : G x = some b) (r : RedAt G Ax (A1 a) (.disj φ (.neg φ))) (r' : RedAt G Ax (A1 b) (.disj ψ (.neg ψ))) (r'' : RedAt G Ax (A1 a) (.disj (eqz a x) (.neg (eqz a x))))
    (sb : ∀ p, TY G (rpush a rnil) p → HSubs G Ax (cl (A1 a)) (fitF (A1 a) p)) :
    Pr G Ax (.imp (.conj (rat x (.disj φ (.neg φ))) (rat x (.disj ψ (.neg ψ)))) (Eq0 (A1 a) (.disj φ (.neg φ)) (.disj ψ (.neg ψ)))) := by
  obtain rfl := p20_81_type hx hx'
  have tz : TY G (rpush a rnil) (eqz a x) := q_ident pa (.idx rfl) (.var hx)
  have t1 : TY G (rpush a rnil) (.disj φ (.neg φ)) := ⟨hφ, hφ⟩
  have t2 : TY G (rpush a rnil) (.disj ψ (.neg ψ)) := ⟨hψ, hψ⟩
  have t3 : TY G (rpush a rnil) (.disj (eqz a x) (.neg (eqz a x))) := ⟨tz, tz⟩
  have p1 := pa1 pa
  have o1 : OK G (rat x (.disj φ (.neg φ))) := qrat_ok hx t1
  have o2 : OK G (rat x (.disj ψ (.neg ψ))) := qrat_ok hx t2
  have e1 := ok_Eq0 (as := A1 a) p1 t1 t3; have e2 := ok_Eq0 (as := A1 a) p1 t2 t3; have e3 := ok_Eq0 (as := A1 a) p1 t1 t2
  exact line [p20_81_3 rich cc pa hφ hψ hx hx r r' sb, p20_24 (Ax := Ax) rich cc (as := A1 a) p1 (φ := .disj (eqz a x) (.neg (eqz a x))) t1 t2 t3 r'' r r' (sb _ t3) (sb _ t1) (sb _ t2)]
end Last
end M3
#print axioms M3.atF_typed
#print axioms M3.p20_191_a
#print axioms M3.p20_191_b
#print axioms M3.p20_191_lines
#print axioms M3.p21_191_lines
#print axioms M3.p20_71_lines
#print axioms M3.p20_25_wide
#print axioms M3.isV_typed
#print axioms M3.fV_typed
#print axioms M3.p20_53_a
#print axioms M3.p20_53_1
#print axioms M3.p20_53_b
#print axioms M3.p20_53_c
#print axioms M3.p20_53_2
#print axioms M3.p20_53_lines
#print axioms M3.p20_54_a
#print axioms M3.p20_54_1
#print axioms M3.p20_54_b
#print axioms M3.p20_54_2
#print axioms M3.p20_54_lines
#print axioms M3.p20_81_type
#print axioms M3.p20_81_3
#print axioms M3.p20_81_lines
