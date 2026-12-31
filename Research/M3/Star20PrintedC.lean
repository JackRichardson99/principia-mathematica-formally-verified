import Research.M3.Star20PrintedB
/-
CC-112, CC-116 · The printed demonstrations of ∗20·4 ·41 ·51 ·52, and of ∗21·4 ·41.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

These were proved before (`g_4`, `m_41`, `star20_51`, `star20_52`), but not as PM prove them.
Here the statements are the same, and the lines and citations are those printed on p. 204
and p. 215. Completeness for quantifiers is not used, except where a cited earlier
proposition of these files uses it.

What is not taken from PM:
 * ∗20·4 cites ∗20·3 for a class of classes. That is ∗20·3 "one type up", which PM say
   (p. 209) is had by repeating the proof. It is repeated here (`Up3`, `up3`), with ∗20·7 in
   the place of ∗12·1, and ∗10·1 at a class in the place of ∗10·1 (`at_class`).
 * In ∗20·4 the class α stands outside "(∃φ)" on one side and inside on the other. The
   exchange is ∗11·23, not cited (`isCls_swap`).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- Syll, for formulas of any form. -/
theorem syll (cc : Closed Predicative G Ax) {p q r : RF} (h : Pr G Ax (.imp p q)) (k : Pr G Ax (.imp q r)) : Pr G Ax (.imp p r) := by
  have o := pr_ok cc h; have o' := pr_ok cc k
  have o1 : OK G p := o.1; have o2 : OK G q := o.2; have o3 : OK G r := o'.2
  exact line [h, k]
/-- ∗4·22, for formulas of any form. -/
theorem iff_syll (cc : Closed Predicative G Ax) {p q r : RF} (h : Pr G Ax (.iff p q)) (k : Pr G Ax (.iff q r)) : Pr G Ax (.iff p r) := by
  have o := pr_ok cc h; have o' := pr_ok cc k
  have o1 : OK G p := o.1.1; have o2 : OK G q := o.1.2; have o3 : OK G r := o'.1.2
  exact line [h, k]
/-- ∗4·21. -/
theorem iff_comm' (cc : Closed Predicative G Ax) {p q : RF} (h : Pr G Ax (.iff p q)) : Pr G Ax (.iff q p) := by
  have o := pr_ok cc h
  have o1 : OK G p := o.1.1; have o2 : OK G q := o.1.2
  exact line [h]
theorem iff_mp' (cc : Closed Predicative G Ax) {p q : RF} (k : Pr G Ax q) (h : Pr G Ax (.iff p q)) : Pr G Ax p := by
  have o := pr_ok cc h
  have o1 : OK G p := o.1.1; have o2 : OK G q := o.1.2
  exact line [h, k]
/-- Fact, the constant factor first. -/
theorem and_left (cc : Closed Predicative G Ax) {p q r : RF} (o3 : OK G r) (h : Pr G Ax (.imp p q)) : Pr G Ax (.imp (.conj r p) (.conj r q)) := by
  have o := pr_ok cc h
  have o1 : OK G p := o.1; have o2 : OK G q := o.2
  exact line [h]
/-- Imp, with ∗4·3. -/
theorem exp_uncurry (cc : Closed Predicative G Ax) {p q r : RF} (h : Pr G Ax (.imp q (.imp p r))) : Pr G Ax (.imp (.conj p q) r) := by
  have o := pr_ok cc h
  have o1 : OK G q := o.1; have o2 : OK G p := o.2.1; have o3 : OK G r := o.2.2
  exact line [h]
/-- ∗3·2. -/
theorem iff_intro (cc : Closed Predicative G Ax) {p q : RF} (h : Pr G Ax (.imp p q)) (k : Pr G Ax (.imp q p)) : Pr G Ax (.iff p q) := by
  have o := pr_ok cc h
  have o1 : OK G p := o.1; have o2 : OK G q := o.2
  exact line [h, k]
/-- Exp and Comm. -/
theorem exp_comm (cc : Closed Predicative G Ax) {p q r : RF} (h : Pr G Ax (.imp (.conj p q) r)) : Pr G Ax (.imp q (.imp p r)) := by
  have o := pr_ok cc h
  have o1 : OK G p := o.1.1; have o2 : OK G q := o.1.2; have o3 : OK G r := o.2
  exact line [h]

/-! ## 1. ∗20·3 one type up -/

section Up
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ : RF} {f f' : RF}
  (hψ : TY G (pushN as rnil) ψ) (hf : TY G (rpush (cl as) rnil) f) (hf' : TY G (rpush (cl as) rnil) f')
include rich cc pa hψ hf hf'
/-- ∗10·1 at a class: f{α} ≡_α f'{α} .⊃: f{ẑ(ψz)} ≡ f'{ẑ(ψz)}. No reducibility is wanted, since
    either side already says that some φ!ẑ has the extension of ψ. -/
theorem at_class : Pr G Ax (.imp (.all (cl as) (.iff (cel (clv as (.base f))) (cel (clv as (.base f'))))) (.iff (Cl0 as ψ f) (Cl0 as ψ f'))) := by
  have pc := cl_pred pa
  have t1 : TY G (rpush (cl as) rnil) (cel (clv as (.base f))) := cel_typed (t_clv (f := .base f) pa hf)
  have t2 : TY G (rpush (cl as) rnil) (cel (clv as (.base f'))) := cel_typed (t_clv (f := .base f') pa hf')
  have t : TY G (rpush (cl as) rnil) (.iff (cel (clv as (.base f))) (cel (clv as (.base f')))) := ⟨⟨t1, t2⟩, t2, t1⟩
  have oH : OK G (.all (cl as) (.iff (cel (clv as (.base f))) (cel (clv as (.base f'))))) := ⟨pc, t⟩
  have o1 : OK G (Cl0 as ψ f) := q_Cl0 pa hψ hf
  have o2 : OK G (Cl0 as ψ f') := q_Cl0 pa hψ hf'
  have inst : ∀ g, G g = some (cl as) → Pr G Ax (.imp (.all (cl as) (.iff (cel (clv as (.base f))) (cel (clv as (.base f'))))) (.iff (Cl0 as (lett as g) f) (Cl0 as (lett as g) f'))) := fun g hg => by
    have k := QTrace.inst (Ax := Ax) hg t pc
    have k : Pr G Ax (.imp _ (.iff (rat g (cel (clv as (.base f)))) (rat g (cel (clv as (.base f')))))) := k
    rw [open_clv, open_clv] at k; exact k
  have k1 := cl_E (Ax := Ax) rich pa (C := .imp (.all (cl as) (.iff (cel (clv as (.base f))) (cel (clv as (.base f'))))) (Cl0 as ψ f')) ⟨oH, o2⟩ hψ hf fun g hg => by
    have l := q_lett hg
    have u1 := ok_same pa l hψ; have u2 := qrat_ok hg hf; have u3 := ok_same pa l l
    have u4 : OK G (Cl0 as (lett as g) f) := q_Cl0 pa l hf
    have u5 : OK G (Cl0 as (lett as g) f') := q_Cl0 pa l hf'
    exact line [inst g hg, cl_I (Ax := Ax) pa l hf hg, sm_refl (Ax := Ax) rich pa l, p20_11 (Ax := Ax) rich cc pa l hψ hf']
  have k2 := cl_E (Ax := Ax) rich pa (C := .imp (.all (cl as) (.iff (cel (clv as (.base f))) (cel (clv as (.base f'))))) (Cl0 as ψ f)) ⟨oH, o1⟩ hψ hf' fun g hg => by
    have l := q_lett hg
    have u1 := ok_same pa l hψ; have u2 := qrat_ok hg hf'; have u3 := ok_same pa l l
    have u4 : OK G (Cl0 as (lett as g) f) := q_Cl0 pa l hf
    have u5 : OK G (Cl0 as (lett as g) f') := q_Cl0 pa l hf'
    exact line [inst g hg, cl_I (Ax := Ax) pa l hf' hg, sm_refl (Ax := Ax) rich pa l, p20_11 (Ax := Ax) rich cc pa l hψ hf]
  exact line [k1, k2]
end Up

/-- "χα .≡_α. F!α", F the loose variable. -/
abbrev CoUp (as : Args) (χ : RF) : RF := .all (cl as) (.iff (cel (clv as (.base (lift1 χ)))) (cel (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0)))))))
/-- The same for F a name. -/
abbrev CoAt (as : Args) (χ : RF) (F : Nat) : RF := .all (cl as) (.iff (cel (clv as (.base χ))) (cel (clv as (.base (.atom (app (free F) (bound 0)))))))
theorem open_CoUp (as : Args) (χ : RF) (F : Nat) : rat F (CoUp as χ) = CoAt as χ F := by
  show RF.all _ (.iff (rapply (under _) _) (rapply (under _) _)) = _
  rw [open_under_clv, open_under_app]
theorem CoUp_typed {as : Args} (pa : PredicativeA as) {χ : RF} (hχ : TY G (rpush (cl as) rnil) χ) : TY G (rpush (cl (A1 (cl as))) rnil) (CoUp as χ) := by
  have t1 : TY G (rpush (cl as) (rpush (cl (A1 (cl as))) rnil)) (cel (clv as (.base (lift1 χ)))) := cel_typed (t_clv (f := .base (lift1 χ)) pa (q_lift hχ _))
  have t2 : TY G (rpush (cl as) (rpush (cl (A1 (cl as))) rnil)) (cel (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0)))))) := cel_typed (c := .cls as (.base _) (.base _)) ⟨pa, cv_typed as _, _, .ap (.idx rfl) (.idx rfl)⟩
  exact ⟨cl_pred pa, ⟨t1, t2⟩, t2, t1⟩
/-- "ẑ(ψz) ∈ α̂(χα)", by ∗20·08. -/
abbrev memUp (as : Args) (ψ χ : RF) : CF := cls2 as χ (.cls as (.base (lN as ψ)) (.base (.atom (app (bound 1) (bound 0)))))
theorem cel_memUp (as : Args) (ψ χ : RF) : cel (memUp as ψ χ) = .ex (cl (A1 (cl as))) (.conj (CoUp as χ) (atF as ψ)) := by
  show RF.ex (P1 (cl as)) (.conj (CoUp as χ) (cel (.cls as (.base (lN as ψ)) (.base (.atom (app (bound 1) (bound 0))))))) = _
  rw [p20_1, cl_P1]

/-- The lines of ∗20·3 for ẑ(ψz) ∈ α̂(χα). -/
structure Up3 (G : RCtx) (Ax : RF → Prop) (as : Args) (ψ χ : RF) : Prop where
  /-- ẑ(ψz) ∈ α̂(χα) .≡ : (∃F) : χα ≡_α F!α : F!ẑ(ψz) [∗20·08·081] -/
  two : HTrace G Ax (.iff (cel (memUp as ψ χ)) (.ex (cl (A1 (cl as))) (.conj (CoUp as χ) (atF as ψ))))
  /-- χα ≡_α F!α . F!ẑ(ψz) .≡. χα ≡_α F!α . χ{ẑ(ψz)} [∗10·43] -/
  three : ∀ F, G F = some (cl (A1 (cl as))) → HTrace G Ax (.iff (.conj (CoAt as χ F) (Cl0 as ψ (.atom (app (free F) (bound 0))))) (.conj (CoAt as χ F) (Cl0 as ψ χ)))
  /-- … ≡ : (∃F) . χα ≡_α F!α : χ{ẑ(ψz)} [∗10·35] -/
  four : HTrace G Ax (.iff (.ex (cl (A1 (cl as))) (.conj (CoUp as χ) (atF as ψ))) (.conj (.ex (cl (A1 (cl as))) (CoUp as χ)) (Cl0 as ψ χ)))
  /-- … ≡ χ{ẑ(ψz)} [∗20·7 for ∗12·1] -/
  five : HTrace G Ax (.iff (cel (memUp as ψ χ)) (Cl0 as ψ χ))
section Up
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ χ : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (rpush (cl as) rnil) χ)
include rich cc pa hψ hχ
/-- **∗20·3 for classes of classes** [∗20·1 . ∗10·43 . ∗10·35 . ∗20·7], ∗12·1 being used at χ. -/
theorem up3 (r : RedAt G Ax (A1 (cl as)) χ) : Up3 G Ax as ψ χ := by
  have pP := cl_pred (pa1 (cl_pred pa))
  have tC := CoUp_typed (G := G) pa hχ
  have tA : TY G (rpush (cl (A1 (cl as))) rnil) (atF as ψ) := q_Cl0 pa (q_lN hψ _) ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  have tF : ∀ {F}, G F = some (cl (A1 (cl as))) → TY G (rpush (cl as) rnil) (.atom (app (free F) (bound 0))) := fun hF => ⟨_, .ap (.var hF) (.idx rfl)⟩
  have t : TY G (rpush (cl (A1 (cl as))) rnil) (.conj (CoUp as χ) (atF as ψ)) := ⟨tC, tA⟩
  have o1 : OK G (.ex (cl (A1 (cl as))) (.conj (CoUp as χ) (atF as ψ))) := ⟨pP, t⟩
  have o2 : OK G (.ex (cl (A1 (cl as))) (CoUp as χ)) := ⟨pP, tC⟩
  have o3 : OK G (Cl0 as ψ χ) := q_Cl0 pa hψ hχ
  have oC : ∀ {F}, G F = some (cl (A1 (cl as))) → OK G (CoAt as χ F) := fun hF => by have := qrat_ok hF tC; rwa [open_CoUp] at this
  have oF : ∀ {F}, G F = some (cl (A1 (cl as))) → OK G (Cl0 as ψ (.atom (app (free F) (bound 0)))) := fun hF => q_Cl0 pa hψ (tF hF)
  have three : ∀ F, G F = some (cl (A1 (cl as))) → Pr G Ax (.iff (.conj (CoAt as χ F) (Cl0 as ψ (.atom (app (free F) (bound 0))))) (.conj (CoAt as χ F) (Cl0 as ψ χ))) := fun F hF => by
    have u1 := oC hF; have u2 := oF hF
    exact line [at_class (Ax := Ax) rich cc pa hψ hχ (tF hF)]
  have f1 : Pr G Ax (.imp (.ex (cl (A1 (cl as))) (.conj (CoUp as χ) (atF as ψ))) (.conj (.ex (cl (A1 (cl as))) (CoUp as χ)) (Cl0 as ψ χ))) := exE rich pP ⟨o2, o3⟩ t fun F hF => by
    have k := QTrace.exI (Ax := Ax) hF tC pP
    show Pr G Ax (.imp (.conj (rat F (CoUp as χ)) (rat F (atF as ψ))) _)
    rw [open_CoUp] at k ⊢; rw [open_atF]
    have u1 := oC hF; have u2 := oF hF
    exact line [k, three F hF]
  have f2 : Pr G Ax (.imp (.ex (cl (A1 (cl as))) (CoUp as χ)) (.imp (Cl0 as ψ χ) (.ex (cl (A1 (cl as))) (.conj (CoUp as χ) (atF as ψ))))) := exE rich pP ⟨o3, o1⟩ tC fun F hF => by
    have k := QTrace.exI (Ax := Ax) hF t pP
    have k : Pr G Ax (.imp (.conj (rat F (CoUp as χ)) (rat F (atF as ψ))) _) := k
    rw [open_CoUp, open_atF] at k; rw [open_CoUp]
    have u1 := oC hF; have u2 := oF hF
    exact line [k, three F hF]
  have some : Pr G Ax (.ex (cl (A1 (cl as))) (CoUp as χ)) := p20_112 rich cc pa hχ r
  have four : Pr G Ax (.iff (.ex (cl (A1 (cl as))) (.conj (CoUp as χ) (atF as ψ))) (.conj (.ex (cl (A1 (cl as))) (CoUp as χ)) (Cl0 as ψ χ))) := line [f1, f2]
  have five : Pr G Ax (.iff (.ex (cl (A1 (cl as))) (.conj (CoUp as χ) (atF as ψ))) (Cl0 as ψ χ)) := line [four, some]
  have two : Pr G Ax (.iff (.ex (cl (A1 (cl as))) (.conj (CoUp as χ) (atF as ψ))) (.ex (cl (A1 (cl as))) (.conj (CoUp as χ) (atF as ψ)))) := line []
  refine ⟨?_, fun F hF => qtrace_predicative.mp (three F hF), qtrace_predicative.mp four, ?_⟩ <;> rw [cel_memUp]
  · exact qtrace_predicative.mp two
  · exact qtrace_predicative.mp five
end Up

/-! ## 2. ∗20·4 and ∗20·41, ∗21·4 and ∗21·41 -/

/-- "α = ẑ(φ!z)", φ the loose variable, α the next. -/
abbrev Kb (as : Args) : RF := cel (.cls as (.base (cv as)) (.base (identT (cl as) (bound 2) (bound 0))))
/-- The same for α the name h. -/
abbrev Kn (as : Args) (h : Nat) : RF := Cl0 as (cv as) (identT (cl as) (free h) (bound 0))
theorem under_cv (as : Args) (h : Nat) : rapply (undN (lenA as) (under (openA (free h)))) (cv as) = cv as := by
  show RF.atom (act _ _) = _
  rw [act_sp _ _ _ fun _ h => undN_lt _ h]
  exact congrArg (fun t => RF.atom (sp _ t)) (undN_bound (lenA as) (under (openA (free h))) 0 0 rfl)
theorem open_Kb (as : Args) (h : Nat) : rapply (under (openA (free h))) (Kb as) = Kn as h := by
  show rapply _ (cel (.cls as (.base (cv as)) (.base (identT (cl as) (bound 2) (bound 0))))) = _
  rw [p20_1, apply_Cl0, under_cv, r_ident]; rfl
theorem open_Kn (as : Args) (h g : Nat) : rat g (Kn as h) = Cl0 as (lett as g) (identT (cl as) (free h) (bound 0)) := by
  show rapply _ _ = _
  rw [open_Cl0, open_cv, r_ident]; rfl
theorem Kn_typed {as : Args} (pa : PredicativeA as) {h : Nat} (hh : G h = some (cl as)) : TY G (rpush (cl as) rnil) (Kn as h) :=
  q_Cl0 pa (cv_typed as _) (q_ident (cl_pred pa) (.var hh) (.idx rfl))
section Four
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ : RF} (hψ : TY G (pushN as rnil) ψ)
include rich cc pa hψ
/-- ẑ(ψz) being put for α in "(∃φ) . α = ẑ(φ!z)": the class may be read inside "(∃φ)" (∗11·23). -/
theorem isCls_swap : Pr G Ax (.iff (Cl0 as ψ (isCls as)) (someEq as ψ)) := by
  have pc := cl_pred pa
  have tC : TY G (rpush (cl as) rnil) (isCls as) := isCls_typed pa rnil
  have tE : TY G (rpush (cl as) rnil) (cel (eqC as (lN as ψ) (cv as))) := cel_typed (t_eqC pa (q_lN hψ _) (cv_typed as _))
  have oE : OK G (someEq as ψ) := ⟨pc, tE⟩
  have oC : OK G (Cl0 as ψ (isCls as)) := q_Cl0 pa hψ tC
  have e : ∀ h, rat h (isCls as) = .ex (cl as) (Kn as h) := fun h => by
    show RF.ex (cl as) (rapply (under (openA (free h))) (Kb as)) = _; rw [open_Kb]
  have k1 : Pr G Ax (.imp (Cl0 as ψ (isCls as)) (someEq as ψ)) := cl_E rich pa oE hψ tC fun h hh => by
    rw [e]
    have tK := Kn_typed (G := G) pa hh
    have o1 := ok_same pa (q_lett hh) hψ
    have o2 : OK G (.ex (cl as) (Kn as h)) := ⟨pc, tK⟩
    have k := exE (Ax := Ax) rich pc (C := .imp (Coex as (lett as h) ψ) (someEq as ψ)) ⟨o1, oE⟩ tK fun g hg => by
      rw [open_Kn]
      have l := q_lett hg
      have i := QTrace.exI (Ax := Ax) hg tE pc
      rw [open_someEq] at i
      have j := cl_I (Ax := Ax) (ψ := ψ) pa hψ (q_Cl0 pa (q_lN l _) (q_id2 pa)) hh
      rw [open_Eq] at j
      exact exp_comm cc (syll cc j i)
    exact line [k]
  have k2 : Pr G Ax (.imp (someEq as ψ) (Cl0 as ψ (isCls as))) := exE rich pc oC tE fun g hg => by
    rw [open_someEq]
    have l := q_lett hg
    refine cl_E rich pa oC hψ (q_Cl0 pa (q_lN l _) (q_id2 pa)) fun h hh => ?_
    rw [open_Eq]
    have tK := Kn_typed (G := G) pa hh
    have i := QTrace.exI (Ax := Ax) hg tK pc
    rw [open_Kn] at i
    have j := cl_I (Ax := Ax) pa hψ tC hh
    rw [e] at j
    have o1 := ok_same pa (q_lett hh) hψ
    exact syll cc (and_left cc o1 i) j
  exact line [k1, k2]
/-- **∗20·4, ∗21·4** [∗20·3 . (∗20·03)], ∗20·3 being that for classes of classes. -/
theorem p20_4 (r : RedAt G Ax (A1 (cl as)) (isCls as)) : Pr G Ax (.iff (cel (memUp as ψ (isCls as))) (someEq as ψ)) := by
  have tC : TY G (rpush (cl as) rnil) (isCls as) := isCls_typed pa rnil
  exact iff_syll cc (qtrace_predicative.mpr (up3 (Ax := Ax) rich cc pa hψ tC r).five) (isCls_swap (Ax := Ax) rich cc pa hψ)
/-- **∗20·41, ∗21·41** [∗20·4·151]. -/
theorem p20_41 (r : RedAt G Ax as ψ) (s : RedAt G Ax (A1 (cl as)) (isCls as)) : Pr G Ax (cel (memUp as ψ (isCls as))) := by
  exact iff_mp' cc (p20_151 (Ax := Ax) rich cc pa hψ r) (p20_4 (Ax := Ax) rich cc pa hψ s)
end Four

/-! ## 3. ∗20·51 and ∗20·52 -/

section Desc
variable {a : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) {φ : RF} (hφ : TY G (rpush a rnil) φ)
/-- "(ιx)(φx) ∈ α .≡. b ∈ α", α being ẑ(ψ!z) with ψ the name g. -/
abbrev same51 (a : RTy) (φ : RF) (b g : Nat) : RF := .iff (cel (.scope a (.base φ) (mem1 a (lN (A1 a) (lett (A1 a) g)) (bound 0)))) (cel (mem1 a (lett (A1 a) g) (free b)))
theorem open_same51 (a : RTy) (φ : RF) (b g : Nat) : rat g (cel (.iff (.scope a (.base (lift1 φ)) (.cls (A1 a) (.base (lN (A1 a) (cv (A1 a)))) (.base (.atom (app (bound 0) (bound 1)))))) (memV a (free b)))) = same51 a φ b g := by
  refine (cel_apply _ (openA (free g))).symm.trans ?_
  show RF.iff (.ex a (.conj (isThe a (rapply (under (openA (free g))) (lift1 φ))) _)) _ = _
  rw [open_lift1]; rfl
include rich cc pa hφ
/-- ∗20·51, line (1) [∗20·5·3]: … :≡: ψ!(ιx)(φx) .≡. ψ!b. No ∗12·1, ψ!ẑ being predicative. -/
theorem p20_51a {b g : Nat} (hb : G b = some a) (hg : G g = some (cl (A1 a))) :
    Pr G Ax (.iff (same51 a φ b g) (.iff (cel (.scope a (.base φ) (.base (lett (A1 a) g)))) (.atom (app (free g) (free b))))) := by
  have l : TY G (rpush a rnil) (lett (A1 a) g) := q_lett (as := A1 a) hg
  have r := red_predicative (Ax := Ax) (pa1 pa) rich cc hg
  have k1 := p20_5 (Ax := Ax) rich cc pa hφ l r
  have k2 : Pr G Ax (.iff (cel (mem1 a (lett (A1 a) g) (free b))) (.atom (app (free g) (free b)))) := qtrace_predicative.mpr (p20_3 (ψ := lett (A1 a) g) rich cc pa l hb r).five
  have o1 := (pr_ok cc k1).1.1; have o2 := (pr_ok cc k1).1.2; have o3 := (pr_ok cc k2).1.1; have o4 := (pr_ok cc k2).1.2
  exact line [k1, k2]
/-- **∗20·51** [∗20·5·3 . ∗10·11 . ∗14·17]. `r12` is ∗12·1 at "x = b", which ∗14·17 wants. -/
theorem p20_51 (sy : HSymm G Ax a) {b : Nat} (hb : G b = some a) (r12 : HTrace G Ax (comp a (order a + 1) (eqz a b))) :
    Pr G Ax (cel (.iff (.scope a (.base φ) (.base (identT a (bound 0) (free b)))) (sameClasses a φ (free b)))) := by
  have pc := cl_pred (pa1 pa)
  have t := q_isThe pa hφ
  have tS : TY G (rpush (cl (A1 a)) rnil) (cel (.iff (.scope a (.base (lift1 φ)) (.cls (A1 a) (.base (lN (A1 a) (cv (A1 a)))) (.base (.atom (app (bound 0) (bound 1)))))) (memV a (free b)))) := cel_typed (q_same (G := G) pa hφ (.var hb)).2
  have tR : TY G (rpush (cl (A1 a)) rnil) (.iff (atThe a φ) (.atom (app (bound 0) (free b)))) := by
    rw [cl_P1]; have hP := pred_one pa; typ2
  -- ∗10·11
  have l2 : Pr G Ax (.iff (cel (sameClasses a φ (free b))) (.all (cl (A1 a)) (.iff (atThe a φ) (.atom (app (bound 0) (free b)))))) :=
    all_iff rich cc pc tS tR fun g hg => by
      rw [open_same51]
      have k := p20_51a (Ax := Ax) rich cc pa hφ hb hg
      have e : rat g (.iff (atThe a φ) (.atom (app (bound 0) (free b)))) = .iff (cel (.scope a (.base φ) (.base (lett (A1 a) g)))) (.atom (app (free g) (free b))) := by
        show RF.iff (.ex a (.conj (rapply (under (openA (free g))) (isThe a (lift1 φ))) _)) _ = _
        rw [← lift1_isThe, open_lift1]; rfl
      rw [e]; exact k
  rw [cl_P1] at l2
  have l3 := p14_17 (Ax := Ax) rich cc pa hφ sy hb r12
  simp only [elim] at l3
  have o1 := (pr_ok cc l2).1.1; have o2 := (pr_ok cc l2).1.2; have o3 := (pr_ok cc l3).1.1
  have l2 : Pr G Ax (.iff (cel (sameClasses a φ (free b))) (.all (P1 a) (.iff (atThe a φ) (.atom (app (bound 0) (free b)))))) := l2
  show Pr G Ax (.iff (Ds a φ (identT a (bound 0) (free b))) (cel (sameClasses a φ (free b))))
  exact line [l2, l3]
/-- **∗20·52** [∗20·51 . ∗10·11·281 . ∗14·204]. -/
theorem p20_52 (sy : HSymm G Ax a) (r12 : ∀ b, G b = some a → HTrace G Ax (comp a (order a + 1) (eqz a b))) :
    Pr G Ax (cel (.iff (.E a (.base φ)) (.ex a (sameClasses a (lift1 φ) (bound 0))))) := by
  have t1 : TY G (rpush a rnil) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))) := by typ2
  have t2 : TY G (rpush a rnil) (cel (sameClasses a (lift1 φ) (bound 0))) := cel_typed (q_same pa (q_lift hφ _) (.idx rfl))
  have l1 := ex_iff (Ax := Ax) rich cc pa t1 t2 fun b hb => by
    have k := p20_51 (Ax := Ax) rich cc pa hφ sy hb (r12 b hb)
    have e : rat b (cel (sameClasses a (lift1 φ) (bound 0))) = cel (sameClasses a φ (free b)) := by
      refine (cel_apply _ (openA (free b))).symm.trans ?_
      show RF.all _ (.iff (.ex a (.conj (isThe a (rapply (under (under (openA (free b)))) (lift1 (lift1 φ)))) _)) _) = _
      rw [lift1_under, open_lift1]; rfl
    have e' : rat b (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))) = Ds a φ (identT a (bound 0) (free b)) := by
      show RF.ex a (.conj (rapply (under (openA (free b))) (isThe a (lift1 φ))) _) = _
      rw [← lift1_isThe, open_lift1]; rfl
    rw [e, e']; exact k
  have l2 := p14_204 (Ax := Ax) rich cc pa hφ sy
  simp only [elim] at l2
  have o1 := (pr_ok cc l2).1.1; have o2 := (pr_ok cc l1).1.1; have o3 := (pr_ok cc l1).1.2
  show Pr G Ax (.iff (.ex a (isThe a φ)) (.ex a (cel (sameClasses a (lift1 φ) (bound 0)))))
  exact line [l1, l2]
end Desc
end M3

#print axioms M3.syll
#print axioms M3.iff_syll
#print axioms M3.iff_comm'
#print axioms M3.iff_mp'
#print axioms M3.and_left
#print axioms M3.exp_uncurry
#print axioms M3.iff_intro
#print axioms M3.exp_comm
#print axioms M3.at_class
#print axioms M3.open_CoUp
#print axioms M3.CoUp_typed
#print axioms M3.cel_memUp
#print axioms M3.up3
#print axioms M3.under_cv
#print axioms M3.open_Kb
#print axioms M3.open_Kn
#print axioms M3.Kn_typed
#print axioms M3.isCls_swap
#print axioms M3.p20_4
#print axioms M3.p20_41
#print axioms M3.open_same51
#print axioms M3.p20_51a
#print axioms M3.p20_51
#print axioms M3.p20_52
