import Research.M3.Star20PrintedC
/-
CC-112, CC-116 · The printed demonstrations of ∗20·55 to ·59 and ∗21·55 to ·58: classes and
descriptions of classes.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

"(ια)(fα)" is by ∗20·072 (∃β) : fα .≡_α. α = β : …β…, here `Iota as u h`, u being "fα" and
h being "…β…". The four proofs turn on one step, which PM take from ∗20·54 and ∗14·1:

    ẑ(ψz) = (ια)(fα) .≡ : fα .≡_α. α = ẑ(ψz)          (`iota_line`)

This is line (1) of ∗20·57. ∗20·54 is applied to the function "fα .≡_α. α = β" of β.

What is not taken from PM:
 * ∗20·54 gives a class the scope of the whole of that function; the lines after it have the class
   inside. For an extensional function the scope is indifferent, by ∗12·1; that is the last
   line of ∗20·3 again (`lines3`), and PM do not mention it here.
 * ∗20·54 has "β = α" and these propositions "α = β"; so ∗20·21, not cited.
 * "∗13·183" in ∗20·57 is applied to classes. Its analogue for classes is ∗20·25.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. The formulas -/

/-- "fα .≡_α. α = β", u being "fα", β the loose variable. -/
abbrev IsV (as : Args) (u : RF) : RF := .all (cl as) (.iff (lift1 u) (cel (eqC as (cv as) (lN as (cv as)))))
/-- "fα .≡_α. α = ẑ(ψz)". -/
abbrev IsC (as : Args) (u ψ : RF) : RF := .all (cl as) (.iff u (cel (eqC as (cv as) (lN as ψ))))
/-- ∗20·072: [(ια)(fα)] . h(ια)(fα). -/
abbrev Iota (as : Args) (u h : RF) : RF := .ex (cl as) (.conj (IsV as u) h)
theorem under_cv' (as : Args) (s : Action) : rapply (undN (lenA as) (under s)) (cv as) = cv as := by
  show RF.atom (act _ _) = _
  rw [act_sp _ _ _ fun _ h => undN_lt _ h]
  exact congrArg (fun t => RF.atom (sp _ t)) (undN_bound (lenA as) (under s) 0 0 rfl)
theorem under_eqV (as : Args) (s : Action) (p : RF) : rapply (under s) (cel (eqC as (cv as) (lN as p))) = cel (eqC as (cv as) (lN as (rapply (undN (lenA as) s) p))) := by
  refine (cel_apply (eqC as (cv as) (lN as p)) (under s)).symm.trans ?_
  show cel (.cls as (.base (rapply _ (cv as))) (.cls as (.base (rapply (undN (lenA as) (under (under s))) (lN as (lN as p)))) (.base (rapply (under (under _)) (identT _ _ _))))) = _
  rw [under_cv', apply_lN, apply_lN, r_ident]; rfl
theorem open_IsV (as : Args) (g : Nat) (u : RF) : rat g (IsV as u) = IsC as u (lett as g) := by
  show RF.all _ (.iff (rapply (under (openA (free g))) (lift1 u)) (rapply (under (openA (free g))) (cel (eqC as (cv as) (lN as (cv as)))))) = _
  rw [open_lift1, under_eqV, open_cv]
theorem lift_eqV (as : Args) (p : RF) : lift1 (cel (eqC as (cv as) (lN as p))) = cel (eqC as (cv as) (lN as (lN as p))) := under_eqV as weak p
theorem lift_clv (as : Args) (f : RF) : cel (clv as (.base (lift1 f))) = lift1 (cel (clv as (.base f))) := by
  show cel (.cls as (.base (cv as)) (.base (lift1 (lift1 f)))) = rapply (under weak) (cel (.cls as (.base (cv as)) (.base (lift1 f))))
  rw [p20_1, p20_1, apply_Cl0, under_cv', lift1_under]
/-- The descriptions of `ClassTheorems` are these. -/
theorem cel_iotaC (as : Args) (f : RF) (h : CF) : cel (iotaC as (.base f) h) = Iota as (cel (clv as (.base f))) (cel h) := by
  show RF.ex _ (.conj (.all _ (.iff (cel (clv as (.base (lift1 f)))) _)) _) = _
  rw [lift_clv]
section Types
variable {as : Args} (pa : PredicativeA as) {u h ψ : RF} (hu : TY G (rpush (cl as) rnil) u)
include pa
theorem q_eqV {B : RCtx} {p : RF} (hp : TY G (pushN as (rpush (cl as) B)) p) : TY G (rpush (cl as) B) (cel (eqC as (cv as) p)) := cel_typed (t_eqC pa (cv_typed as _) hp)
theorem q_eqV' (hψ : TY G (pushN as rnil) ψ) : TY G (rpush (cl as) rnil) (cel (eqC as (lN as ψ) (cv as))) := cel_typed (t_eqC pa (q_lN hψ _) (cv_typed as _))
include hu
theorem q_IsV : TY G (rpush (cl as) rnil) (IsV as u) :=
  have t := q_eqV (G := G) pa (B := rpush (cl as) rnil) (q_lN (cv_typed as rnil) _)
  ⟨cl_pred pa, ⟨q_lift hu _, t⟩, t, q_lift hu _⟩
theorem ok_IsC (hψ : TY G (pushN as rnil) ψ) : OK G (IsC as u ψ) :=
  have t := q_eqV (G := G) pa (B := rnil) (q_lN hψ _)
  ⟨cl_pred pa, ⟨hu, t⟩, t, hu⟩
theorem ok_Iota (hh : TY G (rpush (cl as) rnil) h) : OK G (Iota as u h) := ⟨cl_pred pa, q_IsV pa hu, hh⟩
end Types

/-! ## 2. The step by ∗20·54 -/

section Line
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ u : RF}
  (hψ : TY G (pushN as rnil) ψ) (hu : TY G (rpush (cl as) rnil) u)
  (sb : ∀ p, TY G (pushN as rnil) p → HSubs G Ax (cl as) (fitF as p))
include rich cc pa hψ hu sb
/-- φ!x ≡ₓ ψx .⊃ :. fα .≡_α. α = ẑ(φ!z) :≡: fα .≡_α. α = ẑ(ψz) [∗20·15 . ∗10·301]. -/
theorem IsC_ext {g : Nat} (hg : G g = some (cl as)) : Pr G Ax (.imp (Coex as (lett as g) ψ) (.iff (IsC as u (lett as g)) (IsC as u ψ))) := by
  have l := q_lett hg
  have tg := q_eqV (G := G) pa (B := rnil) (q_lN l _)
  have tψ := q_eqV (G := G) pa (B := rnil) (q_lN hψ _)
  refine all_iffC rich cc (cl_pred pa) (ok_same pa l hψ) (u := .iff u (cel (eqC as (cv as) (lN as (lett as g))))) (w := .iff u (cel (eqC as (cv as) (lN as ψ)))) ⟨⟨hu, tg⟩, tg, hu⟩ ⟨⟨hu, tψ⟩, tψ, hu⟩ fun k hk => ?_
  show Pr G Ax (.imp _ (.iff (.iff (rat k u) (rat k (cel (eqC as (cv as) (lN as (lett as g)))))) (.iff (rat k u) (rat k (cel (eqC as (cv as) (lN as ψ)))))))
  rw [open_eqV, open_eqV]
  have lk := q_lett hk
  have rk := red_predicative (Ax := Ax) pa rich cc hk
  have o1 := ok_same pa l hψ; have o2 := ok_same pa hψ l; have o3 := ok_same pa lk l; have o4 := ok_same pa lk hψ
  have o5 := ok_Eq0 pa lk l; have o6 := ok_Eq0 pa lk hψ; have o7 := qrat_ok hk hu
  exact line [p20_15 (Ax := Ax) rich cc pa lk l rk (sb _ lk), p20_15 (Ax := Ax) rich cc pa lk hψ rk (sb _ lk), sm_symm (Ax := Ax) rich cc pa l hψ, sm_trans (Ax := Ax) rich cc pa lk l hψ, sm_trans (Ax := Ax) rich cc pa lk hψ l]
/-- The class may be read with the smaller scope in "fα .≡_α. α = ẑ(ψz)" [∗12·1, as in ∗20·3]. -/
theorem IsC_scope (r : RedAt G Ax as ψ) : Pr G Ax (.iff (Cl0 as ψ (IsV as u)) (IsC as u ψ)) :=
  qtrace_predicative.mpr (lines3 (Ax := Ax) rich cc pa hψ (q_IsV pa hu) (ok_IsC pa hu hψ) (fun g hg => by
    rw [open_IsV]; exact IsC_ext (Ax := Ax) rich cc pa hψ hu sb hg) r).five
/-- **ẑ(ψz) = (ια)(fα) .≡ : fα .≡_α. α = ẑ(ψz)** [∗14·1 . ∗20·54], line (1) of ∗20·57. -/
theorem iota_line (r : RedAt G Ax as ψ) : Pr G Ax (.iff (Iota as u (cel (eqC as (lN as ψ) (cv as)))) (IsC as u ψ)) := by
  have pc := cl_pred pa
  have tV := q_IsV (G := G) pa hu
  have t1 := q_eqV' (G := G) pa hψ
  have t2 := q_eqV (G := G) pa (B := rnil) (q_lN hψ _)
  have t3 : TY G (rpush (cl as) rnil) (cel (clv as (.base (IsV as u)))) := cel_typed (t_clv (f := .base _) pa tV)
  have k := ex_iff (Ax := Ax) rich cc pc (u := .conj (IsV as u) (cel (eqC as (lN as ψ) (cv as)))) (w := .conj (cel (eqC as (cv as) (lN as ψ))) (cel (clv as (.base (IsV as u))))) ⟨tV, t1⟩ ⟨t2, t3⟩ fun g hg => by
    show Pr G Ax (.iff (.conj (rat g (IsV as u)) (rat g (cel (eqC as (lN as ψ) (cv as))))) (.conj (rat g (cel (eqC as (cv as) (lN as ψ)))) (rat g (cel (clv as (.base (IsV as u)))))))
    have l := q_lett hg
    have rg := red_predicative (Ax := Ax) pa rich cc hg
    have k1 := IsC_scope (Ax := Ax) rich cc pa l hu sb rg
    have k2 := p20_21 (Ax := Ax) rich cc pa hψ l r rg (sb _ hψ) (sb _ l)
    rw [open_IsV, open_someEq, open_eqV, open_clv]
    have o1 := ok_IsC pa hu l; have o2 := ok_Eq0 pa hψ l; have o3 := ok_Eq0 pa l hψ
    have o4 : OK G (Cl0 as (lett as g) (IsV as u)) := q_Cl0 pa l tV
    generalize IsC as u (lett as g) = A at *
    generalize Eq0 as ψ (lett as g) = B at *
    generalize Eq0 as (lett as g) ψ = C at *
    generalize Cl0 as (lett as g) (IsV as u) = D at *
    exact line [k1, k2]
  exact iff_syll cc k (iff_syll cc (p20_54 (Ax := Ax) rich cc pa hψ tV r fun g hg => sb _ (q_lett hg)) (IsC_scope (Ax := Ax) rich cc pa hψ hu sb r))
end Line

/-! ## 3. ∗20·57, ·58, ∗21·57, ·58 -/

section Two
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ f g' : RF}
  (hψ : TY G (pushN as rnil) ψ) (hf : TY G (rpush (cl as) rnil) f) (hg' : TY G (rpush (cl as) rnil) g')
  (sb : ∀ p, TY G (pushN as rnil) p → HSubs G Ax (cl as) (fitF as p))
include rich cc pa hψ sb
/-- **∗20·58, ∗21·58** [∗4·2 . ∗10·11 . ∗20·54 . ∗14·1]. -/
theorem p20_58 (r : RedAt G Ax as ψ) : Pr G Ax (cel (.ex (cl as) (.conj (.all (cl as) (.iff (eqC as (cv as) (lN as (lN as ψ))) (eqC as (cv as) (lN as (cv as))))) (eqC as (lN as ψ) (cv as))))) := by
  have t := q_eqV (G := G) pa (B := rnil) (q_lN hψ _)
  -- α = ẑ(φz) .≡_α. α = ẑ(φz)
  have l1 : Pr G Ax (IsC as (cel (eqC as (cv as) (lN as ψ))) ψ) := gen0 rich (cl_pred pa) fun k hk => by
    have o := qrat_ok hk t
    show Pr G Ax (.iff (rat k (cel (eqC as (cv as) (lN as ψ)))) (rat k (cel (eqC as (cv as) (lN as ψ)))))
    generalize rat k (cel (eqC as (cv as) (lN as ψ))) = A at *
    exact line []
  have l2 := iff_mp' cc l1 (iota_line (Ax := Ax) rich cc pa hψ t sb r)
  show Pr G Ax (.ex (cl as) (.conj (.all (cl as) (.iff (cel (eqC as (cv as) (lN as (lN as ψ)))) (cel (eqC as (cv as) (lN as (cv as)))))) (cel (eqC as (lN as ψ) (cv as)))))
  rw [← lift_eqV]; exact l2
include hf hg'
/-- **∗20·57, ∗21·57** [∗14·1 . ∗20·54 : ∗14·1 : ∗13·183 . ∗20·54]. ∗13·183 is that for classes,
    which is ∗20·25. The route wants ∗12·1 at φ; `g_57` does without. -/
theorem p20_57 (r : RedAt G Ax as ψ) : Pr G Ax (cel (.imp (iotaC as (.base f) (eqC as (lN as ψ) (cv as))) (.iff (.cls as (.base ψ) (.base g')) (iotaC as (.base f) (clv as (.base g')))))) := by
  have pc := cl_pred pa
  have hu : TY G (rpush (cl as) rnil) (cel (clv as (.base f))) := cel_typed (t_clv (f := .base f) pa hf)
  have tg : TY G (rpush (cl as) rnil) (cel (clv as (.base g'))) := cel_typed (t_clv (f := .base g') pa hg')
  show Pr G Ax (.imp (cel (iotaC as (.base f) (eqC as (lN as ψ) (cv as)))) (.iff (cel (.cls as (.base ψ) (.base g'))) (cel (iotaC as (.base f) (clv as (.base g'))))))
  rw [cel_iotaC, cel_iotaC, p20_1]
  generalize cel (clv as (.base f)) = u at *
  have tV := q_IsV (G := G) pa hu
  have t1 := q_eqV' (G := G) pa hψ
  have t2 := q_eqV (G := G) pa (B := rnil) (q_lN hψ _)
  have oI := ok_IsC pa hu hψ
  -- (1)
  have l1 := iota_line (Ax := Ax) rich cc pa hψ hu sb r
  -- (2) and (1): Hp .⊃ :. g(ια)(fα) .≡ : (∃β) : α = ẑ(φz) .≡_α. α = β : gβ, then ∗13·183
  have l3 : Pr G Ax (.imp (IsC as u ψ) (.iff (Iota as u (cel (clv as (.base g')))) (.ex (cl as) (.conj (cel (eqC as (lN as ψ) (cv as))) (cel (clv as (.base g'))))))) :=
    ex_iffC rich cc pc oI (u := .conj (IsV as u) (cel (clv as (.base g')))) (w := .conj (cel (eqC as (lN as ψ) (cv as))) (cel (clv as (.base g')))) ⟨tV, tg⟩ ⟨t1, tg⟩ fun b hb => by
      have l := q_lett hb
      have tb := q_eqV (G := G) pa (B := rnil) (q_lN l _)
      have k1 : Pr G Ax (.imp (IsC as u ψ) (.iff (IsC as u (lett as b)) (.all (cl as) (.iff (cel (eqC as (cv as) (lN as ψ))) (cel (eqC as (cv as) (lN as (lett as b)))))))) :=
        all_iffC rich cc pc oI (u := .iff u (cel (eqC as (cv as) (lN as (lett as b))))) (w := .iff (cel (eqC as (cv as) (lN as ψ))) (cel (eqC as (cv as) (lN as (lett as b))))) ⟨⟨hu, tb⟩, tb, hu⟩ ⟨⟨t2, tb⟩, tb, t2⟩ fun k hk => by
          have i := QTrace.inst (Ax := Ax) hk (u := .iff u (cel (eqC as (cv as) (lN as ψ)))) ⟨⟨hu, t2⟩, t2, hu⟩ pc
          have i : Pr G Ax (.imp (IsC as u ψ) (.iff (rat k u) (rat k (cel (eqC as (cv as) (lN as ψ)))))) := i
          have o1 := qrat_ok hk hu; have o2 := qrat_ok hk t2; have o3 := qrat_ok hk tb
          show Pr G Ax (.imp _ (.iff (.iff (rat k u) (rat k (cel (eqC as (cv as) (lN as (lett as b)))))) (.iff (rat k (cel (eqC as (cv as) (lN as ψ)))) (rat k (cel (eqC as (cv as) (lN as (lett as b))))))))
          generalize rat k u = A at *
          generalize rat k (cel (eqC as (cv as) (lN as ψ))) = B at *
          generalize rat k (cel (eqC as (cv as) (lN as (lett as b)))) = C at *
          generalize IsC as u ψ = D at *
          exact line [i]
      have k2 := p20_25 (Ax := Ax) rich cc pa hψ l r (red_predicative pa rich cc hb) sb
      show Pr G Ax (.imp _ (.iff (.conj (rat b (IsV as u)) (rat b (cel (clv as (.base g'))))) (.conj (rat b (cel (eqC as (lN as ψ) (cv as)))) (rat b (cel (clv as (.base g')))))))
      rw [open_IsV, open_someEq]
      have o1 := (pr_ok cc k2).1.1; have o2 := (pr_ok cc k2).1.2; have o3 := qrat_ok hb tg; have o4 := ok_IsC pa hu l
      generalize IsC as u (lett as b) = A at *
      generalize RF.all (cl as) (.iff (cel (eqC as (cv as) (lN as ψ))) (cel (eqC as (cv as) (lN as (lett as b))))) = B at *
      generalize Eq0 as ψ (lett as b) = C at *
      generalize rat b (cel (clv as (.base g'))) = D at *
      generalize IsC as u ψ = E at *
      exact line [k1, k2]
  -- (∃β) . ẑ(φz) = β . gβ, by ∗20·21, and then ∗20·54
  have l4 := ex_iff (Ax := Ax) rich cc pc (u := .conj (cel (eqC as (lN as ψ) (cv as))) (cel (clv as (.base g')))) (w := .conj (cel (eqC as (cv as) (lN as ψ))) (cel (clv as (.base g')))) ⟨t1, tg⟩ ⟨t2, tg⟩ fun b hb => by
    have l := q_lett hb
    have k2 := p20_21 (Ax := Ax) rich cc pa hψ l r (red_predicative pa rich cc hb) (sb _ hψ) (sb _ l)
    show Pr G Ax (.iff (.conj (rat b (cel (eqC as (lN as ψ) (cv as)))) (rat b (cel (clv as (.base g'))))) (.conj (rat b (cel (eqC as (cv as) (lN as ψ)))) (rat b (cel (clv as (.base g'))))))
    rw [open_someEq, open_eqV]
    have o2 := (pr_ok cc k2).1.1; have o1 := (pr_ok cc k2).1.2; have o3 := qrat_ok hb tg
    generalize Eq0 as ψ (lett as b) = B at *
    generalize Eq0 as (lett as b) ψ = C at *
    generalize rat b (cel (clv as (.base g'))) = D at *
    exact line [k2]
  have l5 := iff_syll cc l4 (p20_54 (Ax := Ax) rich cc pa hψ hg' r fun g hg => sb _ (q_lett hg))
  have o1 := (pr_ok cc l1).1.1; have o2 := (pr_ok cc l5).1.1; have o3 := (pr_ok cc l5).1.2
  have o4 := ok_Iota (G := G) pa hu tg
  generalize Iota as u (cel (eqC as (lN as ψ) (cv as))) = A at *
  generalize IsC as u ψ = B at *
  generalize Iota as u (cel (clv as (.base g'))) = C at *
  generalize RF.ex (cl as) (.conj (cel (eqC as (lN as ψ) (cv as))) (cel (clv as (.base g')))) = D at *
  generalize Cl0 as ψ g' = E at *
  exact line [l1, l3, l5]
end Two

/-! ## 4. ∗20·55, ·56, ∗21·55, ·56 -/

/-- Substitution goes past the membership sign. -/
theorem apply_lNs (as : Args) : ∀ (k : Nat) (p : RF) (s : Action), rapply (undN (lenA as) (undN k s)) (lNs as k p) = lNs as k (rapply (undN (lenA as) s) p)
  | 0, _, _ => rfl
  | k+1, p, s => by
    show rapply (undN (lenA as) (undN k (under s))) (lNs as k (lN as p)) = lNs as k (lN as _)
    rw [apply_lNs as k (lN as p) (under s), apply_lN]
theorem act_sp1 (n : Nat) (s : Action) : ∀ (k : Nat) (t : T), k ≤ n → act (under (undN n s)) (sp1 k t) = sp1 k (act (under (undN n s)) t)
  | 0, _, _ => rfl
  | k+1, t, h => by
    show act _ (sp1 k (app t (bound (k+1)))) = sp1 k (app _ (bound (k+1)))
    rw [act_sp1 n s k _ (by omega)]
    refine congrArg (fun x => sp1 k (app (act (under (undN n s)) t) x)) ?_
    show liftT ((undN n s).idx k) = _
    rw [undN_lt s (by omega)]; rfl
theorem apply_inC (as : Args) (s : Action) (p : RF) : rapply (undN (lenA as) s) (inC as p) = inC as (rapply (undN (lenA as) s) p) := by
  refine (cel_apply (.cls as (.base (lNs as (lenA as) p)) (.base (.atom (sp1 (lenA as) (bound 0))))) _).symm.trans ?_
  show cel (.cls as (.base (rapply (undN (lenA as) (undN (lenA as) s)) (lNs as (lenA as) p))) (.base (.atom (act (under (undN (lenA as) s)) (sp1 (lenA as) (bound 0)))))) = _
  rw [apply_lNs as _ p s, act_sp1 _ _ _ _ (Nat.le_refl _)]; rfl
/-- "x ∈ α .≡ₓ. φx", α the loose variable, with the smallest scope. -/
abbrev memIs (as : Args) (ψ : RF) : RF := Coex as (inC as (cv as)) (lN as ψ)
theorem open_memIs (as : Args) (g : Nat) (ψ : RF) : rat g (memIs as ψ) = Coex as (inC as (lett as g)) ψ := by
  show rapply _ (allN as _) = _
  rw [apply_allN]
  show allN as (.iff (rapply _ (inC as (cv as))) (rapply _ (lN as ψ))) = _
  rw [apply_inC, open_cv, open_lN]
/-- "x ∈ ẑ(pz) .≡ₓ. px" for every p at which ∗12·1 holds: ∗20·3, or ∗21·3. -/
abbrev Has3 (G : RCtx) (Ax : RF → Prop) (as : Args) : Prop := ∀ p, TY G (pushN as rnil) p → RedAt G Ax as p → Pr G Ax (Coex as (inC as p) p)
theorem has3_1 {a : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) : Has3 G Ax (A1 a) := fun _ h r => p20_3all rich cc pa h r
theorem has3_2 {a b : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) : Has3 G Ax (A2 a b) := fun _ h r => p21_3all rich cc pa pb h r
section Three
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ : RF}
  (hψ : TY G (pushN as rnil) ψ) (sb : ∀ p, TY G (pushN as rnil) p → HSubs G Ax (cl as) (fitF as p)) (three : Has3 G Ax as)
include rich cc pa hψ sb three
/-- ∗20·55, line (1) [∗20·33 . ∗10·11]: x ∈ α .≡ₓ. φx :≡_α. α = ẑ(φz). No ∗12·1: α is ẑ(φ!z). -/
theorem p20_55a : Pr G Ax (IsC as (memIs as ψ) ψ) := gen0 rich (cl_pred pa) fun g hg => by
  show Pr G Ax (.iff (rat g (memIs as ψ)) (rat g (cel (eqC as (cv as) (lN as ψ)))))
  rw [open_memIs, open_eqV]
  have l := q_lett hg
  have rg := red_predicative (Ax := Ax) pa rich cc hg
  exact iff_comm' cc (p20_33 (Ax := Ax) rich cc pa l hψ (three _ l rg) rg (sb _ l))
/-- **∗20·55, ∗21·55** [∗20·33·54 . ∗14·1], "x ∈ α" being written out. -/
theorem p20_55 (r : RedAt G Ax as ψ) : Pr G Ax (Iota as (memIs as ψ) (cel (eqC as (lN as ψ) (cv as)))) := by
  have hu : TY G (rpush (cl as) rnil) (memIs as ψ) := q_co pa (in_typed pa (cv_typed as _)) (q_lN hψ _)
  exact iff_mp' cc (p20_55a (Ax := Ax) rich cc pa hψ sb three) (iota_line (Ax := Ax) rich cc pa hψ hu sb r)
/-- **∗20·56, ∗21·56** [∗20·55 . ∗14·21]. -/
theorem p20_56 (r : RedAt G Ax as ψ) : Pr G Ax (.ex (cl as) (IsV as (memIs as ψ))) := by
  have hu : TY G (rpush (cl as) rnil) (memIs as ψ) := q_co pa (in_typed pa (cv_typed as _)) (q_lN hψ _)
  have tV := q_IsV (G := G) pa hu
  have t1 := q_eqV' (G := G) pa hψ
  refine .mp (p20_55 (Ax := Ax) rich cc pa hψ sb three r) (ex_imp rich cc (cl_pred pa) ⟨tV, t1⟩ tV fun g hg => ?_)
  have o1 := qrat_ok hg tV; have o2 := qrat_ok hg t1
  show Pr G Ax (.imp (.conj (rat g (IsV as (memIs as ψ))) (rat g (cel (eqC as (lN as ψ) (cv as))))) (rat g (IsV as (memIs as ψ))))
  generalize rat g (IsV as (memIs as ψ)) = A at *
  generalize rat g (cel (eqC as (lN as ψ) (cv as))) = B at *
  exact line []
omit three
/-- ∗20·55 as `m_55` states it: "α!x .≡ₓ. φx" for "x ∈ α .≡ₓ. φx", α having the larger scope. The
    lines are the same, with ∗20·15 in the place of ∗20·33. -/
theorem p20_55' (r : RedAt G Ax as ψ) : Pr G Ax (cel (iotaC as (.base (fitF as ψ)) (eqC as (lN as ψ) (cv as)))) := by
  have tf := q_fit (G := G) (B := rnil) pa hψ
  have hu : TY G (rpush (cl as) rnil) (cel (clv as (.base (fitF as ψ)))) := cel_typed (t_clv (f := .base _) pa tf)
  rw [cel_iotaC]
  refine iff_mp' cc (gen0 rich (cl_pred pa) fun g hg => ?_) (iota_line (Ax := Ax) rich cc pa hψ hu sb r)
  show Pr G Ax (.iff (rat g (cel (clv as (.base (fitF as ψ))))) (rat g (cel (eqC as (cv as) (lN as ψ)))))
  rw [open_clv, open_eqV]
  have l := q_lett hg
  have rg := red_predicative (Ax := Ax) pa rich cc hg
  have k1 : Pr G Ax (.iff (Cl0 as (lett as g) (fitF as ψ)) (Coex as (lett as g) ψ)) := qtrace_predicative.mpr (lines3 (Ax := Ax) rich cc pa l tf (ok_same pa l hψ) (fun h hh => by
    rw [open_fit]
    have lh := q_lett hh
    have o1 := ok_same pa lh l; have o2 := ok_same pa lh hψ; have o3 := ok_same pa l hψ; have o4 := ok_same pa l lh
    exact line [sm_symm (Ax := Ax) rich cc pa lh l, sm_trans (Ax := Ax) rich cc pa lh l hψ, sm_trans (Ax := Ax) rich cc pa l lh hψ]) rg).five
  exact iff_syll cc k1 (p20_15 (Ax := Ax) rich cc pa l hψ rg (sb _ l))
/-- ∗20·56 as `m_56` states it. -/
theorem p20_56' (r : RedAt G Ax as ψ) : Pr G Ax (cel (.ex (cl as) (.all (cl as) (.iff (clv as (capply (under weak) (.base (fitF as ψ)))) (eqC as (cv as) (lN as (cv as))))))) := by
  have hu : TY G (rpush (cl as) rnil) (cel (clv as (.base (fitF as ψ)))) := cel_typed (t_clv (f := .base _) pa (q_fit pa hψ))
  have tV := q_IsV (G := G) pa hu
  have t1 := q_eqV' (G := G) pa hψ
  have k := p20_55' (Ax := Ax) rich cc pa hψ sb r
  rw [cel_iotaC] at k
  show Pr G Ax (.ex (cl as) (.all (cl as) (.iff (cel (clv as (.base (lift1 (fitF as ψ))))) _)))
  rw [lift_clv]
  refine .mp k (ex_imp rich cc (cl_pred pa) ⟨tV, t1⟩ tV fun g hg => ?_)
  have o1 := qrat_ok hg tV; have o2 := qrat_ok hg t1
  show Pr G Ax (.imp (.conj (rat g (IsV as _)) (rat g (cel (eqC as (lN as ψ) (cv as))))) (rat g (IsV as _)))
  generalize rat g (IsV as (cel (clv as (.base (fitF as ψ))))) = A at *
  generalize rat g (cel (eqC as (lN as ψ) (cv as))) = B at *
  exact line []
end Three

/-! ## 5. ∗20·59 -/

/-- "ẑ(φ!z) = α", φ the loose variable, α the next; `Kb` is "α = ẑ(φ!z)". -/
abbrev Kc (as : Args) : RF := cel (.cls as (.base (cv as)) (.base (identT (cl as) (bound 0) (bound 2))))
abbrev Km (as : Args) (h : Nat) : RF := Cl0 as (cv as) (identT (cl as) (bound 0) (free h))
/-- "θ!ẑ = (ια)(fα)" and "(ια)(fα) = θ!ẑ", θ the loose variable. -/
abbrev LeftOf (as : Args) (u : RF) : RF := .ex (cl as) (.conj (lift1 (IsV as u)) (Kb as))
abbrev RightOf (as : Args) (u : RF) : RF := .ex (cl as) (.conj (lift1 (IsV as u)) (Kc as))
theorem open_Kc (as : Args) (h : Nat) : rapply (under (openA (free h))) (Kc as) = Km as h := by
  show rapply _ (cel (.cls as (.base (cv as)) (.base (identT (cl as) (bound 0) (bound 2))))) = _
  rw [p20_1, apply_Cl0, under_cv, r_ident]; rfl
theorem open_Km (as : Args) (h g : Nat) : rat g (Km as h) = Cl0 as (lett as g) (identT (cl as) (bound 0) (free h)) := by
  show rapply _ _ = _
  rw [open_Cl0, open_cv, r_ident]; rfl
theorem open_LeftOf (as : Args) (h : Nat) (u : RF) : rat h (LeftOf as u) = Iota as u (Kn as h) := by
  show RF.ex _ (.conj (rapply (under (openA (free h))) (lift1 (IsV as u))) (rapply (under (openA (free h))) (Kb as))) = _
  rw [open_lift1, open_Kb]
theorem open_RightOf (as : Args) (h : Nat) (u : RF) : rat h (RightOf as u) = Iota as u (Km as h) := by
  show RF.ex _ (.conj (rapply (under (openA (free h))) (lift1 (IsV as u))) (rapply (under (openA (free h))) (Kc as))) = _
  rw [open_lift1, open_Kc]
/-- The printed lines of ∗20·59. -/
structure Lines59 (G : RCtx) (Ax : RF → Prop) (as : Args) (u ψ : RF) : Prop where
  /-- ẑ(φz) = (ια)(fα) .≡ : (∃ψ) : φx ≡ₓ ψ!x : ψ!ẑ = (ια)(fα) [∗20·1] -/
  one : HTrace G Ax (.iff (Iota as u (cel (eqC as (lN as ψ) (cv as)))) (Cl0 as ψ (LeftOf as u)))
  /-- … ≡ : (∃ψ) : φx ≡ₓ ψ!x : (ια)(fα) = ψ!ẑ [∗14·13] -/
  two : HTrace G Ax (.iff (Cl0 as ψ (LeftOf as u)) (Cl0 as ψ (RightOf as u)))
  /-- … ≡ : (ια)(fα) = ẑ(φz) [∗20·1] -/
  three : HTrace G Ax (.iff (Cl0 as ψ (RightOf as u)) (Iota as u (cel (eqC as (cv as) (lN as ψ)))))
section Last
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ u f : RF}
  (hψ : TY G (pushN as rnil) ψ) (hu : TY G (rpush (cl as) rnil) u)
include rich cc pa hψ
include hu in
/-- **∗20·59**, line by line. In the first and third lines the class is taken out of, and put back
    into, the scope of the description; this is ∗11·23, not cited. The premiss is ∗13·16 for
    functions, through ∗14·13, and nothing else. -/
theorem p20_59_lines (sy : HSymm G Ax (cl as)) : Lines59 G Ax as u ψ := by
  have pc := cl_pred pa
  have tV := q_IsV (G := G) pa hu
  have t1 := q_eqV' (G := G) pa hψ
  have t2 := q_eqV (G := G) pa (B := rnil) (q_lN hψ _)
  have tKb : TY G (rpush (cl as) (rpush (cl as) rnil)) (Kb as) := cel_typed (c := .cls as (.base _) (.base _)) ⟨pa, cv_typed as _, q_ident pc (.idx rfl) (.idx rfl)⟩
  have tKc : TY G (rpush (cl as) (rpush (cl as) rnil)) (Kc as) := cel_typed (c := .cls as (.base _) (.base _)) ⟨pa, cv_typed as _, q_ident pc (.idx rfl) (.idx rfl)⟩
  have tL : TY G (rpush (cl as) rnil) (LeftOf as u) := ⟨pc, q_lift tV _, tKb⟩
  have tR : TY G (rpush (cl as) rnil) (RightOf as u) := ⟨pc, q_lift tV _, tKc⟩
  have tKn : ∀ {h}, G h = some (cl as) → TY G (rpush (cl as) rnil) (Kn as h) := fun hh => Kn_typed pa hh
  have tid : ∀ {h}, G h = some (cl as) → TY G (rpush (cl as) rnil) (identT (cl as) (bound 0) (free h)) := fun hh => q_ident pc (.idx rfl) (.var hh)
  have tKm : ∀ {h}, G h = some (cl as) → TY G (rpush (cl as) rnil) (Km as h) := fun hh => q_Cl0 pa (cv_typed as _) (q_ident pc (.idx rfl) (.var hh))
  have oA := ok_Iota (G := G) pa hu t1
  have oB := ok_Iota (G := G) pa hu t2
  have oL : OK G (Cl0 as ψ (LeftOf as u)) := q_Cl0 pa hψ tL
  have oR : OK G (Cl0 as ψ (RightOf as u)) := q_Cl0 pa hψ tR
  have iL : ∀ h, G h = some (cl as) → ∀ b, G b = some (cl as) → Pr G Ax (.imp (.conj (IsC as u (lett as b)) (Cl0 as (lett as b) (identT (cl as) (free h) (bound 0)))) (Iota as u (Kn as h))) := fun h hh b hb => by
    have k := QTrace.exI (Ax := Ax) hb (u := .conj (IsV as u) (Kn as h)) ⟨tV, tKn hh⟩ pc
    have k : Pr G Ax (.imp (.conj (rat b (IsV as u)) (rat b (Kn as h))) (Iota as u (Kn as h))) := k
    rwa [open_IsV, open_Kn] at k
  have iR : ∀ h, G h = some (cl as) → ∀ b, G b = some (cl as) → Pr G Ax (.imp (.conj (IsC as u (lett as b)) (Cl0 as (lett as b) (identT (cl as) (bound 0) (free h)))) (Iota as u (Km as h))) := fun h hh b hb => by
    have k := QTrace.exI (Ax := Ax) hb (u := .conj (IsV as u) (Km as h)) ⟨tV, tKm hh⟩ pc
    have k : Pr G Ax (.imp (.conj (rat b (IsV as u)) (rat b (Km as h))) (Iota as u (Km as h))) := k
    rwa [open_IsV, open_Km] at k
  -- line 1
  have a1 : Pr G Ax (.imp (Iota as u (cel (eqC as (lN as ψ) (cv as)))) (Cl0 as ψ (LeftOf as u))) := exE rich pc oL (u := .conj (IsV as u) (cel (eqC as (lN as ψ) (cv as)))) ⟨tV, t1⟩ fun b hb => by
    show Pr G Ax (.imp (.conj (rat b (IsV as u)) (rat b (cel (eqC as (lN as ψ) (cv as))))) _)
    rw [open_IsV, open_someEq]
    have l := q_lett hb
    have o1 := ok_IsC pa hu l
    have k := cl_E (Ax := Ax) rich pa (C := .imp (IsC as u (lett as b)) (Cl0 as ψ (LeftOf as u))) ⟨o1, oL⟩ hψ (q_Cl0 pa (q_lN l _) (q_id2 pa)) fun h hh => by
      rw [open_Eq]
      have j := cl_I (Ax := Ax) pa hψ tL hh
      rw [open_LeftOf] at j
      have i := iL h hh b hb
      have o2 := ok_same pa (q_lett hh) hψ; have o3 := (pr_ok cc i).1.2; have o4 := (pr_ok cc i).2
      generalize Coex as (lett as h) ψ = A at *
      generalize Cl0 as (lett as b) (identT (cl as) (free h) (bound 0)) = B at *
      generalize Iota as u (Kn as h) = C at *
      generalize IsC as u (lett as b) = D at *
      generalize Cl0 as ψ (LeftOf as u) = E at *
      exact line [i, j]
    have o2 := ok_Eq0 pa hψ l
    have k : Pr G Ax (.imp (Eq0 as ψ (lett as b)) (.imp (IsC as u (lett as b)) (Cl0 as ψ (LeftOf as u)))) := k
    generalize Eq0 as ψ (lett as b) = A at *
    generalize IsC as u (lett as b) = D at *
    generalize Cl0 as ψ (LeftOf as u) = E at *
    exact line [k]
  have a2 : Pr G Ax (.imp (Cl0 as ψ (LeftOf as u)) (Iota as u (cel (eqC as (lN as ψ) (cv as))))) := cl_E rich pa oA hψ tL fun h hh => by
    rw [open_LeftOf]
    have o2 := ok_same pa (q_lett hh) hψ
    refine exp_uncurry cc (exE rich pc ⟨o2, oA⟩ (u := .conj (IsV as u) (Kn as h)) ⟨tV, tKn hh⟩ fun b hb => ?_)
    show Pr G Ax (.imp (.conj (rat b (IsV as u)) (rat b (Kn as h))) _)
    have l := q_lett hb
    have k := QTrace.exI (Ax := Ax) hb (u := .conj (IsV as u) (cel (eqC as (lN as ψ) (cv as)))) ⟨tV, t1⟩ pc
    have k : Pr G Ax (.imp (.conj (rat b (IsV as u)) (rat b (cel (eqC as (lN as ψ) (cv as))))) (Iota as u (cel (eqC as (lN as ψ) (cv as))))) := k
    have j := cl_I (Ax := Ax) (ψ := ψ) pa hψ (q_Cl0 pa (q_lN l _) (q_id2 pa)) hh
    rw [open_Eq] at j
    rw [open_IsV, open_someEq] at k; rw [open_IsV, open_Kn]
    have o1 := (pr_ok cc k).1.1; have o3 := (pr_ok cc j).1.2; have o4 := (pr_ok cc j).2
    have j : Pr G Ax (.imp (.conj (Coex as (lett as h) ψ) (Cl0 as (lett as b) (identT (cl as) (free h) (bound 0)))) (Eq0 as ψ (lett as b))) := j
    have o4 : OK G (Eq0 as ψ (lett as b)) := o4
    generalize Coex as (lett as h) ψ = A at *
    generalize Cl0 as (lett as b) (identT (cl as) (free h) (bound 0)) = B at *
    generalize Eq0 as ψ (lett as b) = C at *
    generalize IsC as u (lett as b) = D at *
    generalize Iota as u (cel (eqC as (lN as ψ) (cv as))) = E at *
    exact line [j, k]
  -- line 2: ∗14·13, ∗13·16 being applied to functions
  have b1 : Pr G Ax (.iff (Cl0 as ψ (LeftOf as u)) (Cl0 as ψ (RightOf as u))) := ex_iff rich cc pc (u := .conj (fitF as ψ) (LeftOf as u)) (w := .conj (fitF as ψ) (RightOf as u)) ⟨q_fit pa hψ, tL⟩ ⟨q_fit pa hψ, tR⟩ fun h hh => by
    have k : Pr G Ax (.iff (Iota as u (Kn as h)) (Iota as u (Km as h))) := ex_iff rich cc pc (u := .conj (IsV as u) (Kn as h)) (w := .conj (IsV as u) (Km as h)) ⟨tV, tKn hh⟩ ⟨tV, tKm hh⟩ fun b hb => by
      have l := q_lett hb
      have k' : Pr G Ax (.iff (Cl0 as (lett as b) (identT (cl as) (free h) (bound 0))) (Cl0 as (lett as b) (identT (cl as) (bound 0) (free h)))) :=
        ex_iff rich cc pc (u := .conj (fitF as (lett as b)) (identT (cl as) (free h) (bound 0))) (w := .conj (fitF as (lett as b)) (identT (cl as) (bound 0) (free h))) ⟨q_fit pa l, q_idb pa hh⟩ ⟨q_fit pa l, tid hh⟩ fun k hk => by
          have e1 : rat k (identT (cl as) (free h) (bound 0)) = ident' (cl as) h k := by show rapply _ _ = _; rw [r_ident]; rfl
          have e2 : rat k (identT (cl as) (bound 0) (free h)) = ident' (cl as) k h := by show rapply _ _ = _; rw [r_ident]; rfl
          show Pr G Ax (.iff (.conj (rat k (fitF as (lett as b))) (rat k (identT (cl as) (free h) (bound 0)))) (.conj (rat k (fitF as (lett as b))) (rat k (identT (cl as) (bound 0) (free h)))))
          rw [e1, e2]
          have s := cite16 (Ax := Ax) cc sy hh hk
          have o1 := (pr_ok cc s).1.1; have o2 := (pr_ok cc s).1.2; have o3 := qrat_ok hk (q_fit pa l)
          generalize rat k (fitF as (lett as b)) = A at *
          generalize ident' (cl as) h k = B at *
          generalize ident' (cl as) k h = C at *
          exact line [s]
      show Pr G Ax (.iff (.conj (rat b (IsV as u)) (rat b (Kn as h))) (.conj (rat b (IsV as u)) (rat b (Km as h))))
      rw [open_Kn, open_Km]
      have o1 := (pr_ok cc k').1.1; have o2 := (pr_ok cc k').1.2; have o3 := qrat_ok hb tV
      generalize rat b (IsV as u) = A at *
      generalize Cl0 as (lett as b) (identT (cl as) (free h) (bound 0)) = B at *
      generalize Cl0 as (lett as b) (identT (cl as) (bound 0) (free h)) = C at *
      exact line [k']
    show Pr G Ax (.iff (.conj (rat h (fitF as ψ)) (rat h (LeftOf as u))) (.conj (rat h (fitF as ψ)) (rat h (RightOf as u))))
    rw [open_LeftOf, open_RightOf]
    have o1 := (pr_ok cc k).1.1; have o2 := (pr_ok cc k).1.2; have o3 := qrat_ok hh (q_fit pa hψ)
    generalize rat h (fitF as ψ) = A at *
    generalize Iota as u (Kn as h) = B at *
    generalize Iota as u (Km as h) = C at *
    exact line [k]
  -- line 3
  have c1 : Pr G Ax (.imp (Iota as u (cel (eqC as (cv as) (lN as ψ)))) (Cl0 as ψ (RightOf as u))) := exE rich pc oR (u := .conj (IsV as u) (cel (eqC as (cv as) (lN as ψ)))) ⟨tV, t2⟩ fun b hb => by
    show Pr G Ax (.imp (.conj (rat b (IsV as u)) (rat b (cel (eqC as (cv as) (lN as ψ))))) _)
    rw [open_IsV, open_eqV]
    have l := q_lett hb
    have o1 := ok_IsC pa hu l
    have k := eq_E (Ax := Ax) rich cc pa l hψ (C := .imp (IsC as u (lett as b)) (Cl0 as ψ (RightOf as u))) ⟨o1, oR⟩ fun k h hk hh => by
      have j := cl_I (Ax := Ax) pa hψ tR hh
      rw [open_RightOf] at j
      have i := iR h hh b hb
      have i' := cl_I (Ax := Ax) pa l (tid hh) hk
      have e2 : rat k (identT (cl as) (bound 0) (free h)) = ident' (cl as) k h := by show rapply _ _ = _; rw [r_ident]; rfl
      rw [e2] at i'
      have o2 := (pr_ok cc j).1.1; have o3 := (pr_ok cc i).1.2; have o4 := (pr_ok cc i).2; have o5 := (pr_ok cc i').1.1; have o6 := (pr_ok cc i').1.2
      generalize Coex as (lett as h) ψ = A at *
      generalize Cl0 as (lett as b) (identT (cl as) (bound 0) (free h)) = B at *
      generalize Iota as u (Km as h) = C at *
      generalize IsC as u (lett as b) = D at *
      generalize Cl0 as ψ (RightOf as u) = E at *
      generalize Coex as (lett as k) (lett as b) = F at *
      generalize ident' (cl as) k h = H at *
      exact line [i, i', j]
    have o2 := ok_Eq0 pa l hψ
    generalize Eq0 as (lett as b) ψ = A at *
    generalize IsC as u (lett as b) = D at *
    generalize Cl0 as ψ (RightOf as u) = E at *
    exact line [k]
  have c2 : Pr G Ax (.imp (Cl0 as ψ (RightOf as u)) (Iota as u (cel (eqC as (cv as) (lN as ψ))))) := cl_E rich pa oB hψ tR fun h hh => by
    rw [open_RightOf]
    have o2 := ok_same pa (q_lett hh) hψ
    refine exp_uncurry cc (exE rich pc ⟨o2, oB⟩ (u := .conj (IsV as u) (Km as h)) ⟨tV, tKm hh⟩ fun b hb => ?_)
    show Pr G Ax (.imp (.conj (rat b (IsV as u)) (rat b (Km as h))) _)
    have l := q_lett hb
    have k := QTrace.exI (Ax := Ax) hb (u := .conj (IsV as u) (cel (eqC as (cv as) (lN as ψ)))) ⟨tV, t2⟩ pc
    have k : Pr G Ax (.imp (.conj (rat b (IsV as u)) (rat b (cel (eqC as (cv as) (lN as ψ))))) (Iota as u (cel (eqC as (cv as) (lN as ψ))))) := k
    rw [open_IsV, open_eqV] at k; rw [open_IsV, open_Km]
    have o1 := (pr_ok cc k).1.1
    have o4 := ok_Eq0 pa l hψ
    have m := cl_E (Ax := Ax) rich pa (C := .imp (Coex as (lett as h) ψ) (Eq0 as (lett as b) ψ)) ⟨o2, o4⟩ l (tid hh) fun n hn => by
      have e2 : rat n (identT (cl as) (bound 0) (free h)) = ident' (cl as) n h := by show rapply _ _ = _; rw [r_ident]; rfl
      rw [e2]
      have j := eq_I (Ax := Ax) cc pa l hψ hn hh
      have o5 := (pr_ok cc j).1.1; have o6 := (pr_ok cc j).1.2.2
      generalize Coex as (lett as h) ψ = A at *
      generalize Eq0 as (lett as b) ψ = C at *
      generalize Coex as (lett as n) (lett as b) = F at *
      generalize ident' (cl as) n h = H at *
      exact line [j]
    have o3 := (pr_ok cc m).1
    generalize Coex as (lett as h) ψ = A at *
    generalize Cl0 as (lett as b) (identT (cl as) (bound 0) (free h)) = B at *
    generalize Eq0 as (lett as b) ψ = C at *
    generalize IsC as u (lett as b) = D at *
    generalize Iota as u (cel (eqC as (cv as) (lN as ψ))) = E at *
    exact line [m, k]
  exact ⟨qtrace_predicative.mp (iff_intro cc a1 a2), qtrace_predicative.mp b1, qtrace_predicative.mp (iff_intro cc c2 c1)⟩
/-- **∗20·59** [∗20·1 . ∗14·13 . ∗20·1], as `g_59` states it. -/
theorem p20_59 (hf : TY G (rpush (cl as) rnil) f) (sy : HSymm G Ax (cl as)) : Pr G Ax (cel (.iff (iotaC as (.base f) (eqC as (lN as ψ) (cv as))) (iotaC as (.base f) (eqC as (cv as) (lN as ψ))))) := by
  have hu : TY G (rpush (cl as) rnil) (cel (clv as (.base f))) := cel_typed (t_clv (f := .base f) pa hf)
  have k := p20_59_lines (Ax := Ax) rich cc pa hψ hu sy
  show Pr G Ax (.iff (cel (iotaC as (.base f) (eqC as (lN as ψ) (cv as)))) (cel (iotaC as (.base f) (eqC as (cv as) (lN as ψ)))))
  rw [cel_iotaC, cel_iotaC]
  exact iff_syll cc (qtrace_predicative.mpr k.one) (iff_syll cc (qtrace_predicative.mpr k.two) (qtrace_predicative.mpr k.three))
end Last
end M3

#print axioms M3.under_cv'
#print axioms M3.under_eqV
#print axioms M3.open_IsV
#print axioms M3.lift_eqV
#print axioms M3.lift_clv
#print axioms M3.cel_iotaC
#print axioms M3.q_eqV
#print axioms M3.q_eqV'
#print axioms M3.q_IsV
#print axioms M3.ok_IsC
#print axioms M3.ok_Iota
#print axioms M3.IsC_ext
#print axioms M3.IsC_scope
#print axioms M3.iota_line
#print axioms M3.p20_58
#print axioms M3.p20_57
#print axioms M3.apply_lNs
#print axioms M3.act_sp1
#print axioms M3.apply_inC
#print axioms M3.open_memIs
#print axioms M3.has3_1
#print axioms M3.has3_2
#print axioms M3.p20_55a
#print axioms M3.p20_55
#print axioms M3.p20_56
#print axioms M3.p20_55'
#print axioms M3.p20_56'
#print axioms M3.open_Kc
#print axioms M3.open_Km
#print axioms M3.open_LeftOf
#print axioms M3.open_RightOf
#print axioms M3.p20_59_lines
#print axioms M3.p20_59
