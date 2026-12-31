import Research.M3.FidelityStandard
/-
∗20·13 and ∗20·14 (p. 201), the printed demonstrations reconstructed line by line.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.
`handover/fidelity-standard/STAR20-13-14.md` has the argument. What Lean shows here:

 1. The second line, "(∃φ, θ) : …", needs ∗11·55 (∗10·35 under "(∃φ)"), or else the scope of ẑ(χz) made
    larger than PM's convention makes it (p. 182). With the larger scope the line is ∗20·1 and an order of factors.
 2. "[∗13·195]" needs ∗13·16 as well: ∗13·195 has θ!ẑ = φ!ẑ for the variable θ that goes, and the line has φ!ẑ = θ!ẑ.
 3. By the pattern PM print at ∗33·45 (p. 268), which keeps "(∃θ)" inside, ∗11·55 is not needed. ∗13·16 still is.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q
variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- "(∃φ) : ψx .≡ₓ. φ!x : χx .≡ₓ. φ!x", the third line of both demonstrations. -/
abbrev Mid13 (as : Args) (ψ χ : RF) : RF := .ex (cl as) (.conj (fitF as ψ) (fitF as χ))
/-- What ∗20·1 gives for the second line if the scope of ẑ(χz) is the whole of "ψx .≡ₓ. φ!x : φ!ẑ = ẑ(χz)". -/
abbrev Wide13 (as : Args) (ψ χ : RF) : RF := .ex (cl as) (Cl0 as (lN as χ) (.conj (rshift (fitF as ψ)) (identT (cl as) (bound 1) (bound 0))))

section Lines
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ χ : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ)
include rich cc pa hψ hχ

/-! ## The second line -/

/-- With the larger scope, the printed second line is ∗20·1 and an order of factors under "(∃φ, θ)" [T3-09]. -/
theorem wide_is_printed : Pr G Ax (.iff (Wide13 as ψ χ) (Two13 as ψ χ)) := by
  have pc := cl_pred pa
  have t1 := q_fit (G := G) (B := rnil) pa hψ
  have s1 : TY G (rpush (cl as) (rpush (cl as) rnil)) (rshift (fitF as ψ)) := q_shift t1 _
  have s2 : TY G (rpush (cl as) (rpush (cl as) rnil)) (fitF as (lN as χ)) := q_fit pa (q_lN hχ _)
  have s3 := q_id2 (G := G) pa
  have u1 : TY G (rpush (cl as) (rpush (cl as) rnil)) (.conj (fitF as (lN as χ)) (.conj (rshift (fitF as ψ)) (identT (cl as) (bound 1) (bound 0)))) := ⟨s2, s1, s3⟩
  have u2 : TY G (rpush (cl as) (rpush (cl as) rnil)) (.conj (rshift (fitF as ψ)) (.conj (fitF as (lN as χ)) (identT (cl as) (bound 1) (bound 0)))) := ⟨s1, s2, s3⟩
  refine ex_iff rich cc pc ⟨pc, u1⟩ ⟨pc, u2⟩ fun g hg => ex_iff rich cc pc (q_at u1 hg) (q_at u2 hg) fun h hh => ?_
  have o1 := ok_at2 s1 hg hh; have o2 := ok_at2 s2 hg hh; have o3 := ok_at2 s3 hg hh
  show Pr G Ax (.iff (.conj (rat2 g h (fitF as (lN as χ))) (.conj (rat2 g h (rshift (fitF as ψ))) (rat2 g h (identT (cl as) (bound 1) (bound 0)))))
    (.conj (rat2 g h (rshift (fitF as ψ))) (.conj (rat2 g h (fitF as (lN as χ))) (rat2 g h (identT (cl as) (bound 1) (bound 0))))))
  generalize rat2 g h (fitF as (lN as χ)) = A at *
  generalize rat2 g h (rshift (fitF as ψ)) = B at *
  generalize rat2 g h (identT (cl as) (bound 1) (bound 0)) = C at *
  exact line []
/-- **The gap.** From the smaller scope, which the first line has, to the larger: ∗10·35 under "(∃φ)", that is, ∗11·55. -/
theorem scope_enlarged : Pr G Ax (.iff (Eq0 as ψ χ) (Wide13 as ψ χ)) := by
  have k1 := p20_13_1 (Ax := Ax) rich cc pa hψ hχ; have k2 := wide_is_printed (Ax := Ax) rich cc pa hψ hχ
  have o1 := (pr_ok cc k1).1.1; have o2 := (pr_ok cc k2).1.1; have o3 := (pr_ok cc k2).1.2
  exact line [k1, k2]

/-! ## "[∗13·195]" -/

variable (sy : HSymm G Ax (cl as)) (sχ : HSubs G Ax (cl as) (fitF as χ))
include sy
omit hψ in
/-- **The turning, ∗13·16**, for each φ: (∃θ) : χx .≡ₓ. θ!x : φ!ẑ = θ!ẑ :≡: (∃θ) : θ!ẑ = φ!ẑ : χx .≡ₓ. θ!x. -/
theorem turned_13_16 {g : Nat} (hg : G g = some (cl as)) :
    Pr G Ax (.iff (Cl0 as χ (identT (cl as) (free g) (bound 0))) (.ex (cl as) (.conj (identT (cl as) (bound 0) (free g)) (fitF as χ)))) := by
  have pc := cl_pred pa
  have t2 := q_fit (G := G) (B := rnil) pa hχ
  have i1 := q_idb (G := G) pa hg
  have i2 : TY G (rpush (cl as) rnil) (identT (cl as) (bound 0) (free g)) := q_ident pc (.idx rfl) (.var hg)
  refine ex_iff rich cc pc (u := .conj (fitF as χ) (identT (cl as) (free g) (bound 0))) (w := .conj (identT (cl as) (bound 0) (free g)) (fitF as χ)) ⟨t2, i1⟩ ⟨i2, t2⟩ fun h hh => ?_
  have e1 : rat h (identT (cl as) (free g) (bound 0)) = ident' (cl as) g h := by show rapply _ _ = _; rw [r_ident]; rfl
  have e2 : rat h (identT (cl as) (bound 0) (free g)) = ident' (cl as) h g := by show rapply _ _ = _; rw [r_ident]; rfl
  show Pr G Ax (.iff (.conj (rat h (fitF as χ)) (rat h (identT (cl as) (free g) (bound 0)))) (.conj (rat h (identT (cl as) (bound 0) (free g))) (rat h (fitF as χ))))
  rw [e1, e2]
  have o1 := qrat_ok hh t2
  have o2 : OK G (ident' (cl as) g h) := q_ident pc (.var hg) (.var hh)
  have o3 : OK G (ident' (cl as) h g) := q_ident pc (.var hh) (.var hg)
  exact line [cite16 (Ax := Ax) cc sy hg hh]
include sχ
/-- ∗20·13, ∗20·14, with "(∃θ)" kept inside, as at ∗33·45: ẑ(ψz) = ẑ(χz) .≡: (∃φ) : ψx .≡ₓ. φ!x : χx .≡ₓ. φ!x [∗20·1 . ∗13·16·195]. No ∗11·55. -/
theorem nested_195 : Pr G Ax (.iff (Eq0 as ψ χ) (Mid13 as ψ χ)) := by
  have pc := cl_pred pa
  have t1 := q_fit (G := G) (B := rnil) pa hψ; have t2 := q_fit (G := G) (B := rnil) pa hχ
  have u1 : TY G (rpush (cl as) rnil) (Cl0 as (lN as χ) (identT (cl as) (bound 1) (bound 0))) := q_Cl0 pa (q_lN hχ _) (q_id2 pa)
  refine ex_iff rich cc pc (u := .conj (fitF as ψ) (Cl0 as (lN as χ) (identT (cl as) (bound 1) (bound 0)))) (w := .conj (fitF as ψ) (fitF as χ)) ⟨t1, u1⟩ ⟨t1, t2⟩ fun g hg => ?_
  show Pr G Ax (.iff (.conj (rat g (fitF as ψ)) (rat g (Cl0 as (lN as χ) (identT (cl as) (bound 1) (bound 0))))) (.conj (rat g (fitF as ψ)) (rat g (fitF as χ))))
  rw [open_Eq]
  have k1 := turned_13_16 (Ax := Ax) rich cc pa hχ sy hg
  have k2 := cite195 (Ax := Ax) rich cc pc t2 sχ hg
  have o1 := qrat_ok hg t1
  have o2 := (pr_ok cc k1).1.1; have o3 := (pr_ok cc k1).1.2; have o4 := (pr_ok cc k2).1.2
  exact line [k1, k2]
/-- The third line from the second as printed [∗13·195, with ∗13·16]. ∗13·195 is used at "ψx .≡ₓ. φ!x : χx .≡ₓ. θ!x", as a function of θ. -/
theorem printed_195 : Pr G Ax (.iff (Two13 as ψ χ) (Mid13 as ψ χ)) := by
  have pc := cl_pred pa
  have t1 := q_fit (G := G) (B := rnil) pa hψ; have t2 := q_fit (G := G) (B := rnil) pa hχ
  have s1 : TY G (rpush (cl as) (rpush (cl as) rnil)) (rshift (fitF as ψ)) := q_shift t1 _
  have s2 : TY G (rpush (cl as) (rpush (cl as) rnil)) (fitF as (lN as χ)) := q_fit pa (q_lN hχ _)
  have u2 : TY G (rpush (cl as) (rpush (cl as) rnil)) (.conj (rshift (fitF as ψ)) (.conj (fitF as (lN as χ)) (identT (cl as) (bound 1) (bound 0)))) := ⟨s1, s2, q_id2 pa⟩
  refine ex_iff rich cc pc ⟨pc, u2⟩ (w := .conj (fitF as ψ) (fitF as χ)) ⟨t1, t2⟩ fun g hg => ?_
  have o1 := qrat_ok hg t1
  have c1 : TY G (rpush (cl as) rnil) (rshift (rat g (fitF as ψ))) := q_shift o1 _
  have i2 : TY G (rpush (cl as) rnil) (identT (cl as) (bound 0) (free g)) := q_ident pc (.idx rfl) (.var hg)
  have tθ : TY G (rpush (cl as) rnil) (.conj (rshift (rat g (fitF as ψ))) (fitF as χ)) := ⟨c1, t2⟩
  have sθ : HSubs G Ax (cl as) (.conj (rshift (rat g (fitF as ψ))) (fitF as χ)) := fun {x y} hx hy => by
    have k := qtrace_predicative.mpr (sχ hx hy)
    have k : Pr G Ax (.imp (ident' (cl as) x y) (.imp (rat x (fitF as χ)) (rat y (fitF as χ)))) := k
    have a1 := qrat_ok hx t2; have a2 := qrat_ok hy t2
    have a3 : OK G (ident' (cl as) x y) := q_ident pc (.var hx) (.var hy)
    refine qtrace_predicative.mp ?_
    show Pr G Ax (.imp (ident' (cl as) x y) (.imp (.conj (rat x (rshift (rat g (fitF as ψ)))) (rat x (fitF as χ))) (.conj (rat y (rshift (rat g (fitF as ψ)))) (rat y (fitF as χ)))))
    rw [ratShift, ratShift]
    exact line [k]
  have k2 := cite195 (Ax := Ax) rich cc pc tθ sθ hg
  have k2 : Pr G Ax (.iff (.ex (cl as) (.conj (identT (cl as) (bound 0) (free g)) (.conj (rshift (rat g (fitF as ψ))) (fitF as χ)))) (.conj (rat g (rshift (rat g (fitF as ψ)))) (rat g (fitF as χ)))) := k2
  rw [ratShift] at k2
  have k1 : Pr G Ax (.iff (.ex (cl as) (.conj (rshift (rat g (fitF as ψ))) (.conj (fitF as χ) (identT (cl as) (free g) (bound 0))))) (.ex (cl as) (.conj (identT (cl as) (bound 0) (free g)) (.conj (rshift (rat g (fitF as ψ))) (fitF as χ))))) :=
    ex_iff rich cc pc ⟨c1, t2, q_idb pa hg⟩ ⟨i2, c1, t2⟩ fun h hh => by
      have e1 : rat h (identT (cl as) (free g) (bound 0)) = ident' (cl as) g h := by show rapply _ _ = _; rw [r_ident]; rfl
      have e2 : rat h (identT (cl as) (bound 0) (free g)) = ident' (cl as) h g := by show rapply _ _ = _; rw [r_ident]; rfl
      show Pr G Ax (.iff (.conj (rat h (rshift (rat g (fitF as ψ)))) (.conj (rat h (fitF as χ)) (rat h (identT (cl as) (free g) (bound 0)))))
        (.conj (rat h (identT (cl as) (bound 0) (free g))) (.conj (rat h (rshift (rat g (fitF as ψ)))) (rat h (fitF as χ)))))
      rw [ratShift, e1, e2]
      have a1 := qrat_ok hh t2
      have a2 : OK G (ident' (cl as) g h) := q_ident pc (.var hg) (.var hh)
      have a3 : OK G (ident' (cl as) h g) := q_ident pc (.var hh) (.var hg)
      exact line [cite16 (Ax := Ax) cc sy hg hh]
  have e : rat g (.ex (cl as) (.conj (rshift (fitF as ψ)) (.conj (fitF as (lN as χ)) (identT (cl as) (bound 1) (bound 0))))) =
      .ex (cl as) (.conj (rshift (rat g (fitF as ψ))) (.conj (fitF as χ) (identT (cl as) (free g) (bound 0)))) := by
    have h := open_Eq as g χ
    have h : RF.ex (cl as) (.conj (rapply (under (openA (free g))) (fitF as (lN as χ))) (rapply (under (openA (free g))) (identT (cl as) (bound 1) (bound 0)))) = _ := h
    injection h with _ _ h
    show RF.ex _ (.conj (rapply (under (openA (free g))) (rshift (fitF as ψ))) (.conj (rapply (under (openA (free g))) (fitF as (lN as χ))) (rapply (under (openA (free g))) (identT (cl as) (bound 1) (bound 0))))) = _
    rw [under_shift, h]
  show Pr G Ax (.iff (rat g (.ex (cl as) _)) (.conj (rat g (fitF as ψ)) (rat g (fitF as χ))))
  rw [e]
  have b1 := (pr_ok cc k1).1.1; have b2 := (pr_ok cc k1).1.2; have b3 := (pr_ok cc k2).1.2
  exact line [k1, k2]
omit sy sχ

/-! ## The first and the last lines -/

/-- ∗20·13, line 3 [∗12·1 . ∗10·321]: ψx .≡ₓ. χx :⊃: (∃φ) : ψx .≡ₓ. φ!x : χx .≡ₓ. φ!x. -/
theorem p20_13_3 (r : RedAt G Ax as ψ) : Pr G Ax (.imp (Coex as ψ χ) (Mid13 as ψ χ)) := by
  have pc := cl_pred pa
  have oH := ok_same pa hψ hχ
  have t1 := q_fit (G := G) (B := rnil) pa hψ; have t2 := q_fit (G := G) (B := rnil) pa hχ
  have t : TY G (rpush (cl as) rnil) (.conj (fitF as ψ) (fitF as χ)) := ⟨t1, t2⟩
  have oM : OK G (Mid13 as ψ χ) := ⟨pc, t⟩
  refine red_some rich cc pa hψ r ⟨oH, oM⟩ fun g hg => ?_
  have l := q_lett (as := as) hg
  have k := QTrace.exI (Ax := Ax) hg t pc
  have k : Pr G Ax (.imp (.conj (rat g (fitF as ψ)) (rat g (fitF as χ))) (Mid13 as ψ χ)) := k
  rw [open_fit, open_fit] at k
  have o1 := ok_same pa l hψ; have o2 := ok_same pa l hχ
  exact line [k, sm_trans (Ax := Ax) rich cc pa l hψ hχ]
/-- ∗20·14, last line [∗10·322]. -/
theorem p20_14_4 : Pr G Ax (.imp (Mid13 as ψ χ) (Coex as ψ χ)) := by
  have oH := ok_same pa hψ hχ
  have t1 := q_fit (G := G) (B := rnil) pa hψ; have t2 := q_fit (G := G) (B := rnil) pa hχ
  refine exE rich (cl_pred pa) oH ⟨t1, t2⟩ fun g hg => ?_
  show Pr G Ax (.imp (.conj (rat g (fitF as ψ)) (rat g (fitF as χ))) _)
  rw [open_fit, open_fit]
  have l := q_lett (as := as) hg
  have o1 := ok_same pa l hψ; have o2 := ok_same pa l hχ; have o3 := ok_same pa hψ l
  exact line [sm_symm (Ax := Ax) rich cc pa l hψ, sm_trans (Ax := Ax) rich cc pa hψ l hχ]

/-! ## The whole demonstrations -/

include sy sχ
/-- **∗20·13, as printed**: (1) with ∗11·55, (2) with ∗13·16. ∗21·13 likewise. -/
theorem p20_13_lines (r : RedAt G Ax as ψ) : Pr G Ax (.imp (Coex as ψ χ) (Eq0 as ψ χ)) := by
  have one := p20_13_1 (Ax := Ax) rich cc pa hψ hχ
  have two := printed_195 (Ax := Ax) rich cc pa hψ hχ sy sχ
  have three := p20_13_3 (Ax := Ax) rich cc pa hψ hχ r
  have o1 := (pr_ok cc one).1.1; have o2 := (pr_ok cc one).1.2; have o3 := (pr_ok cc three).2; have o4 := (pr_ok cc three).1
  exact line [one, two, three]
/-- **∗20·14, as printed**: line 2 with ∗11·55, line 3 with ∗13·16. ∗21·14 likewise. -/
theorem p20_14_lines : Pr G Ax (.imp (Eq0 as ψ χ) (Coex as ψ χ)) := by
  have one := p20_13_1 (Ax := Ax) rich cc pa hψ hχ
  have two := printed_195 (Ax := Ax) rich cc pa hψ hχ sy sχ
  have four := p20_14_4 (Ax := Ax) rich cc pa hψ hχ
  have o1 := (pr_ok cc one).1.1; have o2 := (pr_ok cc one).1.2; have o3 := (pr_ok cc four).1; have o4 := (pr_ok cc four).2
  exact line [one, two, four]
/-- ∗20·13 by the pattern of ∗33·45: no ∗11·55. -/
theorem p20_13_nested (r : RedAt G Ax as ψ) : Pr G Ax (.imp (Coex as ψ χ) (Eq0 as ψ χ)) := by
  have two := nested_195 (Ax := Ax) rich cc pa hψ hχ sy sχ
  have three := p20_13_3 (Ax := Ax) rich cc pa hψ hχ r
  have o1 := (pr_ok cc two).1.1; have o3 := (pr_ok cc three).2; have o4 := (pr_ok cc three).1
  exact line [two, three]
/-- ∗20·14 by the pattern of ∗33·45: no ∗11·55. -/
theorem p20_14_nested : Pr G Ax (.imp (Eq0 as ψ χ) (Coex as ψ χ)) := by
  have two := nested_195 (Ax := Ax) rich cc pa hψ hχ sy sχ
  have four := p20_14_4 (Ax := Ax) rich cc pa hψ hχ
  have o1 := (pr_ok cc two).1.1; have o3 := (pr_ok cc four).1; have o4 := (pr_ok cc four).2
  exact line [two, four]
end Lines
end M3

#print axioms M3.wide_is_printed
#print axioms M3.scope_enlarged
#print axioms M3.turned_13_16
#print axioms M3.nested_195
#print axioms M3.printed_195
#print axioms M3.p20_13_3
#print axioms M3.p20_14_4
#print axioms M3.p20_13_lines
#print axioms M3.p20_14_lines
#print axioms M3.p20_13_nested
#print axioms M3.p20_14_nested
