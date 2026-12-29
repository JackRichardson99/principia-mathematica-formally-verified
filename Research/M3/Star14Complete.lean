import Research.M3.Star14PrintedB
/-
CC-100, CC-101 · Routes that were followed in part, completed; ∗14·17.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

`Star14Routes` had one half of ∗14·122, ∗10·23 in place of ∗10·28·35 in ∗14·18, and the
second half of ∗14·17 with ∗12·1 as a premiss. Here ∗14·122 and ∗14·18 are complete.

∗14·17, p. 188: the five printed lines are the five fields of `Lines17`, each proved
separately. Line (4) is ∗12·1 at the expression "x = b", `line4`. The theorem in the
historical calculus with expression-based reducibility for one argument is
`printed_14_17`; no comprehension is used (`c := .off` is allowed).

This differs from `star14_17`, which has another proof and a weaker premiss, (∃ψ).ψ!b;
see `star14_17_without_reducibility`. The page needs line (4); the proposition does not.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

section
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) {φ ψ : RF} (hφ : TY G (rpush a rnil) φ)
include rich cl pa hφ
/-- **∗14·122**, all of it [∗10·22 . ∗13·191 . ∗4·71 . ∗10·11·27 . ∗10·281 . ∗13·195 . ∗5·32]. -/
theorem p14_122 (sy : HSymm G Ax a) (sφ : HSubs G Ax a φ) {x : Nat} (hx : G x = some a) :
    Pr G Ax (.conj (.iff (isN a φ x) (.conj (onlyN a φ x) (rat x φ))) (.iff (.conj (onlyN a φ x) (rat x φ)) (.conj (onlyN a φ x) (.ex a φ)))) := by
  have ox := qrat_ok hx hφ
  have oN := ok_isN pa hφ hx
  have oO : OK G (onlyN a φ x) := by typ2
  -- (1)
  have a1 := all_conj rich cl pa (Ax := Ax) (u := .imp φ (identT a (bound 0) (free x))) (w := .imp (identT a (bound 0) (free x)) φ) (by typ2) (by typ2)
  have a2 := cite191 rich cl pa sy hφ sφ hx
  -- (2)
  have b1 := ex_iffC rich cl pa oO (Ax := Ax) (u := φ) (w := .conj (identT a (bound 0) (free x)) φ) hφ (by typ2) fun y hy =>
    line [.inst (u := .imp φ (identT a (bound 0) (free x))) hy (by typ2) pa]
  have b2 := cite195 rich cl pa hφ sφ hx
  exact line [a1, a2, b1, b2]
/-- **∗14·18** [∗10·1 . Fact . ∗10·11·28 . ∗10·35 . ∗14·1·11]. -/
theorem p14_18 (hψ : TY G (rpush a rnil) ψ) : Pr G Ax (elim (.imp (.E a (.base φ)) (.imp (.base (.all a ψ)) (.scope a (.base φ) (.base ψ))))) := by
  have t := q_isThe pa hφ
  have oA : OK G (.all a ψ) := ⟨pa, hψ⟩
  have tA : TY G (rpush a rnil) (rshift (.all a ψ)) := q_shift oA a
  have tm : TY G (rpush a rnil) (.conj (isThe a φ) (rshift (.all a ψ))) := ⟨t, tA⟩
  simp only [elim]
  have l2 : Pr G Ax (.imp (.ex a (.conj (isThe a φ) (rshift (.all a ψ)))) (Ds a φ ψ)) := ex_imp rich cl pa (Ax := Ax) tm (w := .conj (isThe a φ) ψ) (by typ2) fun y hy => by
    have oy := qrat_ok hy tA
    have k := QTrace.inst (Ax := Ax) hy hψ pa
    have e : rat y (rshift (.all a ψ)) = .all a ψ := ratShift y _
    show Pr G Ax (.imp (.conj (rat y (isThe a φ)) (rat y (rshift (.all a ψ)))) (.conj (rat y (isThe a φ)) (rat y ψ)))
    rw [e]
    exact line [k]
  -- ∗10·35
  have l3 : Pr G Ax (.imp (.ex a (isThe a φ)) (.imp (.all a ψ) (.ex a (.conj (isThe a φ) (rshift (.all a ψ)))))) := exE rich pa (by typ2) t fun y hy => by
    have k := QTrace.exI (Ax := Ax) hy tm pa
    have e : rat y (rshift (.all a ψ)) = .all a ψ := ratShift y _
    have k : Pr G Ax (.imp (.conj (rat y (isThe a φ)) (rat y (rshift (.all a ψ)))) (.ex a (.conj (isThe a φ) (rshift (.all a ψ))))) := k
    rw [e] at k
    exact line [k]
  exact line [l2, l3]
end

/-! ## ∗14·17 -/

/-- "(∃χ) : χ!x .≡ₓ. x = b". -/
abbrev some17 (a : RTy) (x : Nat) : RF := .ex (P1 a) (.all a (.iff (lift1 (eqz a x)) (.atom (app (bound 1) (bound 0)))))
/-- "ψ!(ιx)(φx) .≡_ψ. ψ!b". -/
abbrev all17 (a : RTy) (φ : RF) (x : Nat) : RF := .all (P1 a) (.iff (atThe a φ) (.atom (app (bound 0) (free x))))
/-- The five lines of the demonstration of ∗14·17 on p. 188; b is the name x, and χ in
    line (2) a name f. -/
structure Lines17 (G : RCtx) (Ax : RF → Prop) (a : RTy) (φ : RF) (x : Nat) : Prop where
  one : HTrace G Ax (.imp (elim (dEq a φ x)) (all17 a φ x))
  two : ∀ f, G f = some (P1 a) → HTrace G Ax (.imp (.conj (.all a (.iff (eqz a x) (.atom (app (free f) (bound 0))))) (all17 a φ x)) (elim (dEq a φ x)))
  three : HTrace G Ax (.imp (some17 a x) (.imp (all17 a φ x) (elim (dEq a φ x))))
  four : HTrace G Ax (some17 a x)
  five : HTrace G Ax (.imp (all17 a φ x) (elim (dEq a φ x)))

section Seventeen
variable (hG : WFC G) (rich : Rich G) (pa : Predicative a) {φ : RF} (hφ : TY G (rpush a rnil) φ) {x : Nat} (hx : G x = some a)
include pa hx in
/-- **Line (4)**: an axiom, namely ∗12·1 at the expression "x = b" for one argument. -/
theorem line4 {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) : HTrace G (Hist G c .expressions ks) (some17 a x) := by
  have t : RTyped G (rpush a rnil) (eqz a x) := (qtyped_predicative.mp (show TY G (rpush a rnil) (eqz a x) by typ2)).1
  have b : PBound (eqz a x) := (qtyped_predicative.mp (show TY G (rpush a rnil) (eqz a x) by typ2)).2
  show HTrace G _ (comp a (order a + 1) (eqz a x))
  rw [comp_one]
  exact .ax (.inr ⟨1, k, .mk (as := .cons a .nil) rfl (pa_one pa) t b⟩)
include rich pa hφ hx
/-- Lines (1), (2), (3) use no axiom beyond ∗13·16; (5) is (3) with (4). -/
theorem lines17 (cl : Closed Predicative G Ax) (sy : HSymm G Ax a) (four : HTrace G Ax (some17 a x)) : Lines17 G Ax a φ x := by
  have t := q_isThe pa hφ
  have hP : Predicative (P1 a) := pred_one pa
  have tι : TY G (rpush (P1 a) rnil) (atThe a φ) := by typ2
  have tW : TY G (rpush (P1 a) rnil) (.iff (atThe a φ) (.atom (app (bound 0) (free x)))) := by typ2
  have oW : OK G (all17 a φ x) := ⟨hP, tW⟩
  have two : ∀ f, G f = some (P1 a) → Pr G Ax (.imp (.conj (.all a (.iff (eqz a x) (.atom (app (free f) (bound 0))))) (all17 a φ x)) (Ds a φ (identT a (bound 0) (free x)))) := fun f hf => by
    have i1 := QTrace.inst (Ax := Ax) hf tW hP
    have tD : TY G (rpush a rnil) (.iff (eqz a x) (.atom (app (free f) (bound 0)))) := by typ2
    have oD : OK G (.all a (.iff (eqz a x) (.atom (app (free f) (bound 0))))) := ⟨pa, tD⟩
    have i2 := QTrace.inst (Ax := Ax) hx tD pa
    have i3 := ex_impC rich cl pa (Ax := Ax) oD (u := .conj (isThe a φ) (.atom (app (free f) (bound 0)))) (w := .conj (isThe a φ) (identT a (bound 0) (free x))) (by typ2) (by typ2) fun c hc =>
      line [QTrace.inst (Ax := Ax) hc tD pa]
    exact line [i1, i2, i3, q_refl (Ax := Ax) rich pa hx]
  have three : Pr G Ax (.imp (some17 a x) (.imp (all17 a φ x) (Ds a φ (identT a (bound 0) (free x))))) := by
    have te : TY G (rpush a rnil) (eqz a x) := by typ2
    refine exE rich hP (a := P1 a) (by typ2) (u := .all a (.iff (lift1 (eqz a x)) (.atom (app (bound 1) (bound 0))))) (by typ2) fun f hf => ?_
    have oD : OK G (.all a (.iff (eqz a x) (.atom (app (free f) (bound 0))))) := by typ2
    exact line [two f hf]
  have four' := qtrace_predicative.mpr four
  exact ⟨qtrace_predicative.mp (p14_17a rich cl pa hφ sy hx), fun f hf => qtrace_predicative.mp (two f hf), qtrace_predicative.mp three, four, qtrace_predicative.mp (.mp four' three)⟩
include hG
/-- The lines in the historical calculus. The premiss ∗13·16 is itself obtained from ∗12·1
    at expressions, `expressions_symm`, whatever comprehension is assumed. -/
theorem lines17_hist {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) : Lines17 G (Hist G c .expressions ks) a φ x :=
  lines17 rich pa hφ hx (hist_closed hG _ _ _) (fun h h' => expressions_symm hG rich pa k h h') (line4 pa hx k)
/-- **∗14·17**, printed p. 188, both directions: (ιx)(φx) = b .≡ : ψ!(ιx)(φx) .≡_ψ. ψ!b. -/
theorem printed_14_17 {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) : DThm G (Hist G c .expressions ks) (f17 a φ x) := by
  have l := lines17_hist (φ := φ) hG rich pa hφ hx (c := c) k
  have cl := hist_closed hG c .expressions ks
  have t := q_isThe pa hφ
  have l1 := qtrace_predicative.mpr l.one; have l5 := qtrace_predicative.mpr l.five
  refine qtrace_predicative.mp ?_
  simp only [elim] at l1 l5 ⊢
  exact line [l1, l5]
/-- **∗14·171**, printed p. 189. -/
theorem printed_14_171 {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) : DThm G (Hist G c .expressions ks) (f171 a φ x) :=
  qtrace_predicative.mp (p14_171 rich (hist_closed hG _ _ _) pa hφ (fun h h' => expressions_symm hG rich pa k h h') hx (line4 pa hx k))
end Seventeen
end M3

#print axioms M3.p14_122
#print axioms M3.p14_18
#print axioms M3.line4
#print axioms M3.lines17
#print axioms M3.lines17_hist
#print axioms M3.printed_14_17
#print axioms M3.printed_14_171
