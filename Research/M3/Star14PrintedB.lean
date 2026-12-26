import Research.M3.Star14Printed
/-
CC-099, CC-101 · The printed demonstrations of ∗14, ∗14·25 to ·272 and ∗14·14 to ·145.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

Each `p14_N` is stated as `star14_N` is, with the descriptions eliminated, and is
proved along the printed lines, the propositions cited there being used where they
are cited. What is purely propositional is checked by the tautology theorem of the
calculus, in place of the chain of citations of ∗2–∗5. The derivations of
`Star14.lean` go through the completeness theorem; these do not.

∗13·195, ·191 and ·192 are used, as in PM, at functions that are not matrices, such as
φx .≡ₓ. x = ẑ. There they need ∗13·101 at that function; `isThe_subs` and `Ez_subs`
prove it from ∗13·16. So the printed routes ask for ∗13·16 where `star14_N` at times does
not (·14, ·142, ·204), and for nothing else beyond the premisses of `star14_N`.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

section One
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) {φ ψ χ p : RF} (hφ : TY G (rpush a rnil) φ)
include rich cl pa hφ
/-- **∗14·25** [∗4·84 . ∗10·27·271 . ∗13·191 . ∗14·242 . ∗10·11·23 . ∗14·11]. -/
theorem p14_25 (sy : HSymm G Ax a) {ψ : RF} (hψ : TY G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) :
    Pr G Ax (elim (.imp (.E a (.base φ)) (.iff (.base (.all a (.imp φ ψ))) (.scope a (.base φ) (.base ψ))))) := by
  have t := q_isThe pa hφ
  simp only [elim]
  refine exE rich pa (by typ2) t fun b hb => ?_
  have o := ok_isN pa hφ hb
  have l1 := all_iffC rich cl pa o (Ax := Ax) (u := .imp φ ψ) (w := .imp (identT a (bound 0) (free b)) ψ) (by typ2) (by typ2) fun x hx => line [at_isN pa hφ hb hx]
  have l2 := p14_242 rich cl pa hφ sy hψ sψ hb
  simp only [elim] at l2
  exact line [l1, cite191 rich cl pa sy hψ sψ hb, l2]
/-- **∗14·26** [∗14·11 . ∗10·311 . ∗10·281 . ∗13·195 . ∗14·242 . ∗10·11·23 . ∗14·25]. -/
theorem p14_26 (sy : HSymm G Ax a) {ψ : RF} (hψ : TY G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) :
    Pr G Ax (elim (.imp (.E a (.base φ)) (.conj (.iff (.base (.ex a (.conj φ ψ))) (.scope a (.base φ) (.base ψ))) (.iff (.scope a (.base φ) (.base ψ)) (.base (.all a (.imp φ ψ))))))) := by
  have t := q_isThe pa hφ
  have l25 := p14_25 rich cl pa hφ sy hψ sψ
  simp only [elim] at l25 ⊢
  have l3 : Pr G Ax (.imp (.ex a (isThe a φ)) (.iff (.ex a (.conj φ ψ)) (Ds a φ ψ))) := by
    refine exE rich pa (by typ2) t fun b hb => ?_
    have o := ok_isN pa hφ hb
    have l1 := ex_iffC rich cl pa o (Ax := Ax) (u := .conj φ ψ) (w := .conj (identT a (bound 0) (free b)) ψ) (by typ2) (by typ2) fun x hx => line [at_isN pa hφ hb hx]
    have l2 := p14_242 rich cl pa hφ sy hψ sψ hb
    simp only [elim] at l2
    exact line [l1, cite195 rich cl pa hψ sψ hb, l2]
  exact line [l3, l25]
/-- **∗14·27** [∗4·86·21 . ∗10·11·27 . ∗10·271 . ∗14·202 . ∗14·242]; ∗14·242 is used at the
    function ẑ = (ιx)(ψx). -/
theorem p14_27 (sy : HSymm G Ax a) {ψ : RF} (hψ : TY G (rpush a rnil) ψ) :
    Pr G Ax (elim (.imp (.E a (.base φ)) (.iff (.base (co a φ ψ)) (dd a φ ψ)))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  have ti : TY G (rpush a rnil) (.ex a (.conj (isThe a (lift1 ψ)) (identT a (bound 1) (bound 0)))) := by typ2
  simp only [elim]
  refine exE rich pa (by typ2) t fun b hb => ?_
  have o := ok_isN pa hφ hb
  have l1 := all_iffC rich cl pa o (Ax := Ax) (u := .iff φ ψ) (w := .iff ψ (identT a (bound 0) (free b))) (by typ2) (by typ2) fun x hx => line [at_isN pa hφ hb hx]
  have l2 := p14_202 rich cl pa hψ sy hb
  have l3 := p14_242 rich cl pa hφ sy ti (Ez_subs rich cl pa sy hψ) hb
  simp only [elim] at l2 l3
  exact line [l1, l2, l3]
/-- The step common to ∗14·271 and ∗14·272: φx .≡ₓ. ψx :⊃: φx .≡ₓ. x = b :≡: ψx .≡ₓ. x = b. -/
theorem co_isN {ψ : RF} (hψ : TY G (rpush a rnil) ψ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (co a φ ψ) (.iff (isN a φ b) (isN a ψ b))) :=
  all_iffC rich cl pa (by typ2) (u := .iff φ (identT a (bound 0) (free b))) (w := .iff ψ (identT a (bound 0) (free b))) (by typ2) (by typ2) fun x hx =>
    line [.inst (u := .iff φ ψ) hx (by typ2) pa]
/-- **∗14·271** [∗4·86 . ∗10·11·27 . ∗10·271 . ∗10·11·21 . ∗10·281]. -/
theorem p14_271 {ψ : RF} (hψ : TY G (rpush a rnil) ψ) : Pr G Ax (elim (.imp (.base (co a φ ψ)) (.iff (.E a (.base φ)) (.E a (.base ψ))))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  simp only [elim]
  exact ex_iffC rich cl pa (by typ2) t t' fun b hb => line [co_isN rich cl pa hφ hψ hb]
/-- **∗14·272** [∗4·86 . ∗10·11·414 . Fact . ∗10·11·21 . ∗10·281 . ∗14·101]. -/
theorem p14_272 {ψ χ : RF} (hψ : TY G (rpush a rnil) ψ) (hχ : TY G (rpush a rnil) χ) :
    Pr G Ax (elim (.imp (.base (co a φ ψ)) (.iff (.scope a (.base φ) (.base χ)) (.scope a (.base ψ) (.base χ))))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  simp only [elim]
  exact ex_iffC rich cl pa (by typ2) (u := .conj (isThe a φ) χ) (w := .conj (isThe a ψ) χ) (by typ2) (by typ2) fun b hb => line [co_isN rich cl pa hφ hψ hb]
/-- **∗14·14** [∗13·13], at the function ẑ = (ιx)(φx); from b = a, that is, with ∗13·16,
    which is not cited. -/
theorem p14_14 (sy : HSymm G Ax a) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    Pr G Ax (elim (.imp (.conj (.base (ident' a x y)) (eqD a φ y)) (eqD a φ x))) := by
  have t := q_isThe pa hφ
  have te : TY G (rpush a rnil) (Ez a φ) := by typ2
  simp only [elim]
  exact line [qtrace_predicative.mpr (Ez_subs rich cl pa sy hφ hy hx), cite16 cl sy hx hy]
/-- a = (ιx)(φx) .≡ : φx .≡ₓ. x = a  [∗14·1 . ∗13·195], used in ∗14·142·145. -/
theorem eq_isN (sy : HSymm G Ax a) {x : Nat} (hx : G x = some a) : Pr G Ax (.iff (Ds a φ (identT a (free x) (bound 0))) (isN a φ x)) := by
  have t := q_isThe pa hφ
  have m1 := ex_iff rich cl pa (Ax := Ax) (u := .conj (isThe a φ) (identT a (free x) (bound 0))) (w := .conj (identT a (free x) (bound 0)) (isThe a φ)) (by typ2) (by typ2) fun y hy => line []
  exact line [m1, cite195' rich cl pa sy t (isThe_subs rich cl pa sy hφ) hx]
/-- **∗14·142** [∗14·1 . ∗13·195 . ∗10·35 . ∗14·121 . ∗3·27 . ∗13·195]. -/
theorem p14_142 (sy : HSymm G Ax a) {ψ : RF} (hψ : TY G (rpush a rnil) ψ) {x : Nat} (hx : G x = some a) :
    Pr G Ax (elim (.imp (.conj (eqD a φ x) (dd a φ ψ)) (eqD a ψ x))) := by
  have t := q_isThe pa hφ
  have te : TY G (rpush a rnil) (Ez a ψ) := by typ2
  have o := ok_isN pa hφ hx
  simp only [elim]
  have l := ex_impC rich cl pa (Ax := Ax) o (u := .conj (isThe a φ) (Ez a ψ)) (w := .conj (identT a (free x) (bound 0)) (Ez a ψ)) (by typ2) (by typ2) fun c hc =>
    line [route_121 (Ax := Ax) rich pa hφ hx hc]
  exact line [eq_isN rich cl pa hφ sy hx, l, cite195' rich cl pa sy te (Ez_subs rich cl pa sy hψ) hx]
/-- (∃b) : φx .≡ₓ. x = b : ψx .≡ₓ. x = b  from (ιx)(φx) = (ιx)(ψx)  [∗14·111 . ∗13·195]. -/
theorem dd_both (sy : HSymm G Ax a) {ψ : RF} (hψ : TY G (rpush a rnil) ψ) :
    Pr G Ax (.iff (.ex a (.conj (isThe a φ) (Ez a ψ))) (.ex a (.conj (isThe a φ) (isThe a ψ)))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  have te : TY G (rpush a rnil) (Ez a ψ) := by typ2
  exact ex_iff rich cl pa (by typ2) (by typ2) fun b hb => line [eq_isN rich cl pa hψ sy hb]
/-- **∗14·144** [∗14·111 . ∗13·195 . ∗11·54 . ∗14·121 . ∗11·42 . ∗14·111]. -/
theorem p14_144 (sy : HSymm G Ax a) {ψ χ : RF} (hψ : TY G (rpush a rnil) ψ) (hχ : TY G (rpush a rnil) χ) :
    Pr G Ax (elim (.imp (.conj (dd a φ ψ) (dd a ψ χ)) (dd a φ χ))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ; have t'' := q_isThe pa hχ
  have te : TY G (rpush a rnil) (Ez a ψ) := by typ2
  have te' : TY G (rpush a rnil) (Ez a χ) := by typ2
  simp only [elim]
  have l : Pr G Ax (.imp (.ex a (.conj (isThe a φ) (isThe a ψ))) (.imp (.ex a (.conj (isThe a ψ) (isThe a χ))) (.ex a (.conj (isThe a φ) (Ez a χ))))) := by
    refine exE rich pa (by typ2) (by typ2) fun u hu => ?_
    have o := ok_isN pa hφ hu; have o' := ok_isN pa hψ hu
    have k : Pr G Ax (.imp (.ex a (.conj (isThe a ψ) (isThe a χ))) (.imp (.conj (isN a φ u) (isN a ψ u)) (.ex a (.conj (isThe a φ) (Ez a χ))))) := by
      refine exE rich pa (by typ2) (by typ2) fun c hc => ?_
      have j : TY G (rpush a rnil) (.conj (isThe a χ) (identT a (free u) (bound 0))) := by typ2
      exact line [route_121 (Ax := Ax) rich pa hψ hu hc, .exI hc j pa, .exI hu (u := .conj (isThe a φ) (Ez a χ)) (by typ2) pa]
    exact line [k]
  exact line [dd_both rich cl pa hφ sy hψ, dd_both rich cl pa hψ sy hχ, l]
/-- **∗14·145** [∗14·1 . ∗13·195 . (1) . ∗10·35 . ∗14·111]. -/
theorem p14_145 (sy : HSymm G Ax a) {ψ : RF} (hψ : TY G (rpush a rnil) ψ) {x : Nat} (hx : G x = some a) :
    Pr G Ax (elim (.imp (.conj (eqD a φ x) (eqD a ψ x)) (dd a φ ψ))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  have te : TY G (rpush a rnil) (Ez a ψ) := by typ2
  simp only [elim]
  exact line [eq_isN rich cl pa hφ sy hx, .exI hx (u := .conj (isThe a φ) (Ez a ψ)) (by typ2) pa]
end One
end M3

#print axioms M3.p14_25
#print axioms M3.p14_26
#print axioms M3.p14_27
#print axioms M3.co_isN
#print axioms M3.p14_271
#print axioms M3.p14_272
#print axioms M3.p14_14
#print axioms M3.eq_isN
#print axioms M3.p14_142
#print axioms M3.dd_both
#print axioms M3.p14_144
#print axioms M3.p14_145
