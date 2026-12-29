import Research.M3.PrintedLines
/-
CC-099, CC-101 · The printed demonstrations of ∗14, up to ∗14·241.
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

/-! ## 1. What is cited from ∗13 -/

section Cited
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a)
include rich cl pa
omit rich pa in
theorem cite16 (sy : HSymm G Ax a) {x y : Nat} (hx : G x = some a) (hy : G y = some a) : Pr G Ax (.iff (ident' a x y) (ident' a y x)) :=
  line [qtrace_predicative.mpr (sy hx hy), qtrace_predicative.mpr (sy hy hx)]
/-- ∗13·195: (∃y) . y = x . θy .≡. θx. -/
theorem cite195 {θ : RF} (tθ : TY G (rpush a rnil) θ) (sb : HSubs G Ax a θ) {x : Nat} (hx : G x = some a) :
    Pr G Ax (.iff (.ex a (.conj (identT a (bound 0) (free x)) θ)) (rat x θ)) := by
  have t : TY G (rpush a rnil) (.conj (identT a (bound 0) (free x)) θ) := by typ2
  have k : Pr G Ax (.imp (.ex a (.conj (identT a (bound 0) (free x)) θ)) (rat x θ)) :=
    exE rich pa (by typ2) t fun y hy => line [qtrace_predicative.mpr (sb hy hx)]
  exact line [k, .exI hx t pa, q_refl rich pa hx]
/-- ∗13·195 with x = y for y = x, by ∗13·16. -/
theorem cite195' (sy : HSymm G Ax a) {θ : RF} (tθ : TY G (rpush a rnil) θ) (sb : HSubs G Ax a θ) {x : Nat} (hx : G x = some a) :
    Pr G Ax (.iff (.ex a (.conj (identT a (free x) (bound 0)) θ)) (rat x θ)) := by
  have k := ex_iff rich cl pa (u := .conj (identT a (free x) (bound 0)) θ) (w := .conj (identT a (bound 0) (free x)) θ) (by typ2) (by typ2) fun y hy =>
    line [cite16 cl sy hx hy]
  exact line [k, cite195 rich cl pa tθ sb hx]
/-- ∗13·191: y = x .⊃ᵧ. θy :≡. θx. -/
theorem cite191 (sy : HSymm G Ax a) {θ : RF} (tθ : TY G (rpush a rnil) θ) (sb : HSubs G Ax a θ) {x : Nat} (hx : G x = some a) :
    Pr G Ax (.iff (.all a (.imp (identT a (bound 0) (free x)) θ)) (rat x θ)) := by
  have t : TY G (rpush a rnil) (.imp (identT a (bound 0) (free x)) θ) := by typ2
  have k : Pr G Ax (.imp (rat x θ) (.all a (.imp (identT a (bound 0) (free x)) θ))) :=
    genC rich pa (by typ2) t fun y hy => line [qtrace_predicative.mpr (sb hx hy), cite16 cl sy hx hy]
  exact line [k, .inst hx t pa, q_refl rich pa hx]
/-- ∗13·172. -/
theorem cite172 (sy : HSymm G Ax a) {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) :
    Pr G Ax (.imp (.conj (ident' a y x) (ident' a z x)) (ident' a y z)) := by
  have hP := pred_one pa
  let u : RF := .imp (.atom (app (bound 0) (free y))) (.atom (app (bound 0) (free z)))
  have tu : ∀ {s t : Nat}, G s = some a → G t = some a → TY G (rpush (P1 a) rnil) (.imp (.atom (app (bound 0) (free s))) (.atom (app (bound 0) (free t)))) :=
    fun hs ht => ⟨⟨_, .ap (.idx rfl) (.var hs)⟩, ⟨_, .ap (.idx rfl) (.var ht)⟩⟩
  refine genC rich hP (a := P1 a) (u := u) (by typ2) (tu hy hz) fun f hf => ?_
  have i1 : Pr G Ax (.imp (ident' a y x) (.imp (.atom (app (free f) (free y))) (.atom (app (free f) (free x))))) := .inst hf (tu hy hx) hP
  have i2 : Pr G Ax (.imp (ident' a x z) (.imp (.atom (app (free f) (free x))) (.atom (app (free f) (free z))))) := .inst hf (tu hx hz) hP
  have o : OK G (.imp (.atom (app (free f) (free y))) (.atom (app (free f) (free z)))) := qrat_ok hf (tu hy hz)
  show Pr G Ax (.imp _ (.imp (.atom (app (free f) (free y))) (.atom (app (free f) (free z)))))
  have l : Pr G Ax (.imp (.conj (ident' a y x) (ident' a x z)) (.imp (.atom (app (free f) (free y))) (.atom (app (free f) (free z))))) := line [i1, i2]
  exact line [l, cite16 cl sy hx hz]
omit cl in
/-- ∗13·192. -/
theorem cite192 (sy : HSymm G Ax a) {θ : RF} (tθ : TY G (rpush a rnil) θ) (sb : HSubs G Ax a θ) {x : Nat} (hx : G x = some a) :
    Pr G Ax (.iff (.ex a (body192 a x θ)) (rat x θ)) := qtrace_predicative.mpr (printed_192 rich pa tθ hx sy sb)
/-- ∗13·17: x = y . y = z .⊃. x = z. -/
theorem cite17 {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) : Pr G Ax (.imp (.conj (ident' a x y) (ident' a y z)) (ident' a x z)) := by
  have hP := pred_one pa
  have tu : ∀ {s t : Nat}, G s = some a → G t = some a → TY G (rpush (P1 a) rnil) (.imp (.atom (app (bound 0) (free s))) (.atom (app (bound 0) (free t)))) :=
    fun hs ht => ⟨⟨_, .ap (.idx rfl) (.var hs)⟩, ⟨_, .ap (.idx rfl) (.var ht)⟩⟩
  refine genC rich hP (a := P1 a) (by typ2) (tu hx hz) fun f hf => ?_
  have i1 : Pr G Ax (.imp (ident' a x y) (.imp (.atom (app (free f) (free x))) (.atom (app (free f) (free y))))) := .inst hf (tu hx hy) hP
  have i2 : Pr G Ax (.imp (ident' a y z) (.imp (.atom (app (free f) (free y))) (.atom (app (free f) (free z))))) := .inst hf (tu hy hz) hP
  have o : OK G (.imp (.atom (app (free f) (free x))) (.atom (app (free f) (free z)))) := qrat_ok hf (tu hx hz)
  show Pr G Ax (.imp _ (.imp (.atom (app (free f) (free x))) (.atom (app (free f) (free z)))))
  exact line [i1, i2]
/-- ẑ = (ιx)(φx). -/
abbrev Ez (a : RTy) (φ : RF) : RF := .ex a (.conj (isThe a (lift1 φ)) (identT a (bound 1) (bound 0)))
/-- ∗13·101 at the function φx .≡ₓ. x = ẑ, from ∗13·16. -/
theorem isThe_subs (sy : HSymm G Ax a) {φ : RF} (hφ : TY G (rpush a rnil) φ) : HSubs G Ax a (isThe a φ) := fun {x y} hx hy => by
  refine qtrace_predicative.mp ?_
  have t := q_isThe pa hφ
  have ox := ok_isN pa hφ hx
  have k : Pr G Ax (.imp (.conj (ident' a x y) (isN a φ x)) (.all a (.iff φ (identT a (bound 0) (free y))))) :=
    genC rich pa (by typ2) (u := .iff φ (identT a (bound 0) (free y))) (by typ2) fun z hz =>
      line [at_isN pa hφ hx hz, cite17 rich cl pa hz hx hy, cite17 rich cl pa hz hy hx, cite16 cl sy hx hy]
  exact line [k]
/-- ∗13·101 at the function ẑ = (ιx)(φx), from ∗13·16. -/
theorem Ez_subs (sy : HSymm G Ax a) {φ : RF} (hφ : TY G (rpush a rnil) φ) : HSubs G Ax a (Ez a φ) := fun {x y} hx hy => by
  refine qtrace_predicative.mp ?_
  have t := q_isThe pa hφ
  have te : TY G (rpush a rnil) (Ez a φ) := by typ2
  have o := qrat_ok hy te
  have k : Pr G Ax (.imp (.ex a (.conj (isThe a φ) (identT a (free x) (bound 0)))) (.imp (ident' a x y) (.ex a (.conj (isThe a φ) (identT a (free y) (bound 0)))))) := by
    have ty : TY G (rpush a rnil) (.conj (isThe a φ) (identT a (free y) (bound 0))) := by typ2
    exact exE rich pa (by typ2) (u := .conj (isThe a φ) (identT a (free x) (bound 0))) (by typ2) fun c hc => line [cite17 rich cl pa hy hx hc, cite16 cl sy hx hy, .exI hc ty pa]
  exact line [k]
end Cited

section One
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) {φ ψ χ p : RF} (hφ : TY G (rpush a rnil) φ)
include rich cl pa hφ

/-- **∗14·202** [∗14·1 . ∗13·195]; the third and fourth members by ∗13·16. ∗13·195 is
    used at the function φx .≡ₓ. x = ẑ. -/
theorem p14_202 (sy : HSymm G Ax a) {x : Nat} (hx : G x = some a) :
    Pr G Ax (elim (.conj (.iff (.base (isN a φ x)) (dEq a φ x)) (.conj (.iff (dEq a φ x) (.base (.all a (.iff φ (identT a (free x) (bound 0)))))) (.iff (.base (.all a (.iff φ (identT a (free x) (bound 0))))) (eqD a φ x))))) := by
  have t := q_isThe pa hφ
  simp only [elim]
  -- (ιx)(φx) = b .≡ : (∃c) : φx .≡ₓ. x = c : c = b   [∗14·1], ≡ : φx .≡ₓ. x = b   [∗13·195]
  have l1 := ex_iff rich cl pa (u := .conj (isThe a φ) (identT a (bound 0) (free x))) (w := .conj (identT a (bound 0) (free x)) (isThe a φ)) (by typ2) (by typ2) fun y hy => line []
  have l2 := cite195 rich cl pa t (isThe_subs rich cl pa sy hφ) hx
  -- the same for b = (ιx)(φx)
  have m1 := ex_iff rich cl pa (u := .conj (isThe a φ) (identT a (free x) (bound 0))) (w := .conj (identT a (free x) (bound 0)) (isThe a φ)) (by typ2) (by typ2) fun y hy => line []
  have m2 := cite195' rich cl pa sy t (isThe_subs rich cl pa sy hφ) hx
  have m3 := all_iff rich cl pa (u := .iff φ (identT a (bound 0) (free x))) (w := .iff φ (identT a (free x) (bound 0))) (by typ2) (by typ2) fun y hy => line [cite16 cl sy hx hy]
  exact line [l1, l2, m1, m2, m3]

/-- ψ(ιx)(φx), eliminated. -/
abbrev Ds (a : RTy) (φ ψ : RF) : RF := .ex a (.conj (isThe a φ) ψ)
/-- Line (2) of ∗14·15 and of ∗14·16: φx .≡ₓ. x = b :⊃: ψ(ιx)(φx) .≡ : (∃c) : x = b .≡ₓ. x = c : ψc. -/
theorem same_cond {ψ : RF} (hψ : TY G (rpush a rnil) ψ) {x : Nat} (hx : G x = some a) : Pr G Ax (.imp (isN a φ x) (.iff (Ds a φ ψ) (.ex a (body192 a x ψ)))) := by
  have t := q_isThe pa hφ
  have o := ok_isN pa hφ hx
  refine ex_iffC rich cl pa o (u := .conj (isThe a φ) ψ) (w := body192 a x ψ) (by typ2) (by typ2) fun c hc => ?_
  have k := all_iffC rich cl pa o (u := .iff φ (identT a (bound 0) (free c))) (w := .iff (identT a (bound 0) (free x)) (identT a (bound 0) (free c))) (by typ2) (by typ2) fun z hz =>
    line [at_isN pa hφ hx hz]
  exact line [k]
/-- **∗14·15** [∗14·1 . ∗13·195 . (1) . ∗13·192]. -/
theorem p14_15 (sy : HSymm G Ax a) {ψ : RF} (hψ : TY G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) {x : Nat} (hx : G x = some a) :
    Pr G Ax (elim (.imp (dEq a φ x) (.iff (.scope a (.base φ) (.base ψ)) (.base (rat x ψ))))) := by
  have t := q_isThe pa hφ
  have o := ok_isN pa hφ hx
  simp only [elim]
  have l0 := ex_iff rich cl pa (u := .conj (isThe a φ) (identT a (bound 0) (free x))) (w := .conj (identT a (bound 0) (free x)) (isThe a φ)) (by typ2) (by typ2) fun y hy => line []
  have l1 : Pr G Ax (.imp (Ds a φ (identT a (bound 0) (free x))) (isN a φ x)) := line [l0, cite195 rich cl pa t (isThe_subs rich cl pa sy hφ) hx]
  exact line [l1, same_cond rich cl pa hφ hψ hx, cite192 rich pa sy hψ sψ hx]
/-- **∗14·242** [∗14·202·15]. -/
theorem p14_242 (sy : HSymm G Ax a) {ψ : RF} (hψ : TY G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) {x : Nat} (hx : G x = some a) :
    Pr G Ax (elim (.imp (.base (isN a φ x)) (.iff (.base (rat x ψ)) (.scope a (.base φ) (.base ψ))))) := by
  have t := q_isThe pa hφ
  have l1 := p14_202 rich cl pa hφ sy hx
  have l2 := p14_15 rich cl pa hφ sy hψ sψ hx
  simp only [elim] at l1 l2 ⊢
  exact line [l1, l2]
/-- **∗14·16** [∗14·1 . ∗13·192 . ∗14·13·15 . ∗10·1·23]. -/
theorem p14_16 (sy : HSymm G Ax a) {ψ χ : RF} (hψ : TY G (rpush a rnil) ψ) (hχ : TY G (rpush a rnil) χ) (sχ : HSubs G Ax a χ) :
    Pr G Ax (elim (.imp (dd a φ ψ) (.iff (.scope a (.base φ) (.base χ)) (.scope a (.base ψ) (.base χ))))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  simp only [elim]
  have ti : TY G (rpush a rnil) (.ex a (.conj (isThe a (lift1 ψ)) (identT a (bound 1) (bound 0)))) := by typ2
  refine exE rich pa (u := .conj (isThe a φ) (.ex a (.conj (isThe a (lift1 ψ)) (identT a (bound 1) (bound 0))))) (by typ2) (by typ2) fun b hb => ?_
  have l2 := same_cond rich cl pa hφ hχ hb
  have l3 := p14_15 rich cl pa hψ sy hχ sχ hb
  have l3' := route_13 (Ax := Ax) rich pa hψ sy hb
  simp only [elim] at l3 l3'
  exact line [l2, cite192 rich pa sy hχ sχ hb, l3, l3']
omit rich cl hφ in
/-- ∗13·101 at a predicative ψ!ẑ: by ∗10·1 from ∗13·01. -/
theorem cite101p {f : Nat} (hf : G f = some (P1 a)) : HSubs G Ax a (.atom (app (free f) (bound 0))) := fun {x y} hx hy =>
  qtrace_predicative.mp (.inst (u := .imp (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y)))) hf (by typ2) (pred_one pa))
/-- ∗14·17, line (1) [∗14·15 . ∗10·11·21]. -/
theorem p14_17a (sy : HSymm G Ax a) {x : Nat} (hx : G x = some a) :
    Pr G Ax (.imp (Ds a φ (identT a (bound 0) (free x))) (.all (P1 a) (.iff (.ex a (.conj (isThe a (lift1 φ)) (.atom (app (bound 1) (bound 0))))) (.atom (app (bound 0) (free x)))))) := by
  have t := q_isThe pa hφ
  have hP : Predicative (P1 a) := pred_one pa
  have tu : TY G (rpush (P1 a) rnil) (.iff (.ex a (.conj (isThe a (lift1 φ)) (.atom (app (bound 1) (bound 0))))) (.atom (app (bound 0) (free x)))) := by typ2
  refine genC rich hP (a := P1 a) (by typ2) tu fun f hf => ?_
  have tf : TY G (rpush a rnil) (.atom (app (free f) (bound 0))) := by typ2
  have l := p14_15 rich cl pa hφ sy tf (cite101p pa hf) hx
  simp only [elim] at l
  exact line [l]
/-- **∗14·17**, both directions [∗14·15 . ∗10·11·21 . ∗10·1 . ∗4·22 . ∗13·15 . Exp .
    ∗10·11·23 . ∗12·1]. `r12` is line (4). -/
theorem p14_17 (sy : HSymm G Ax a) {x : Nat} (hx : G x = some a) (r12 : HTrace G Ax (comp a (order a + 1) (eqz a x))) :
    Pr G Ax (elim (.iff (dEq a φ x) (.all (P1 a) (.iff (.scope a (.base (lift1 φ)) (.base (.atom (app (bound 1) (bound 0))))) (.base (.atom (app (bound 0) (free x)))))))) := by
  have t := q_isThe pa hφ
  have hP : Predicative (P1 a) := pred_one pa
  have l1 := p14_17a rich cl pa hφ sy hx
  have l5 := route_17 (Ax := Ax) rich pa hx hφ r12
  simp only [elim] at l5 ⊢
  exact line [l1, l5]
/-- ψ!(ιx)(φx) as a function of ψ. -/
abbrev atThe (a : RTy) (φ : RF) : RF := .ex a (.conj (isThe a (lift1 φ)) (.atom (app (bound 1) (bound 0))))
/-- **∗14·171** [∗14·17 . ∗10·1 . ∗12·1 . ∗13·15]. -/
theorem p14_171 (sy : HSymm G Ax a) {x : Nat} (hx : G x = some a) (r12 : HTrace G Ax (comp a (order a + 1) (eqz a x))) :
    Pr G Ax (elim (.iff (dEq a φ x) (.all (P1 a) (.imp (.base (.atom (app (bound 0) (free x)))) (.scope a (.base (lift1 φ)) (.base (.atom (app (bound 1) (bound 0))))))))) := by
  have t := q_isThe pa hφ
  have hP : Predicative (P1 a) := pred_one pa
  have tι : TY G (rpush (P1 a) rnil) (atThe a φ) := by typ2
  have tW : TY G (rpush (P1 a) rnil) (.imp (.atom (app (bound 0) (free x))) (atThe a φ)) := by typ2
  simp only [elim]
  have l1 : Pr G Ax (.imp (Ds a φ (identT a (bound 0) (free x))) (.all (P1 a) (.imp (.atom (app (bound 0) (free x))) (atThe a φ)))) := by
    refine genC rich hP (a := P1 a) (by typ2) tW fun f hf => ?_
    have i := QTrace.inst (Ax := Ax) hf (u := .iff (atThe a φ) (.atom (app (bound 0) (free x)))) (by typ2) hP
    exact line [p14_17a rich cl pa hφ sy hx, i]
  -- (2)
  have l2 : Pr G Ax (.imp (.ex (P1 a) (.all a (.iff (lift1 (eqz a x)) (.atom (app (bound 1) (bound 0)))))) (.imp (.all (P1 a) (.imp (.atom (app (bound 0) (free x))) (atThe a φ))) (Ds a φ (identT a (bound 0) (free x))))) := by
    have te : TY G (rpush a rnil) (eqz a x) := by typ2
    refine exE rich hP (a := P1 a) (by typ2) (u := .all a (.iff (lift1 (eqz a x)) (.atom (app (bound 1) (bound 0))))) (by typ2) fun χ hχ => ?_
    have i1 := QTrace.inst (Ax := Ax) hχ tW hP
    have tD : TY G (rpush a rnil) (.iff (eqz a x) (.atom (app (free χ) (bound 0)))) := by typ2
    have oD : OK G (.all a (.iff (eqz a x) (.atom (app (free χ) (bound 0))))) := ⟨pa, tD⟩
    have i2 := QTrace.inst (Ax := Ax) hx tD pa
    have i3 := ex_impC rich cl pa (Ax := Ax) oD (u := .conj (isThe a φ) (.atom (app (free χ) (bound 0)))) (w := .conj (isThe a φ) (identT a (bound 0) (free x))) (by typ2) (by typ2) fun c hc =>
      line [QTrace.inst (Ax := Ax) hc tD pa]
    exact line [i1, i2, i3, q_refl (Ax := Ax) rich pa hx]
  have r12' : Pr G Ax (.ex (P1 a) (.all a (.iff (lift1 (eqz a x)) (.atom (app (bound 1) (bound 0)))))) := qtrace_predicative.mpr r12
  exact line [l1, l2, r12']
omit hφ in
/-- **∗14·2** [∗14·101 . ∗13·195 . Id]. -/
theorem p14_2 {x : Nat} (hx : G x = some a) : Pr G Ax (elim (dEq a (identT a (bound 0) (free x)) x)) := by
  have h : TY G (rpush a rnil) (identT a (bound 0) (free x)) := by typ2
  have t := q_isThe pa h
  simp only [elim]
  have l0 := ex_iff rich cl pa (u := .conj (isThe a (identT a (bound 0) (free x))) (identT a (bound 0) (free x))) (w := .conj (identT a (bound 0) (free x)) (isThe a (identT a (bound 0) (free x)))) (by typ2) (by typ2) fun y hy => line []
  have l1 := QTrace.exI (Ax := Ax) hx (u := .conj (identT a (bound 0) (free x)) (isThe a (identT a (bound 0) (free x)))) (by typ2) pa
  have l2 := gen0 (Ax := Ax) rich pa (u := .iff (identT a (bound 0) (free x)) (identT a (bound 0) (free x))) fun y hy => line []
  exact line [l0, l1, l2, q_refl (Ax := Ax) rich pa hx]
/-- **∗14·204** [∗14·202 . ∗10·11 . ∗10·281 . ∗14·11]. -/
theorem p14_204 (sy : HSymm G Ax a) : Pr G Ax (elim (.iff (.E a (.base φ)) (.ex a (.scope a (.base (lift1 φ)) (.base (identT a (bound 0) (bound 1))))))) := by
  have t := q_isThe pa hφ
  have te : TY G (rpush a rnil) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))) := by typ2
  simp only [elim]
  refine ex_iff rich cl pa (u := isThe a φ) (w := .ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))) (by typ2) (by typ2) fun b hb => ?_
  have l := p14_202 rich cl pa hφ sy hb
  simp only [elim] at l
  exact line [l]
/-- **∗14·205** [∗14·202·1]. -/
theorem p14_205 (sy : HSymm G Ax a) {ψ : RF} (hψ : TY G (rpush a rnil) ψ) :
    Pr G Ax (elim (.iff (.scope a (.base φ) (.base ψ)) (.ex a (.conj (.scope a (.base (lift1 φ)) (.base (identT a (bound 1) (bound 0)))) (.base ψ))))) := by
  have t := q_isThe pa hφ
  have te : TY G (rpush a rnil) (Ez a φ) := by typ2
  simp only [elim]
  refine ex_iff rich cl pa (u := .conj (isThe a φ) ψ) (w := .conj (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 1) (bound 0)))) ψ) (by typ2) (by typ2) fun b hb => ?_
  have l := p14_202 rich cl pa hφ sy hb
  simp only [elim] at l
  exact line [l]
/-- **∗14·203** [∗14·12·201 . ∗10·1 . ∗5·33 . ∗13·191 . ∗10·22 . ∗10·28 . ∗10·35 . ∗14·11]. -/
theorem p14_203 (sy : HSymm G Ax a) (sφ : HSubs G Ax a φ) : Pr G Ax (elim (.iff (.E a (.base φ)) (.base (.conj (.ex a φ) (uniq a φ))))) := by
  have t := q_isThe pa hφ
  have oU : OK G (uniq a φ) := by typ2
  have l1a := route_12 (Ax := Ax) pa hφ rich fun hx hy hz => qtrace_predicative.mp (cite172 rich cl pa sy hx hy hz)
  have l1b := route_201 (Ax := Ax) pa hφ rich
  simp only [elim] at l1a l1b ⊢
  have l3 : Pr G Ax (.imp (.ex a φ) (.imp (uniq a φ) (.ex a (isThe a φ)))) := by
    refine exE rich pa (by typ2) hφ fun b hb => ?_
    have o1 := qrat_ok hb hφ
    -- (2): φb : φx . φy .⊃ₓ,ᵧ. x = y :⊃: φb : φx .⊃ₓ. x = b
    have l2 : Pr G Ax (.imp (.conj (rat b φ) (uniq a φ)) (.all a (.imp φ (identT a (bound 0) (free b))))) :=
      genC rich pa (by typ2) (u := .imp φ (identT a (bound 0) (free b))) (by typ2) fun y hy => by
        have i1 := QTrace.inst (Ax := Ax) hy (u := .all a (.imp (.conj (rshift φ) (lift1 φ)) (identT a (bound 1) (bound 0)))) (by typ2) pa
        have o2 := qrat_ok hy hφ
        have i2 := QTrace.inst (Ax := Ax) hb (u := .imp (.conj (rshift (rat y φ)) φ) (identT a (free y) (bound 0))) (by typ2) pa
        exact line [i1, i2]
    have l3 := cite191 rich cl pa sy hφ sφ hb
    have l4 := all_conj rich cl pa (Ax := Ax) (u := .imp φ (identT a (bound 0) (free b))) (w := .imp (identT a (bound 0) (free b)) φ) (by typ2) (by typ2)
    exact line [l2, l3, l4, .exI hb t pa]
  exact line [l1a, l1b, l3]
/-- **∗14·23** [∗14·22 . ∗10·5 . ∗3·26 . ∗14·21]. -/
theorem p14_23 {ψ : RF} (hψ : TY G (rpush a rnil) ψ) : Pr G Ax (elim (.iff (.E a (.base (.conj φ ψ))) (.scope a (.base (.conj φ ψ)) (.base φ)))) := by
  have h : TY G (rpush a rnil) (.conj φ ψ) := ⟨hφ, hψ⟩
  have t := q_isThe pa h
  have l1 := route_22 (Ax := Ax) rich pa h
  have l2 := route_21 (Ax := Ax) pa h hφ (rich a (predicative_wf _ pa))
  simp only [elim] at l1 l2 ⊢
  have l3 := ex_imp rich cl pa (Ax := Ax) (u := .conj (isThe a (.conj φ ψ)) (.conj φ ψ)) (w := .conj (isThe a (.conj φ ψ)) φ) (by typ2) (by typ2) fun y hy => line []
  exact line [l1, l2, l3]
/-- **∗14·24** [∗14·1 . ∗4·24 . ∗10·281 . ∗14·11]. -/
theorem p14_24 : Pr G Ax (elim (.iff (.E a (.base φ)) (.scope a (.base φ) (.all a (.iff (.base (lift1 φ)) (.base (identT a (bound 0) (bound 1)))))))) := by
  have t := q_isThe pa hφ
  simp only [elim]
  exact ex_iff rich cl pa (u := isThe a φ) (w := .conj (isThe a φ) (.all a (.iff (lift1 φ) (identT a (bound 0) (bound 1))))) (by typ2) (by typ2) fun y hy => line []
/-- **∗14·241** [∗14·203 . Exp . ∗10·11·21 . ∗4·71 . ∗13·191 . ∗10·22 . ∗14·202]. -/
theorem p14_241 (sy : HSymm G Ax a) (sφ : HSubs G Ax a φ) :
    Pr G Ax (elim (.imp (.E a (.base φ)) (.all a (.iff (.base φ) (.scope a (.base (lift1 φ)) (.base (identT a (bound 1) (bound 0)))))))) := by
  have t := q_isThe pa hφ
  have oU : OK G (uniq a φ) := by typ2
  have l1 := p14_203 rich cl pa hφ sy sφ
  have te : TY G (rpush a rnil) (Ez a φ) := by typ2
  simp only [elim] at l1 ⊢
  refine genC rich pa (by typ2) (u := .iff φ (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 1) (bound 0))))) (by typ2) fun y hy => ?_
  have oy := qrat_ok hy hφ
  have l2 : Pr G Ax (.imp (.conj (uniq a φ) (rat y φ)) (.all a (.imp φ (identT a (free y) (bound 0))))) :=
    genC rich pa (by typ2) (u := .imp φ (identT a (free y) (bound 0))) (by typ2) fun x hx => by
      have i1 := QTrace.inst (Ax := Ax) hy (u := .all a (.imp (.conj (rshift φ) (lift1 φ)) (identT a (bound 1) (bound 0)))) (by typ2) pa
      have i2 := QTrace.inst (Ax := Ax) hx (u := .imp (.conj (rshift (rat y φ)) φ) (identT a (free y) (bound 0))) (by typ2) pa
      exact line [i1, i2]
  -- ∗13·191 with y = x for x = y
  have l3 := cite191 rich cl pa sy hφ sφ hy
  have l3' := all_iff rich cl pa (Ax := Ax) (u := .imp (identT a (bound 0) (free y)) φ) (w := .imp (identT a (free y) (bound 0)) φ) (by typ2) (by typ2) fun x hx => line [cite16 cl sy hx hy]
  have l4 := all_conj rich cl pa (Ax := Ax) (u := .imp φ (identT a (free y) (bound 0))) (w := .imp (identT a (free y) (bound 0)) φ) (by typ2) (by typ2)
  have l5 := p14_202 rich cl pa hφ sy hy
  simp only [elim] at l5
  exact line [l1, l2, l3, l3', l4, l5]
end One
end M3

#print axioms M3.cite16
#print axioms M3.cite195
#print axioms M3.cite195'
#print axioms M3.cite191
#print axioms M3.cite172
#print axioms M3.cite192
#print axioms M3.cite17
#print axioms M3.isThe_subs
#print axioms M3.Ez_subs
#print axioms M3.p14_202
#print axioms M3.same_cond
#print axioms M3.p14_15
#print axioms M3.p14_242
#print axioms M3.p14_16
#print axioms M3.cite101p
#print axioms M3.p14_17a
#print axioms M3.p14_17
#print axioms M3.p14_171
#print axioms M3.p14_2
#print axioms M3.p14_204
#print axioms M3.p14_205
#print axioms M3.p14_203
#print axioms M3.p14_23
#print axioms M3.p14_24
#print axioms M3.p14_241
