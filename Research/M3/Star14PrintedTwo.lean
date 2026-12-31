import Research.M3.Star14PrintedB
/-
CC-099 · The printed demonstrations of ∗14, two variables: ∗14·123·124.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

∗13·21·22 are used as in PM (`printed_21`, `printed_22`): through a function that is not
a matrix, so with ∗13·101 there (`inner_steps`, derived from ∗13·101 at φ(ẑ,w)).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

section Two
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b)
section Steps
variable {C u : RF} (hC : OK G C) (hu : TY G (rpush b (rpush a rnil)) u)
include rich pa pb hu
/-- ∗11·11·3. -/
theorem genC2 (hC : OK G C) (d : ∀ x y, G x = some a → G y = some b → Pr G Ax (.imp C (rat2 x y u))) : Pr G Ax (.imp C (.all a (.all b u))) :=
  genC rich pa hC (u := .all b u) ⟨pb, hu⟩ fun x hx => genC rich pb hC (q_at hu hx) fun y hy => d x y hx hy
/-- ∗11·11·35. -/
theorem exE2 (hC : OK G C) (d : ∀ x y, G x = some a → G y = some b → Pr G Ax (.imp (rat2 x y u) C)) : Pr G Ax (.imp (.ex a (.ex b u)) C) :=
  exE rich pa hC (u := .ex b u) ⟨pb, hu⟩ fun x hx => exE rich pb hC (q_at hu hx) fun y hy => d x y hx hy
omit rich pa pb in
theorem ok_at2 {x y : Nat} (hx : G x = some a) (hy : G y = some b) : OK G (rat2 x y u) := qrat_ok hy (q_at hu hx)
omit rich in
include cl in
/-- ∗11·1. -/
theorem at_two {x y : Nat} (hx : G x = some a) (hy : G y = some b) : Pr G Ax (.imp (.all a (.all b u)) (rat2 x y u)) := by
  have t : TY G (rpush a rnil) (.all b u) := ⟨pb, hu⟩
  have o1 := qrat_ok hx t; have o2 := ok_at2 hu hx hy
  have i := QTrace.inst (Ax := Ax) hx t pa
  have j : Pr G Ax (.imp (rat x (.all b u)) (rat2 x y u)) := .inst (u := rapply (under (openA (free x))) u) hy (q_at hu hx) pb
  exact line [i, j]
omit rich in
include cl in
/-- ∗11·36. -/
theorem ex_two {x y : Nat} (hx : G x = some a) (hy : G y = some b) : Pr G Ax (.imp (rat2 x y u) (.ex a (.ex b u))) := by
  have t : TY G (rpush a rnil) (.ex b u) := ⟨pb, hu⟩
  have o1 := qrat_ok hx t; have o2 := ok_at2 hu hx hy
  have i := QTrace.exI (Ax := Ax) hx t pa
  have j : Pr G Ax (.imp (rat2 x y u) (rat x (.ex b u))) := .exI (u := rapply (under (openA (free x))) u) hy (q_at hu hx) pb
  exact line [i, j]
end Steps
variable (hG : WFC G) (sa : HSymm G Ax a) (sb : HSymm G Ax b) {f : RF} (hf : TY G (rpush b (rpush a rnil)) f)
  (r1 : ∀ w, G w = some b → HSubs G Ax a (rat w f)) (r2 : ∀ z, G z = some a → HSubs G Ax b (rapply (under (openA (free z))) f))
omit hf in
theorem rat2_iff (z w : Nat) (p q : RF) : rat2 z w (.iff p q) = .iff (rat2 z w p) (rat2 z w q) := rfl
omit hf in
theorem rat2_imp (z w : Nat) (p q : RF) : rat2 z w (.imp p q) = .imp (rat2 z w p) (rat2 z w q) := rfl
omit hf in
theorem rat2_conj (z w : Nat) (p q : RF) : rat2 z w (.conj p q) = .conj (rat2 z w p) (rat2 z w q) := rfl
omit hf in
theorem rat2_at2 (z w x y : Nat) : rat2 z w (at2 a b x y) = .conj (ident' a z x) (ident' b w y) := by
  show RF.conj (rat w (rapply (under (openA (free z))) (identT a (bound 1) (free x)))) (rat w (rapply (under (openA (free z))) (identT b (bound 0) (free y)))) = _
  rw [r_ident, r_ident]; show RF.conj (rapply _ _) (rapply _ _) = _; rw [r_ident, r_ident]; rfl
include rich cl pa pb hG sa sb hf r1 r2
/-- **∗14·123** [∗11·31 . ∗13·21 . ∗4·71 . ∗11·11·32 . ∗11·341 . ∗13·22 . ∗5·32]. -/
theorem p14_123 {x y : Nat} (hx : G x = some a) (hy : G y = some b) :
    Pr G Ax (.conj (.iff (isN2 a b f x y) (.conj (onlyN2 a b f x y) (rat2 x y f))) (.iff (.conj (onlyN2 a b f x y) (rat2 x y f)) (.conj (onlyN2 a b f x y) (.ex a (.ex b f))))) := by
  have t2 : TY G (rpush b (rpush a rnil)) (at2 a b x y) := by typ2
  have oxy := ok_at2 hf hx hy
  have ti : TY G (rpush b (rpush a rnil)) (.iff f (at2 a b x y)) := by typ2
  have tm : TY G (rpush b (rpush a rnil)) (.imp f (at2 a b x y)) := by typ2
  have tb : TY G (rpush b (rpush a rnil)) (.imp (at2 a b x y) f) := by typ2
  have tc : TY G (rpush b (rpush a rnil)) (.conj (at2 a b x y) f) := by typ2
  have o1 : OK G (isN2 a b f x y) := ⟨pa, pb, ti⟩
  have o2 : OK G (onlyN2 a b f x y) := ⟨pa, pb, tm⟩
  have o3 : OK G (.all a (.all b (.imp (at2 a b x y) f))) := ⟨pa, pb, tb⟩
  have oe : OK G (.ex a (.ex b f)) := ⟨pa, pb, hf⟩
  have oc : OK G (.ex a (.ex b (.conj (at2 a b x y) f))) := ⟨pa, pb, tc⟩
  obtain ⟨s1, s2⟩ := inner_steps (Ax := Ax) rich cl pa pb hf hy r1
  have c21 : Pr G Ax (.iff (.all a (.all b (.imp (at2 a b x y) f))) (rat2 x y f)) := qtrace_predicative.mpr (printed_21 hG rich cl pa pb hf hx hy sa sb s1 (r2 x hx))
  have c22 : Pr G Ax (.iff (.ex a (.ex b (.conj (at2 a b x y) f))) (rat2 x y f)) := qtrace_predicative.mpr (printed_22 hG rich cl pa pb hf hx hy sa sb s2 (r2 x hx))
  -- (1)
  have a1 : Pr G Ax (.imp (isN2 a b f x y) (onlyN2 a b f x y)) := genC2 rich pa pb tm o1 fun z w hz hw => by
    have u := ok_at2 hf hz hw; have u' := ok_at2 t2 hz hw
    have i := at_two (Ax := Ax) cl pa pb ti hz hw
    rw [rat2_iff] at i; rw [rat2_imp]
    exact line [i]
  have a2 : Pr G Ax (.imp (isN2 a b f x y) (.all a (.all b (.imp (at2 a b x y) f)))) := genC2 rich pa pb tb o1 fun z w hz hw => by
    have u := ok_at2 hf hz hw; have u' := ok_at2 t2 hz hw
    have i := at_two (Ax := Ax) cl pa pb ti hz hw
    rw [rat2_iff] at i; rw [rat2_imp]
    exact line [i]
  have a3 : Pr G Ax (.imp (.conj (onlyN2 a b f x y) (.all a (.all b (.imp (at2 a b x y) f)))) (isN2 a b f x y)) := genC2 rich pa pb ti (by typ2) fun z w hz hw => by
    have u := ok_at2 hf hz hw; have u' := ok_at2 t2 hz hw
    have i := at_two (Ax := Ax) cl pa pb tm hz hw; have j := at_two (Ax := Ax) cl pa pb tb hz hw
    rw [rat2_imp] at i j; rw [rat2_iff]
    exact line [i, j]
  -- (2)
  have b1 : Pr G Ax (.imp (.ex a (.ex b f)) (.imp (onlyN2 a b f x y) (.ex a (.ex b (.conj (at2 a b x y) f))))) := exE2 rich pa pb hf (by typ2) fun z w hz hw => by
    have u := ok_at2 hf hz hw; have u' := ok_at2 t2 hz hw
    have i := at_two (Ax := Ax) cl pa pb tm hz hw; have j := ex_two (Ax := Ax) cl pa pb tc hz hw
    rw [rat2_imp] at i; rw [rat2_conj] at j
    exact line [i, j]
  have b2 : Pr G Ax (.imp (.ex a (.ex b (.conj (at2 a b x y) f))) (.ex a (.ex b f))) := exE2 rich pa pb tc oe fun z w hz hw => by
    have u := ok_at2 hf hz hw; have u' := ok_at2 t2 hz hw
    have j := ex_two (Ax := Ax) cl pa pb hf hz hw
    rw [rat2_conj]
    exact line [j]
  exact line [c21, c22, a1, a2, a3, b1, b2]

/-- φ(z,w) .≡. z = x . w = y, as a function of x and y. -/
abbrev IsN2 (a b : RTy) (f : RF) : RF := .all a (.all b (.iff (lift2 (lift2 f)) (.conj (identT a (bound 1) (bound 3)) (identT b (bound 0) (bound 2)))))
/-- φ(z,w) . φ(u,v) .⊃. z = u . w = v, for all z, w, u, v. -/
abbrev Uniq2 (a b : RTy) (f : RF) : RF := .all a (.all b (.all a (.all b (.imp (.conj (rshift (rshift f)) (lift2 (lift2 f))) (.conj (identT a (bound 3) (bound 1)) (identT b (bound 2) (bound 0)))))))
omit rich cl pa pb hG sa sb hf r1 r2 in
theorem open_IsN2 (x y : Nat) : rat2 x y (IsN2 a b f) = isN2 a b f x y := by
  simp only [rat2, rat, IsN2, r_bind, r_bind', r_bind'', r_neg, r_disj, r_ident, lift2_under, open_lift2]; rfl
/-- The inner part of `Uniq2`, z and w being given. -/
abbrev uniqAt (a b : RTy) (f : RF) (z w : Nat) : RF := .imp (.conj (rshift (rshift (rat2 z w f))) f) (.conj (identT a (free z) (bound 1)) (identT b (free w) (bound 0)))
omit rich cl pa pb hG sa sb hf r1 r2 in
theorem open_Uniq2 (z w : Nat) : rat2 z w (.all a (.all b (.imp (.conj (rshift (rshift f)) (lift2 (lift2 f))) (.conj (identT a (bound 3) (bound 1)) (identT b (bound 2) (bound 0)))))) = .all a (.all b (uniqAt a b f z w)) := by
  simp only [rat2, rat, r_bind, r_bind', r_bind'', r_neg, r_disj, r_ident, lift2_under, open_lift2, under_shift]; rfl
omit rich cl pa pb hG sa sb hf r1 r2 in
theorem open_uniqAt (z w u v : Nat) : rat2 u v (uniqAt a b f z w) = .imp (.conj (rat2 z w f) (rat2 u v f)) (.conj (ident' a z u) (ident' b w v)) := by
  show RF.imp (.conj (rapply _ (rapply _ _)) _) (.conj (rapply _ (rapply _ _)) (rapply _ (rapply _ _))) = _
  simp only [under_shift, ratShift, r_ident]; rfl
/-- **∗14·124** [∗14·123 . ∗3·27 . ∗11·1 . ∗3·47 . ∗13·172 . ∗11·11·35 . ∗11·11·3 . ∗11·1 .
    ∗5·33 . ∗14·123 . ∗11·11·34·45]. -/
theorem p14_124 : Pr G Ax (.iff (.ex a (.ex b (IsN2 a b f))) (.conj (.ex a (.ex b f)) (Uniq2 a b f))) := by
  have t4 : TY G (rpush b (rpush a (rpush b (rpush a rnil)))) (lift2 (lift2 f)) := q_lift2 (q_lift2 hf a) b
  have tI : TY G (rpush b (rpush a rnil)) (IsN2 a b f) := ⟨pa, pb, by typ2⟩
  have ts : TY G (rpush b (rpush a (rpush b (rpush a rnil)))) (rshift (rshift f)) := q_shift (q_shift hf a) b
  have tU : TY G (rpush b (rpush a rnil)) (.all a (.all b (.imp (.conj (rshift (rshift f)) (lift2 (lift2 f))) (.conj (identT a (bound 3) (bound 1)) (identT b (bound 2) (bound 0)))))) := ⟨pa, pb, by typ2⟩
  have oI : OK G (.ex a (.ex b (IsN2 a b f))) := ⟨pa, pb, tI⟩
  have oU : OK G (Uniq2 a b f) := ⟨pa, pb, tU⟩
  have oe : OK G (.ex a (.ex b f)) := ⟨pa, pb, hf⟩
  have tm : ∀ {x y}, G x = some a → G y = some b → TY G (rpush b (rpush a rnil)) (.imp f (at2 a b x y)) := fun hx hy => by typ2
  have oi : ∀ {x y}, G x = some a → G y = some b → OK G (isN2 a b f x y) := fun hx hy => ⟨pa, pb, by typ2⟩
  have tA : ∀ {z w}, G z = some a → G w = some b → TY G (rpush b (rpush a rnil)) (uniqAt a b f z w) := fun hz hw => by
    have o := ok_at2 hf hz hw
    have o' : TY G (rpush b (rpush a rnil)) (rshift (rshift (rat2 _ _ f))) := q_shift (q_shift o a) b
    typ2
  -- (1)
  have l1 : Pr G Ax (.imp (.ex a (.ex b (IsN2 a b f))) (.ex a (.ex b f))) := exE2 rich pa pb tI oe fun x y hx hy => by
    rw [open_IsN2]
    have o := oi hx hy; have o' : OK G (onlyN2 a b f x y) := ⟨pa, pb, tm hx hy⟩; have u := ok_at2 hf hx hy
    exact line [p14_123 (Ax := Ax) rich cl pa pb hG sa sb hf r1 r2 hx hy]
  -- (4)
  have l4 : Pr G Ax (.imp (.ex a (.ex b (IsN2 a b f))) (Uniq2 a b f)) := exE2 rich pa pb tI oU fun x y hx hy => by
    rw [open_IsN2]
    have o := oi hx hy
    refine genC2 rich pa pb tU o fun z w hz hw => ?_
    rw [open_Uniq2]
    refine genC2 rich pa pb (tA hz hw) o fun u v hu hv => ?_
    rw [open_uniqAt]
    have u1 := ok_at2 hf hz hw; have u2 := ok_at2 hf hu hv
    have i := at_two (Ax := Ax) cl pa pb (u := .iff f (at2 a b x y)) (by typ2) hz hw
    have j := at_two (Ax := Ax) cl pa pb (u := .iff f (at2 a b x y)) (by typ2) hu hv
    rw [rat2_iff, rat2_at2] at i j
    exact line [i, j, cite172 rich cl pa sa hx hz hu, cite172 rich cl pb sb hy hw hv]
  -- (6)
  have l6 : Pr G Ax (.imp (.ex a (.ex b f)) (.imp (Uniq2 a b f) (.ex a (.ex b (IsN2 a b f))))) := exE2 rich pa pb hf (by typ2) fun x y hx hy => by
    have o := oi hx hy; have o' : OK G (onlyN2 a b f x y) := ⟨pa, pb, tm hx hy⟩; have u := ok_at2 hf hx hy
    have k : Pr G Ax (.imp (.conj (rat2 x y f) (Uniq2 a b f)) (onlyN2 a b f x y)) := genC2 rich pa pb (tm hx hy) (by typ2) fun z w hz hw => by
      have u1 := ok_at2 hf hz hw
      have i := at_two (Ax := Ax) cl pa pb tU hz hw
      have j := at_two (Ax := Ax) cl pa pb (tA hz hw) hx hy
      rw [open_Uniq2] at i; rw [open_uniqAt] at j
      rw [rat2_imp, rat2_at2]
      have oA : OK G (.all a (.all b (uniqAt a b f z w))) := ⟨pa, pb, tA hz hw⟩
      exact line [i, j]
    have e := ex_two (Ax := Ax) cl pa pb tI hx hy
    rw [open_IsN2] at e
    exact line [k, p14_123 (Ax := Ax) rich cl pa pb hG sa sb hf r1 r2 hx hy, e]
  exact line [l1, l4, l6]
end Two
end M3

#print axioms M3.genC2
#print axioms M3.exE2
#print axioms M3.ok_at2
#print axioms M3.at_two
#print axioms M3.ex_two
#print axioms M3.rat2_iff
#print axioms M3.rat2_imp
#print axioms M3.rat2_conj
#print axioms M3.rat2_at2
#print axioms M3.p14_123
#print axioms M3.open_IsN2
#print axioms M3.open_Uniq2
#print axioms M3.open_uniqAt
#print axioms M3.p14_124
