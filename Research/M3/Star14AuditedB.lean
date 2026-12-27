import Research.M3.Star14Audited
import Research.M3.Star20PrintedE
/-
Audit of the numbers of ∗14 that had no class: ∗14·123, ·124, ·131, ·203. Printed lines that were steps
inside a proof, or were passed over, are stated here as theorems, in the printed order and with the
printed citations. Experimental, AI-drafted, pending review by Codex. No existing file is changed.

`p14_N_k` is a line of ∗14·N; k is PM's number for it, or a letter where PM give none.
`p14_N_lines` is ∗14·N obtained from them.

 * ∗14·123 is now by ∗11·31 and ∗11·341, and ∗14·124 by ∗11·34 and ∗11·45; the older proofs went by ∗11·35.
 * ∗14·131 is by ∗11·6; the older proof took ∗14·113 there. This is PM's first proof.
 * ∗14·203 has ∗10·28 and ∗10·35 in line (3). PM print "∗10·1·28" there, and ∗10·11·28 is wanted.
 * `p14_144_c` shows what the step cited as ∗11·42 in ∗14·144 takes, namely ∗11·34.

The other numbers, ∗14·14, ·144, ·3 and ·32, need something that PM do not cite, or are not settled; see
`handover/fidelity-standard/AUDIT.md` §9.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. Propositions of ∗11, as cited -/

section Eleven
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) {u w p : RF}
  (hu : TY G (rpush b (rpush a rnil)) u) (hw : TY G (rpush b (rpush a rnil)) w)
include rich cl pa pb hu
include hw in
/-- ∗11·31: (x,y) . φ(x,y) : (x,y) . ψ(x,y) :≡: (x,y) : φ(x,y) . ψ(x,y). -/
theorem cite11_31 : Pr G Ax (.iff (.conj (.all a (.all b u)) (.all a (.all b w))) (.all a (.all b (.conj u w)))) := by
  have t : TY G (rpush b (rpush a rnil)) (.conj u w) := ⟨hu, hw⟩
  have o1 : OK G (.all a (.all b u)) := ⟨pa, pb, hu⟩; have o2 : OK G (.all a (.all b w)) := ⟨pa, pb, hw⟩
  have o : OK G (.all a (.all b (.conj u w))) := ⟨pa, pb, t⟩
  have k1 : Pr G Ax (.imp (.all a (.all b (.conj u w))) (.all a (.all b u))) := genC2 rich pa pb hu o fun x y hx hy => by
    have i := at_two (Ax := Ax) cl pa pb t hx hy
    rw [rat2_conj] at i
    have v1 := ok_at2 hu hx hy; have v2 := ok_at2 hw hx hy
    exact line [i]
  have k2 : Pr G Ax (.imp (.all a (.all b (.conj u w))) (.all a (.all b w))) := genC2 rich pa pb hw o fun x y hx hy => by
    have i := at_two (Ax := Ax) cl pa pb t hx hy
    rw [rat2_conj] at i
    have v1 := ok_at2 hu hx hy; have v2 := ok_at2 hw hx hy
    exact line [i]
  have k3 : Pr G Ax (.imp (.conj (.all a (.all b u)) (.all a (.all b w))) (.all a (.all b (.conj u w)))) := genC2 rich pa pb t ⟨o1, o2⟩ fun x y hx hy => by
    have i := at_two (Ax := Ax) cl pa pb hu hx hy; have j := at_two (Ax := Ax) cl pa pb hw hx hy
    rw [rat2_conj]
    have v1 := ok_at2 hu hx hy; have v2 := ok_at2 hw hx hy
    exact line [i, j]
  exact line [k1, k2, k3]
include hw in
/-- ∗11·34: (x,y) : φ(x,y) .⊃. ψ(x,y) :⊃: (∃x,y) . φ(x,y) .⊃. (∃x,y) . ψ(x,y). -/
theorem cite11_34 : Pr G Ax (.imp (.all a (.all b (.imp u w))) (.imp (.ex a (.ex b u)) (.ex a (.ex b w)))) := by
  have t : TY G (rpush b (rpush a rnil)) (.imp u w) := ⟨hu, hw⟩
  have o : OK G (.all a (.all b (.imp u w))) := ⟨pa, pb, t⟩
  exact ex_impC rich cl pa o ⟨pb, hu⟩ ⟨pb, hw⟩ fun h hh => ex_impC rich cl pb o (q_at hu hh) (q_at hw hh) fun k hk => at_two (Ax := Ax) cl pa pb t hh hk
/-- ∗11·45: (∃x,y) : p . φ(x,y) :≡: p : (∃x,y) . φ(x,y). -/
theorem cite11_45 (hp : OK G p) : Pr G Ax (.iff (.ex a (.ex b (.conj (rshift (rshift p)) u))) (.conj p (.ex a (.ex b u)))) := by
  have t1 : TY G (rpush a rnil) (.ex b u) := ⟨pb, hu⟩
  have s1 := q_shift hp a
  have t2 : TY G (rpush b (rpush a rnil)) (.conj (rshift (rshift p)) u) := ⟨q_shift s1 b, hu⟩
  have o1 : OK G (.ex a (.ex b (.conj (rshift (rshift p)) u))) := ⟨pa, pb, t2⟩
  have o2 : OK G (.ex a (.conj (rshift p) (.ex b u))) := ⟨pa, s1, t1⟩
  have k := ex_iff rich cl pa (Ax := Ax) (u := .ex b (.conj (rshift (rshift p)) u)) (w := .conj (rshift p) (.ex b u)) ⟨pb, t2⟩ ⟨s1, t1⟩ fun x hx => by
    have j := cite10_35 rich cl (Ax := Ax) pb (p := rat x (rshift p)) (qrat_ok hx s1) (u := rapply (under (openA (free x))) u) (q_at hu hx)
    have e : rat x (.ex b (.conj (rshift (rshift p)) u)) = .ex b (.conj (rshift (rat x (rshift p))) (rapply (under (openA (free x))) u)) := by
      show RF.ex _ (.conj (rapply (under (openA (free x))) (rshift (rshift p))) _) = _
      rw [under_shift]
    have v1 := qrat_ok hx (show TY G (rpush a rnil) (.ex b (.conj (rshift (rshift p)) u)) from ⟨pb, t2⟩)
    have v2 := qrat_ok hx t1; have v3 := qrat_ok hx s1
    rw [e] at v1 ⊢
    show Pr G Ax (.iff _ (.conj (rat x (rshift p)) (.ex b (rapply (under (openA (free x))) u))))
    exact line [j]
  have v4 : OK G (.ex a (.ex b u)) := ⟨pa, t1⟩
  exact line [k, cite10_35 rich cl (Ax := Ax) pa hp t1]
end Eleven

/-! ## 2. ∗14·123 and ∗14·124 -/

section Two
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b)
variable (hG : WFC G) (sa : HSymm G Ax a) (sb : HSymm G Ax b) {f : RF} (hf : TY G (rpush b (rpush a rnil)) f)
  (r1 : ∀ w, G w = some b → HSubs G Ax a (rat w f)) (r2 : ∀ z, G z = some a → HSubs G Ax b (rapply (under (openA (free z))) f))
  {x y : Nat} (hx : G x = some a) (hy : G y = some b)
/-- "z = x . w = y .⊃_{z,w}. φ(z,w)". -/
abbrev backN2 (a b : RTy) (f : RF) (x y : Nat) : RF := .all a (.all b (.imp (at2 a b x y) f))
include rich cl pa pb hf hx hy
/-- ∗14·123, first line [∗11·31]: φ(z,w) .≡_{z,w}. z = x . w = y :≡: φ(z,w) .⊃_{z,w}. z = x . w = y : z = x . w = y .⊃_{z,w}. φ(z,w). -/
theorem p14_123_a : Pr G Ax (.iff (isN2 a b f x y) (.conj (onlyN2 a b f x y) (backN2 a b f x y))) := by
  have k := cite11_31 (Ax := Ax) rich cl pa pb (u := .imp f (at2 a b x y)) (w := .imp (at2 a b x y) f) (by typ2) (by typ2)
  have o1 : OK G (onlyN2 a b f x y) := ⟨pa, pb, by typ2⟩; have o2 : OK G (backN2 a b f x y) := ⟨pa, pb, by typ2⟩
  have o3 : OK G (.all a (.all b (.conj (.imp f (at2 a b x y)) (.imp (at2 a b x y) f)))) := ⟨pa, pb, by typ2⟩
  exact line [k]
include hG sa sb r1 r2 in
/-- ∗14·123 (1) [∗13·21]: … ≡: φ(z,w) .⊃_{z,w}. z = x . w = y : φ(x,y). -/
theorem p14_123_1 : Pr G Ax (.iff (isN2 a b f x y) (.conj (onlyN2 a b f x y) (rat2 x y f))) := by
  obtain ⟨s1, _⟩ := inner_steps (Ax := Ax) rich cl pa pb hf hy r1
  have c21 : Pr G Ax (.iff (backN2 a b f x y) (rat2 x y f)) := qtrace_predicative.mpr (printed_21 hG rich cl pa pb hf hx hy sa sb s1 (r2 x hx))
  have o0 := ok_at2 hf hx hy
  have o1 : OK G (onlyN2 a b f x y) := ⟨pa, pb, by typ2⟩; have o2 : OK G (backN2 a b f x y) := ⟨pa, pb, by typ2⟩
  have o3 : OK G (isN2 a b f x y) := ⟨pa, pb, by typ2⟩
  exact line [p14_123_a rich cl pa pb hf hx hy, c21]
/-- ∗14·123, before (2) [∗4·71 . ∗11·11·32]: φ(z,w) .⊃_{z,w}. z = x . w = y :⊃: φ(z,w) .≡_{z,w}. φ(z,w) . z = x . w = y. -/
theorem p14_123_b : Pr G Ax (.imp (onlyN2 a b f x y) (.all a (.all b (.iff f (.conj f (at2 a b x y)))))) := by
  have tm : TY G (rpush b (rpush a rnil)) (.imp f (at2 a b x y)) := by typ2
  have t2 : TY G (rpush b (rpush a rnil)) (at2 a b x y) := by typ2
  refine genC2 rich pa pb (u := .iff f (.conj f (at2 a b x y))) (by typ2) ⟨pa, pb, tm⟩ fun z w hz hw => ?_
  have i := at_two (Ax := Ax) cl pa pb tm hz hw
  have v := ok_at2 hf hz hw; have v' := ok_at2 t2 hz hw
  rw [rat2_imp] at i; rw [rat2_iff, rat2_conj]
  exact line [i]
/-- The next [∗11·341]: … ⊃: (∃z,w) . φ(z,w) .≡. (∃z,w) . φ(z,w) . z = x . w = y. -/
theorem p14_123_c : Pr G Ax (.imp (onlyN2 a b f x y) (.iff (.ex a (.ex b f)) (.ex a (.ex b (.conj f (at2 a b x y)))))) := by
  have t : TY G (rpush b (rpush a rnil)) (.conj f (at2 a b x y)) := by typ2
  have o1 : OK G (onlyN2 a b f x y) := ⟨pa, pb, by typ2⟩; have o2 : OK G (.ex a (.ex b f)) := ⟨pa, pb, hf⟩
  have o3 : OK G (.ex a (.ex b (.conj f (at2 a b x y)))) := ⟨pa, pb, t⟩
  have o4 : OK G (.all a (.all b (.iff f (.conj f (at2 a b x y))))) := ⟨pa, pb, by typ2⟩
  exact line [p14_123_b rich cl pa pb hf hx hy, cite11_341 (Ax := Ax) rich cl pa pb hf t]
include hG sa sb r1 r2
/-- ∗14·123 (2) [∗13·22]: … ≡. φ(x,y). The order of the two factors is ∗4·3 under "(∃z,w)" (∗11·11·341). -/
theorem p14_123_2 : Pr G Ax (.imp (onlyN2 a b f x y) (.iff (.ex a (.ex b f)) (rat2 x y f))) := by
  obtain ⟨_, s2⟩ := inner_steps (Ax := Ax) rich cl pa pb hf hy r1
  have t : TY G (rpush b (rpush a rnil)) (.conj f (at2 a b x y)) := by typ2
  have t' : TY G (rpush b (rpush a rnil)) (.conj (at2 a b x y) f) := by typ2
  have t2 : TY G (rpush b (rpush a rnil)) (at2 a b x y) := by typ2
  have c22 : Pr G Ax (.iff (.ex a (.ex b (.conj (at2 a b x y) f))) (rat2 x y f)) := qtrace_predicative.mpr (printed_22 hG rich cl pa pb hf hx hy sa sb s2 (r2 x hx))
  have k : Pr G Ax (.iff (.ex a (.ex b (.conj f (at2 a b x y)))) (.ex a (.ex b (.conj (at2 a b x y) f)))) := by
    refine ex_iff rich cl pa ⟨pb, t⟩ ⟨pb, t'⟩ fun z hz => ex_iff rich cl pb (q_at t hz) (q_at t' hz) fun w hw => ?_
    have v := ok_at2 hf hz hw; have v' := ok_at2 t2 hz hw
    show Pr G Ax (.iff (.conj (rat2 z w f) (rat2 z w (at2 a b x y))) (.conj (rat2 z w (at2 a b x y)) (rat2 z w f)))
    exact line []
  have o0 := ok_at2 hf hx hy
  have o1 : OK G (onlyN2 a b f x y) := ⟨pa, pb, by typ2⟩; have o2 : OK G (.ex a (.ex b f)) := ⟨pa, pb, hf⟩
  have o3 : OK G (.ex a (.ex b (.conj f (at2 a b x y)))) := ⟨pa, pb, t⟩
  have o4 : OK G (.ex a (.ex b (.conj (at2 a b x y) f))) := ⟨pa, pb, t'⟩
  exact line [p14_123_c rich cl pa pb hf hx hy, k, c22]
/-- ∗14·123 (3) [∗5·32]. -/
theorem p14_123_3 : Pr G Ax (.iff (.conj (onlyN2 a b f x y) (.ex a (.ex b f))) (.conj (onlyN2 a b f x y) (rat2 x y f))) := by
  have o0 := ok_at2 hf hx hy
  have o1 : OK G (onlyN2 a b f x y) := ⟨pa, pb, by typ2⟩; have o2 : OK G (.ex a (.ex b f)) := ⟨pa, pb, hf⟩
  exact line [p14_123_2 rich cl pa pb hG sa sb hf r1 r2 hx hy]
/-- **∗14·123** [(1) . (3)]. -/
theorem p14_123_lines : Pr G Ax (.conj (.iff (isN2 a b f x y) (.conj (onlyN2 a b f x y) (rat2 x y f))) (.iff (.conj (onlyN2 a b f x y) (rat2 x y f)) (.conj (onlyN2 a b f x y) (.ex a (.ex b f))))) := by
  have o0 := ok_at2 hf hx hy
  have o1 : OK G (onlyN2 a b f x y) := ⟨pa, pb, by typ2⟩; have o2 : OK G (.ex a (.ex b f)) := ⟨pa, pb, hf⟩
  have o3 : OK G (isN2 a b f x y) := ⟨pa, pb, by typ2⟩
  exact line [p14_123_1 rich cl pa pb hG sa sb hf r1 r2 hx hy, p14_123_3 rich cl pa pb hG sa sb hf r1 r2 hx hy]

omit hx hy
/-- ∗14·124 (1) [∗14·123 . ∗3·27]: (∃x,y) : φ(z,w) .≡_{z,w}. z = x . w = y :⊃. (∃x,y) . φ(x,y). -/
theorem p14_124_1 : Pr G Ax (.imp (.ex a (.ex b (IsN2 a b f))) (.ex a (.ex b f))) := by
  have t4 : TY G (rpush b (rpush a (rpush b (rpush a rnil)))) (lift2 (lift2 f)) := q_lift2 (q_lift2 hf a) b
  have tI : TY G (rpush b (rpush a rnil)) (IsN2 a b f) := ⟨pa, pb, by typ2⟩
  refine ex_imp rich cl pa ⟨pb, tI⟩ ⟨pb, hf⟩ fun x hx => ex_imp rich cl pb (q_at tI hx) (q_at hf hx) fun y hy => ?_
  show Pr G Ax (rat2 x y (.imp (IsN2 a b f) f))
  rw [rat2_imp, open_IsN2]
  have o1 : OK G (isN2 a b f x y) := ⟨pa, pb, by typ2⟩; have o0 := ok_at2 hf hx hy
  have o2 : OK G (onlyN2 a b f x y) := ⟨pa, pb, by typ2⟩; have o3 : OK G (.ex a (.ex b f)) := ⟨pa, pb, hf⟩
  exact line [p14_123_lines rich cl pa pb hG sa sb hf r1 r2 hx hy]
omit hG r1 r2
section
variable {z w u v : Nat} (hz : G z = some a) (hw : G w = some b) (hu : G u = some a) (hv : G v = some b)
include hz hw hu hv
omit sa sb in
omit rich in
include hx hy in
/-- ∗14·124, before (2) [∗11·1 . ∗3·47]: … ⊃: φ(z,w) . φ(u,v) .⊃. z = x . w = y . u = x . v = y. -/
theorem p14_124_a : Pr G Ax (.imp (isN2 a b f x y) (.imp (.conj (rat2 z w f) (rat2 u v f)) (.conj (.conj (ident' a z x) (ident' b w y)) (.conj (ident' a u x) (ident' b v y))))) := by
  have ti : TY G (rpush b (rpush a rnil)) (.iff f (at2 a b x y)) := by typ2
  have o : OK G (isN2 a b f x y) := ⟨pa, pb, ti⟩
  have u1 := ok_at2 hf hz hw; have u2 := ok_at2 hf hu hv
  have i := at_two (Ax := Ax) cl pa pb ti hz hw; have j := at_two (Ax := Ax) cl pa pb ti hu hv
  rw [rat2_iff, rat2_at2] at i j
  exact line [i, j]
include hx hy in
/-- ∗14·124 (2) [∗13·172]: … ⊃. z = u . w = v. -/
theorem p14_124_2 : Pr G Ax (.imp (isN2 a b f x y) (.imp (.conj (rat2 z w f) (rat2 u v f)) (.conj (ident' a z u) (ident' b w v)))) := by
  have o : OK G (isN2 a b f x y) := ⟨pa, pb, by typ2⟩
  have u1 := ok_at2 hf hz hw; have u2 := ok_at2 hf hu hv
  exact line [p14_124_a cl pa pb hf hx hy hz hw hu hv, cite172 rich cl pa sa hx hz hu, cite172 rich cl pb sb hy hw hv]
/-- ∗14·124 (3) [(2) . ∗11·11·35]. -/
theorem p14_124_3 : Pr G Ax (.imp (.ex a (.ex b (IsN2 a b f))) (.imp (.conj (rat2 z w f) (rat2 u v f)) (.conj (ident' a z u) (ident' b w v)))) := by
  have t4 : TY G (rpush b (rpush a (rpush b (rpush a rnil)))) (lift2 (lift2 f)) := q_lift2 (q_lift2 hf a) b
  have tI : TY G (rpush b (rpush a rnil)) (IsN2 a b f) := ⟨pa, pb, by typ2⟩
  have u1 := ok_at2 hf hz hw; have u2 := ok_at2 hf hu hv
  refine exE2 rich pa pb tI (by typ2) fun x y hx hy => ?_
  rw [open_IsN2]
  exact p14_124_2 rich cl pa pb sa sb hf hx hy hz hw hu hv
end
omit rich cl sa sb in
theorem uniqAt_typed {z w : Nat} (hz : G z = some a) (hw : G w = some b) : TY G (rpush b (rpush a rnil)) (uniqAt a b f z w) := by
  have o := ok_at2 hf hz hw
  have o' : TY G (rpush b (rpush a rnil)) (rshift (rshift (rat2 z w f))) := q_shift (q_shift o a) b
  typ2
omit rich cl sa sb in
theorem Uniq2_typed : TY G (rpush b (rpush a rnil)) (.all a (.all b (.imp (.conj (rshift (rshift f)) (lift2 (lift2 f))) (.conj (identT a (bound 3) (bound 1)) (identT b (bound 2) (bound 0)))))) := by
  have t4 : TY G (rpush b (rpush a (rpush b (rpush a rnil)))) (lift2 (lift2 f)) := q_lift2 (q_lift2 hf a) b
  have ts : TY G (rpush b (rpush a (rpush b (rpush a rnil)))) (rshift (rshift f)) := q_shift (q_shift hf a) b
  exact ⟨pa, pb, by typ2⟩
/-- ∗14·124 (4) [(3) . ∗11·11·3]. -/
theorem p14_124_4 : Pr G Ax (.imp (.ex a (.ex b (IsN2 a b f))) (Uniq2 a b f)) := by
  have t4 : TY G (rpush b (rpush a (rpush b (rpush a rnil)))) (lift2 (lift2 f)) := q_lift2 (q_lift2 hf a) b
  have oI : OK G (.ex a (.ex b (IsN2 a b f))) := ⟨pa, pb, pa, pb, by typ2⟩
  refine genC2 rich pa pb (Uniq2_typed pa pb hf) oI fun z w hz hw => ?_
  rw [open_Uniq2]
  refine genC2 rich pa pb (uniqAt_typed pa pb hf hz hw) oI fun u v hu hv => ?_
  rw [open_uniqAt]
  exact p14_124_3 rich cl pa pb sa sb hf hz hw hu hv
omit sa sb
include hx hy
/-- "φ(z,w) . φ(x,y) .⊃_{z,w}. z = x . w = y". -/
abbrev bothN2 (a b : RTy) (f : RF) (x y : Nat) : RF := .all a (.all b (.imp (.conj f (rshift (rshift (rat2 x y f)))) (at2 a b x y)))
omit rich cl hf pa pb hx hy in
theorem open_both (z w : Nat) : rat2 z w (.imp (.conj f (rshift (rshift (rat2 x y f)))) (at2 a b x y)) = .imp (.conj (rat2 z w f) (rat2 x y f)) (.conj (ident' a z x) (ident' b w y)) := by
  rw [rat2_imp, rat2_conj, rat2_at2]
  have e : rat2 z w (rshift (rshift (rat2 x y f))) = rat2 x y f := by
    show rat w (rapply (under (openA (free z))) (rshift (rshift (rat2 x y f)))) = _
    rw [under_shift, ratShift]; exact ratShift _ _
  rw [e]
/-- ∗14·124, before (5) [∗11·1]: φ(x,y) : φ(z,w) . φ(u,v) .⊃_{z,w,u,v}. z = u . w = v :⊃: φ(x,y) : φ(z,w) . φ(x,y) .⊃_{z,w}. z = x . w = y. -/
theorem p14_124_b : Pr G Ax (.imp (.conj (rat2 x y f) (Uniq2 a b f)) (.conj (rat2 x y f) (bothN2 a b f x y))) := by
  have o0 := ok_at2 hf hx hy
  have oU : OK G (Uniq2 a b f) := ⟨pa, pb, Uniq2_typed pa pb hf⟩
  have s : TY G (rpush b (rpush a rnil)) (rshift (rshift (rat2 x y f))) := q_shift (q_shift o0 a) b
  have t : TY G (rpush b (rpush a rnil)) (.imp (.conj f (rshift (rshift (rat2 x y f)))) (at2 a b x y)) := by typ2
  have oB : OK G (bothN2 a b f x y) := ⟨pa, pb, t⟩
  have k : Pr G Ax (.imp (Uniq2 a b f) (bothN2 a b f x y)) := genC2 rich pa pb t oU fun z w hz hw => by
    have i := at_two (Ax := Ax) cl pa pb (Uniq2_typed pa pb hf) hz hw
    have j := at_two (Ax := Ax) cl pa pb (uniqAt_typed pa pb hf hz hw) hx hy
    rw [open_Uniq2] at i; rw [open_uniqAt] at j
    rw [open_both]
    have u1 := ok_at2 hf hz hw
    have oA : OK G (.all a (.all b (uniqAt a b f z w))) := ⟨pa, pb, uniqAt_typed pa pb hf hz hw⟩
    exact line [i, j]
  exact line [k]
/-- The next [∗5·33]: … ⊃: φ(x,y) : φ(z,w) .⊃_{z,w}. z = x . w = y. -/
theorem p14_124_c : Pr G Ax (.imp (.conj (rat2 x y f) (Uniq2 a b f)) (.conj (rat2 x y f) (onlyN2 a b f x y))) := by
  have o0 := ok_at2 hf hx hy
  have oU : OK G (Uniq2 a b f) := ⟨pa, pb, Uniq2_typed pa pb hf⟩
  have s : TY G (rpush b (rpush a rnil)) (rshift (rshift (rat2 x y f))) := q_shift (q_shift o0 a) b
  have t : TY G (rpush b (rpush a rnil)) (.imp (.conj f (rshift (rshift (rat2 x y f)))) (at2 a b x y)) := by typ2
  have oB : OK G (bothN2 a b f x y) := ⟨pa, pb, t⟩
  have tm : TY G (rpush b (rpush a rnil)) (.imp f (at2 a b x y)) := by typ2
  have oO : OK G (onlyN2 a b f x y) := ⟨pa, pb, tm⟩
  have k : Pr G Ax (.imp (.conj (rat2 x y f) (bothN2 a b f x y)) (onlyN2 a b f x y)) := genC2 rich pa pb tm ⟨o0, oB⟩ fun z w hz hw => by
    have i := at_two (Ax := Ax) cl pa pb t hz hw
    rw [open_both] at i
    rw [rat2_imp, rat2_at2]
    have u1 := ok_at2 hf hz hw
    exact line [i]
  exact line [p14_124_b rich cl pa pb hf hx hy, k]
include hG sa sb r1 r2
/-- ∗14·124 (5) [∗14·123]: … ⊃: φ(z,w) .≡_{z,w}. z = x . w = y. -/
theorem p14_124_5 : Pr G Ax (.imp (.conj (rat2 x y f) (Uniq2 a b f)) (isN2 a b f x y)) := by
  have o0 := ok_at2 hf hx hy
  have oU : OK G (Uniq2 a b f) := ⟨pa, pb, Uniq2_typed pa pb hf⟩
  have oO : OK G (onlyN2 a b f x y) := ⟨pa, pb, by typ2⟩; have oI : OK G (isN2 a b f x y) := ⟨pa, pb, by typ2⟩
  have oe : OK G (.ex a (.ex b f)) := ⟨pa, pb, hf⟩
  exact line [p14_124_c rich cl pa pb hf hx hy, p14_123_lines rich cl pa pb hG sa sb hf r1 r2 hx hy]
omit hx hy
/-- ∗14·124 (6) [(5) . ∗11·11·34·45]: (∃x,y) . φ(x,y) : φ(z,w) . φ(u,v) .⊃_{z,w,u,v}. z = u . w = v :⊃: (∃x,y) : φ(z,w) .≡_{z,w}. z = x . w = y. -/
theorem p14_124_6 : Pr G Ax (.imp (.conj (.ex a (.ex b f)) (Uniq2 a b f)) (.ex a (.ex b (IsN2 a b f)))) := by
  have t4 : TY G (rpush b (rpush a (rpush b (rpush a rnil)))) (lift2 (lift2 f)) := q_lift2 (q_lift2 hf a) b
  have tI : TY G (rpush b (rpush a rnil)) (IsN2 a b f) := ⟨pa, pb, by typ2⟩
  have oU : OK G (Uniq2 a b f) := ⟨pa, pb, Uniq2_typed pa pb hf⟩
  have sU : TY G (rpush b (rpush a rnil)) (rshift (rshift (Uniq2 a b f))) := q_shift (q_shift oU a) b
  have tc : TY G (rpush b (rpush a rnil)) (.conj (rshift (rshift (Uniq2 a b f))) f) := ⟨sU, hf⟩
  have k : Pr G Ax (.all a (.all b (.imp (.conj (rshift (rshift (Uniq2 a b f))) f) (IsN2 a b f)))) :=
    gen0 rich pa (u := .all b (.imp (.conj (rshift (rshift (Uniq2 a b f))) f) (IsN2 a b f))) fun x hx => gen0 rich pb fun y hy => by
      show Pr G Ax (rat2 x y (.imp (.conj (rshift (rshift (Uniq2 a b f))) f) (IsN2 a b f)))
      rw [rat2_imp, rat2_conj, open_IsN2]
      have e : rat2 x y (rshift (rshift (Uniq2 a b f))) = Uniq2 a b f := by
        show rat y (rapply (under (openA (free x))) (rshift (rshift (Uniq2 a b f)))) = _
        rw [under_shift, ratShift]; exact ratShift _ _
      rw [e]
      have o0 := ok_at2 hf hx hy; have oI : OK G (isN2 a b f x y) := ⟨pa, pb, by typ2⟩
      exact line [p14_124_5 rich cl pa pb hG sa sb hf r1 r2 hx hy]
  have o1 : OK G (.ex a (.ex b (.conj (rshift (rshift (Uniq2 a b f))) f))) := ⟨pa, pb, tc⟩
  have o2 : OK G (.ex a (.ex b (IsN2 a b f))) := ⟨pa, pb, tI⟩; have o3 : OK G (.ex a (.ex b f)) := ⟨pa, pb, hf⟩
  exact line [.mp k (cite11_34 (Ax := Ax) rich cl pa pb tc tI), cite11_45 (Ax := Ax) rich cl pa pb hf oU]
/-- **∗14·124** [(1) . (4) . (6)]. -/
theorem p14_124_lines : Pr G Ax (.iff (.ex a (.ex b (IsN2 a b f))) (.conj (.ex a (.ex b f)) (Uniq2 a b f))) := by
  have t4 : TY G (rpush b (rpush a (rpush b (rpush a rnil)))) (lift2 (lift2 f)) := q_lift2 (q_lift2 hf a) b
  have oI : OK G (.ex a (.ex b (IsN2 a b f))) := ⟨pa, pb, pa, pb, by typ2⟩
  have oU : OK G (Uniq2 a b f) := ⟨pa, pb, Uniq2_typed pa pb hf⟩; have oe : OK G (.ex a (.ex b f)) := ⟨pa, pb, hf⟩
  exact line [p14_124_1 rich cl pa pb hG sa sb hf r1 r2, p14_124_4 rich cl pa pb sa sb hf, p14_124_6 rich cl pa pb hG sa sb hf r1 r2]
end Two

/-! ## 3. ∗14·131, ∗14·144, ∗14·203 -/

section Six
/-- One half of ∗11·6, for any two orders f, f' of the same function. -/
theorem half11_6 (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) {χ ψ f f' : RF} (hχ : TY G (rpush a rnil) χ) (hψ : TY G (rpush b rnil) ψ)
    (hf : TY G (rpush b (rpush a rnil)) f) (hf' : TY G (rpush a (rpush b rnil)) f')
    (op : ∀ x y, rat y (rapply (under (openA (free x))) f) = rat x (rapply (under (openA (free y))) f')) :
    Pr G Ax (.imp (.ex a (.conj χ (.ex b (.conj (lift1 ψ) f)))) (.ex b (.conj ψ (.ex a (.conj (lift1 χ) f'))))) := by
  have s1 : TY G (rpush b (rpush a rnil)) (.conj (lift1 ψ) f) := ⟨q_lift hψ a, hf⟩
  have s2 : TY G (rpush a (rpush b rnil)) (.conj (lift1 χ) f') := ⟨q_lift hχ b, hf'⟩
  have t1 : TY G (rpush a rnil) (.conj χ (.ex b (.conj (lift1 ψ) f))) := ⟨hχ, pb, s1⟩
  have t2 : TY G (rpush b rnil) (.conj ψ (.ex a (.conj (lift1 χ) f'))) := ⟨hψ, pa, s2⟩
  have oR : OK G (.ex b (.conj ψ (.ex a (.conj (lift1 χ) f')))) := ⟨pb, t2⟩
  refine exE rich pa oR t1 fun x hx => ?_
  have ox := qrat_ok hx hχ
  have k : Pr G Ax (.imp (.ex b (rapply (under (openA (free x))) (.conj (lift1 ψ) f))) (.imp (rat x χ) (.ex b (.conj ψ (.ex a (.conj (lift1 χ) f')))))) :=
    exE rich pb ⟨ox, oR⟩ (q_at s1 hx) fun y hy => by
      have i := QTrace.exI (Ax := Ax) hx (u := rapply (under (openA (free y))) (.conj (lift1 χ) f')) (q_at s2 hy) pa
      have j := QTrace.exI (Ax := Ax) hy t2 pb
      have i : Pr G Ax (.imp (.conj (rat x (rapply (under (openA (free y))) (lift1 χ))) (rat x (rapply (under (openA (free y))) f'))) (rat y (.ex a (.conj (lift1 χ) f')))) := i
      have j : Pr G Ax (.imp (.conj (rat y ψ) (rat y (.ex a (.conj (lift1 χ) f')))) _) := j
      rw [open_lift1, ← op x y] at i
      show Pr G Ax (.imp (.conj (rat y (rapply (under (openA (free x))) (lift1 ψ))) (rat y (rapply (under (openA (free x))) f))) _)
      rw [open_lift1]
      have v1 := qrat_ok hy hψ; have v2 := qrat_ok hy (q_at hf hx)
      have v3 := qrat_ok hy (show TY G (rpush b rnil) (.ex a (.conj (lift1 χ) f')) from ⟨pa, s2⟩)
      exact line [i, j]
  have o2 : OK G (.ex b (rapply (under (openA (free x))) (.conj (lift1 ψ) f))) := ⟨pb, q_at s1 hx⟩
  show Pr G Ax (.imp (.conj (rat x χ) (.ex b (rapply (under (openA (free x))) (.conj (lift1 ψ) f)))) _)
  exact line [k]
/-- ∗11·6: (∃x) :. (∃y) . φ(x,y) . ψy : χx :.≡:. (∃y) :. (∃x) . φ(x,y) . χx : ψy. -/
theorem cite11_6 (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) {χ ψ f : RF} (hχ : TY G (rpush a rnil) χ) (hψ : TY G (rpush b rnil) ψ)
    (hf : TY G (rpush b (rpush a rnil)) f) : Pr G Ax (.iff (.ex a (.conj χ (.ex b (.conj (lift1 ψ) f)))) (.ex b (.conj ψ (.ex a (.conj (lift1 χ) (exch f)))))) := by
  have hf' := q_swap hf
  have k1 := half11_6 (Ax := Ax) rich cl pa pb hχ hψ hf hf' fun x y => open_exch x y f
  have k2 := half11_6 (Ax := Ax) rich cl pb pa hψ hχ hf' hf fun y x => (open_exch x y f).symm
  have o1 : OK G (.ex a (.conj χ (.ex b (.conj (lift1 ψ) f)))) := ⟨pa, hχ, pb, q_lift hψ a, hf⟩
  have o2 : OK G (.ex b (.conj ψ (.ex a (.conj (lift1 χ) (exch f))))) := ⟨pb, hψ, pa, q_lift hχ b, hf'⟩
  exact line [k1, k2]
end Six

section One
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) {φ ψ χ : RF} (hφ : TY G (rpush a rnil) φ) (hψ : TY G (rpush a rnil) ψ)
/-- ∗14·131, first and second line [∗14·1, twice], one formula with the proposition's left side:
    (∃b) :. φx .≡ₓ. x = b :. (∃c) : ψx .≡ₓ. x = c : b = c. -/
theorem p14_131_a : elim (dd a φ ψ) = .ex a (.conj (isThe a φ) (.ex a (.conj (isThe a (lift1 ψ)) (identT a (bound 1) (bound 0))))) := rfl
include rich cl pa hφ hψ
/-- ∗14·131, third line [∗11·6]: ≡:. (∃c) :. ψx .≡ₓ. x = c :. (∃b) : φx .≡ₓ. x = b : b = c. The inner part is
    "(ιx)(φx) = c" by ∗14·1, which is the fourth line. -/
theorem p14_131_b : Pr G Ax (.iff (elim (dd a φ ψ)) (.ex a (.conj (isThe a ψ) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1))))))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  have k := cite11_6 (Ax := Ax) rich cl pa pa t t' (f := identT a (bound 1) (bound 0)) (by typ2)
  have ee : exch (identT a (bound 1) (bound 0)) = identT a (bound 0) (bound 1) := by rw [exch, r_ident]; rfl
  rw [ee, lift1_isThe, lift1_isThe] at k
  exact k
/-- ∗14·131, fifth line [∗14·13]: ≡:. (∃c) :. ψx .≡ₓ. x = c : c = (ιx)(φx). -/
theorem p14_131_c (sy : HSymm G Ax a) : Pr G Ax (.iff (.ex a (.conj (isThe a ψ) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))))) (.ex a (.conj (isThe a ψ) (Ez a φ)))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  have te : TY G (rpush a rnil) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))) := by typ2
  have te' : TY G (rpush a rnil) (Ez a φ) := by typ2
  have t1 : TY G (rpush a rnil) (.conj (isThe a ψ) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1))))) := ⟨t', te⟩
  have t2 : TY G (rpush a rnil) (.conj (isThe a ψ) (Ez a φ)) := ⟨t', te'⟩
  refine ex_iff rich cl pa t1 t2 fun c hc => ?_
  have k := route_13 (Ax := Ax) rich pa hφ sy hc
  simp only [elim] at k
  have v1 := qrat_ok hc t1; have v2 := qrat_ok hc t2
  exact line [k]
/-- **∗14·131**, PM's first proof; the last step [∗14·1] is a definition. -/
theorem p14_131_lines (sy : HSymm G Ax a) : Pr G Ax (elim (.iff (dd a φ ψ) (dd a ψ φ))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  have te : TY G (rpush a rnil) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))) := by typ2
  have o1 : OK G (elim (dd a φ ψ)) := by simp only [elim]; typ2
  have o2 : OK G (.ex a (.conj (isThe a ψ) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))))) := ⟨pa, t', te⟩
  have o3 : OK G (.ex a (.conj (isThe a ψ) (Ez a φ))) := by typ2
  have b := p14_131_b (Ax := Ax) rich cl pa hφ hψ; have c := p14_131_c rich cl pa hφ hψ sy
  simp only [elim] at b o1 ⊢
  exact line [b, c]

/-- "(∃a,c) : φx .≡ₓ. x = a : ψx .≡ₓ. x = a : ψx .≡ₓ. x = c : χx .≡ₓ. x = c", ∗14·144, fourth line. -/
abbrev Four144 (a : RTy) (φ ψ χ : RF) : RF :=
  .ex a (.ex a (.conj (.conj (rshift (isThe a φ)) (rshift (isThe a ψ))) (.conj (lift1 (isThe a ψ)) (lift1 (isThe a χ)))))
/-- ∗14·144, the step cited as "∗14·121 . ∗11·42": … ⊃:. (∃a,c) : φx .≡ₓ. x = a : χx .≡ₓ. x = c : a = c. It is ∗14·121
    carried under "(∃a,c)", which is ∗11·34. ∗11·42 parts "(∃x,y) . φ(x,y) . ψ(x,y)" in two and does not give it. -/
theorem p14_144_c (hχ : TY G (rpush a rnil) χ) : Pr G Ax (.imp (Four144 a φ ψ χ) (pairEx a a φ χ (identT a (bound 1) (bound 0)))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ; have t'' := q_isThe pa hχ
  have u1 : TY G (rpush a (rpush a rnil)) (.conj (.conj (rshift (isThe a φ)) (rshift (isThe a ψ))) (.conj (lift1 (isThe a ψ)) (lift1 (isThe a χ)))) := by typ2
  have u2 : TY G (rpush a (rpush a rnil)) (.conj (.conj (rshift (isThe a φ)) (lift1 (isThe a χ))) (identT a (bound 1) (bound 0))) := by typ2
  refine .mp (gen0 rich pa fun x hx => gen0 rich pa fun y hy => ?_) (cite11_34 (Ax := Ax) rich cl pa pa u1 u2)
  show Pr G Ax (rat2 x y (.imp _ _))
  have s : ∀ p, rat2 x y (rshift p) = rat x p := fun p => by
    show rat y (rapply (under (openA (free x))) (rshift p)) = _
    rw [under_shift]; exact ratShift _ _
  have l : ∀ p, rat2 x y (lift1 p) = rat y p := fun p => by
    show rat y (rapply (under (openA (free x))) (lift1 p)) = _
    rw [open_lift1]
  have i : rat2 x y (identT a (bound 1) (bound 0)) = ident' a x y := by simp only [rat2, rat, r_ident]; rfl
  rw [rat2_imp, rat2_conj, rat2_conj, rat2_conj, rat2_conj, rat2_conj, s, s, l, l, i, rat_isThe, rat_isThe, rat_isThe, rat_isThe]
  have o1 := ok_isN pa hφ hx; have o2 := ok_isN pa hψ hx; have o3 := ok_isN pa hψ hy; have o4 := ok_isN pa hχ hy
  exact line [p14_121_lines (Ax := Ax) rich cl pa hψ hx hy]
omit hψ
/-- ∗14·203 (1) [∗14·12·201]. -/
theorem p14_203_1 (sy : HSymm G Ax a) : Pr G Ax (.imp (.ex a (isThe a φ)) (.conj (.ex a φ) (uniq a φ))) := by
  have t := q_isThe pa hφ
  have oU : OK G (uniq a φ) := by typ2
  have k1 := p14_12_lines (Ax := Ax) rich cl pa hφ sy; have k2 := p14_201_lines (Ax := Ax) rich cl pa hφ
  simp only [elim] at k1 k2
  exact line [k1, k2]
section
variable {b : Nat} (hb : G b = some a)
include hb
/-- ∗14·203, before (2) [∗10·1]: φb : φx . φy .⊃ₓ,ᵧ. x = y :⊃: φb : φx . φb .⊃ₓ. x = b. -/
theorem p14_203_a : Pr G Ax (.imp (.conj (rat b φ) (uniq a φ)) (.conj (rat b φ) (.all a (.imp (.conj φ (rshift (rat b φ))) (identT a (bound 0) (free b)))))) := by
  have o1 := qrat_ok hb hφ
  have s := q_shift o1 a
  have oU : OK G (uniq a φ) := by typ2
  have t : TY G (rpush a rnil) (.imp (.conj φ (rshift (rat b φ))) (identT a (bound 0) (free b))) := by typ2
  have oA : OK G (.all a (.imp (.conj φ (rshift (rat b φ))) (identT a (bound 0) (free b)))) := ⟨pa, t⟩
  have k : Pr G Ax (.imp (uniq a φ) (.all a (.imp (.conj φ (rshift (rat b φ))) (identT a (bound 0) (free b))))) := genC rich pa oU t fun x hx => by
    have i := at_two (Ax := Ax) cl pa pa (u := .imp (.conj (rshift φ) (lift1 φ)) (identT a (bound 1) (bound 0))) (by typ2) hx hb
    rw [open12'] at i
    show Pr G Ax (.imp _ (.imp (.conj (rat x φ) (rat x (rshift (rat b φ)))) (rat x (identT a (bound 0) (free b)))))
    rw [ratShift]
    have o2 := qrat_ok hx hφ
    exact line [i]
  exact line [k]
/-- The next [∗5·33]: … ⊃: φb : φx .⊃ₓ. x = b. -/
theorem p14_203_b : Pr G Ax (.imp (.conj (rat b φ) (uniq a φ)) (.conj (rat b φ) (onlyN a φ b))) := by
  have o1 := qrat_ok hb hφ
  have s := q_shift o1 a
  have oU : OK G (uniq a φ) := by typ2
  have oO : OK G (onlyN a φ b) := by typ2
  have t : TY G (rpush a rnil) (.imp (.conj φ (rshift (rat b φ))) (identT a (bound 0) (free b))) := by typ2
  have oA : OK G (.all a (.imp (.conj φ (rshift (rat b φ))) (identT a (bound 0) (free b)))) := ⟨pa, t⟩
  have k : Pr G Ax (.imp (.conj (rat b φ) (.all a (.imp (.conj φ (rshift (rat b φ))) (identT a (bound 0) (free b))))) (onlyN a φ b)) :=
    genC rich pa (u := .imp φ (identT a (bound 0) (free b))) (by typ2) (by typ2) fun x hx => by
      have i := QTrace.inst (Ax := Ax) hx t pa
      have i : Pr G Ax (.imp _ (.imp (.conj (rat x φ) (rat x (rshift (rat b φ)))) (rat x (identT a (bound 0) (free b))))) := i
      rw [ratShift] at i
      have o2 := qrat_ok hx hφ
      exact line [i]
  exact line [p14_203_a rich cl pa hφ hb, k]
/-- The next [∗13·191]: … ⊃: x = b .⊃ₓ. φx : φx .⊃ₓ. x = b. -/
theorem p14_203_c (sy : HSymm G Ax a) (sφ : HSubs G Ax a φ) : Pr G Ax (.imp (.conj (rat b φ) (uniq a φ)) (.conj (.all a (.imp (identT a (bound 0) (free b)) φ)) (onlyN a φ b))) := by
  have o1 := qrat_ok hb hφ
  have oU : OK G (uniq a φ) := by typ2
  have oO : OK G (onlyN a φ b) := by typ2
  exact line [p14_203_b rich cl pa hφ hb, cite191 rich cl pa sy hφ sφ hb]
/-- ∗14·203 (2) [∗10·22]: … ⊃: φx .≡ₓ. x = b. -/
theorem p14_203_2 (sy : HSymm G Ax a) (sφ : HSubs G Ax a φ) : Pr G Ax (.imp (.conj (rat b φ) (uniq a φ)) (isN a φ b)) := by
  have o1 := qrat_ok hb hφ
  have oU : OK G (uniq a φ) := by typ2
  have k := all_conj rich cl pa (Ax := Ax) (u := .imp φ (identT a (bound 0) (free b))) (w := .imp (identT a (bound 0) (free b)) φ) (by typ2) (by typ2)
  exact line [p14_203_c rich cl pa hφ hb sy sφ, k]
end
/-- ∗14·203, before (3) [(2) . ∗10·11·28; PM print ∗10·1·28]: (∃b) : φb : φx . φy .⊃ₓ,ᵧ. x = y :⊃: (∃b) : φx .≡ₓ. x = b. -/
theorem p14_203_d (sy : HSymm G Ax a) (sφ : HSubs G Ax a φ) : Pr G Ax (.imp (.ex a (.conj φ (rshift (uniq a φ)))) (.ex a (isThe a φ))) := by
  have oU : OK G (uniq a φ) := by typ2
  have s := q_shift oU a
  refine ex_imp rich cl pa (u := .conj φ (rshift (uniq a φ))) ⟨hφ, s⟩ (q_isThe pa hφ) fun b hb => ?_
  rw [rat_isThe]
  show Pr G Ax (.imp (.conj (rat b φ) (rat b (rshift (uniq a φ)))) _)
  rw [ratShift]
  exact p14_203_2 rich cl pa hφ hb sy sφ
/-- ∗14·203 (3) [∗10·35 . ∗14·11]: (∃b) . φb : φx . φy .⊃ₓ,ᵧ. x = y :⊃. E!(ιx)(φx). -/
theorem p14_203_3 (sy : HSymm G Ax a) (sφ : HSubs G Ax a φ) : Pr G Ax (.imp (.conj (.ex a φ) (uniq a φ)) (.ex a (isThe a φ))) := by
  have t := q_isThe pa hφ
  have oU : OK G (uniq a φ) := by typ2
  have s := q_shift oU a
  have t1 : TY G (rpush a rnil) (.conj φ (rshift (uniq a φ))) := ⟨hφ, s⟩
  have t2 : TY G (rpush a rnil) (.conj (rshift (uniq a φ)) φ) := ⟨s, hφ⟩
  have o1 : OK G (.ex a (.conj φ (rshift (uniq a φ)))) := ⟨pa, t1⟩; have o2 : OK G (.ex a (.conj (rshift (uniq a φ)) φ)) := ⟨pa, t2⟩
  have k := ex_iff rich cl pa (Ax := Ax) t1 t2 fun y hy => by
    have v1 := qrat_ok hy hφ; have v2 := qrat_ok hy s
    show Pr G Ax (.iff (.conj (rat y φ) (rat y (rshift (uniq a φ)))) (.conj (rat y (rshift (uniq a φ))) (rat y φ)))
    exact line []
  exact line [p14_203_d rich cl pa hφ sy sφ, k, cite10_35 rich cl (Ax := Ax) pa oU hφ]
/-- **∗14·203** [(1) . (3)]. -/
theorem p14_203_lines (sy : HSymm G Ax a) (sφ : HSubs G Ax a φ) : Pr G Ax (elim (.iff (.E a (.base φ)) (.base (.conj (.ex a φ) (uniq a φ))))) := by
  have t := q_isThe pa hφ
  have oU : OK G (uniq a φ) := by typ2
  simp only [elim]
  exact line [p14_203_1 rich cl pa hφ sy, p14_203_3 rich cl pa hφ sy sφ]
end One
end M3
#print axioms M3.cite11_31
#print axioms M3.cite11_34
#print axioms M3.cite11_45
#print axioms M3.p14_123_a
#print axioms M3.p14_123_1
#print axioms M3.p14_123_b
#print axioms M3.p14_123_c
#print axioms M3.p14_123_2
#print axioms M3.p14_123_3
#print axioms M3.p14_123_lines
#print axioms M3.p14_124_1
#print axioms M3.p14_124_a
#print axioms M3.p14_124_2
#print axioms M3.p14_124_3
#print axioms M3.uniqAt_typed
#print axioms M3.Uniq2_typed
#print axioms M3.p14_124_4
#print axioms M3.open_both
#print axioms M3.p14_124_b
#print axioms M3.p14_124_c
#print axioms M3.p14_124_5
#print axioms M3.p14_124_6
#print axioms M3.p14_124_lines
#print axioms M3.half11_6
#print axioms M3.cite11_6
#print axioms M3.p14_131_a
#print axioms M3.p14_131_b
#print axioms M3.p14_131_c
#print axioms M3.p14_131_lines
#print axioms M3.p14_144_c
#print axioms M3.p14_203_1
#print axioms M3.p14_203_a
#print axioms M3.p14_203_b
#print axioms M3.p14_203_c
#print axioms M3.p14_203_2
#print axioms M3.p14_203_d
#print axioms M3.p14_203_3
#print axioms M3.p14_203_lines
