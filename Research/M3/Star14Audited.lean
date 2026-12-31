import Research.M3.Star14PrintedPairs
import Research.M3.Star14PrintedTwo
import Research.M3.Star14PrintedScope
import Research.M3.Star14Complete
/-
Audit of the 38 routes of ∗14 that PR #186 calls exact: printed lines that were steps inside a
proof, or were passed over, are stated here as theorems, in the printed order.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

`p14_N_k` is a line of ∗14·N; the number k is PM's where PM number the line, and a letter
marks a line without a number. `p14_N_lines` is ∗14·N obtained from them.

Where the older proof took another citation than the printed one, the printed one is used here:
∗10·5 in ∗14·21 and ·23, ∗14·122 itself in ∗14·22, ∗10·35 as one step in ∗14·18 and ·34,
∗13·195 for line (1) of ∗14·2, ∗10·311 in ∗14·26, ∗10·414 in ∗14·272. Two of these cost
premisses that the older proof did not have: ∗14·22 then needs ∗13·101 at φ and ∗13·16,
∗14·2 needs ∗13·16. They are what the cited propositions need, not what ∗14·22 and ∗14·2 need.

`handover/audit-186/` says which class each route has and why.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. Three propositions of ∗10, as cited -/

section Ten
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) {u v w z : RF}
  (hu : TY G (rpush a rnil) u) (hv : TY G (rpush a rnil) v) (hw : TY G (rpush a rnil) w)
include rich cl pa hu hv
/-- ∗10·5: (∃x) . φx . ψx .⊃: (∃x) . φx : (∃x) . ψx. -/
theorem cite10_5 : Pr G Ax (.imp (.ex a (.conj u v)) (.conj (.ex a u) (.ex a v))) := by
  have k1 := ex_imp rich cl pa (Ax := Ax) (u := .conj u v) (w := u) (by typ2) hu fun y hy => line []
  have k2 := ex_imp rich cl pa (Ax := Ax) (u := .conj u v) (w := v) (by typ2) hv fun y hy => line []
  exact line [k1, k2]
include hw
/-- ∗10·311: (x) . φx ≡ ψx .⊃: φx . χx .≡ₓ. ψx . χx. -/
theorem cite10_311 : Pr G Ax (.imp (.all a (.iff u v)) (.all a (.iff (.conj u w) (.conj v w)))) :=
  genC rich pa (u := .iff (.conj u w) (.conj v w)) (by typ2) (by typ2) fun y hy =>
    line [.inst (u := .iff u v) hy (by typ2) pa]
/-- ∗10·414: φx ≡ₓ χx . ψx ≡ₓ θx .⊃: φx ≡ ψx .≡ₓ. χx ≡ θx. -/
theorem cite10_414 (hz : TY G (rpush a rnil) z) :
    Pr G Ax (.imp (.conj (.all a (.iff u v)) (.all a (.iff w z))) (.all a (.iff (.iff u w) (.iff v z)))) :=
  genC rich pa (u := .iff (.iff u w) (.iff v z)) (by typ2) (by typ2) fun y hy =>
    line [.inst (u := .iff u v) hy (by typ2) pa, .inst (u := .iff w z) hy (by typ2) pa]
end Ten

/-! ## 2. ∗14·12 to ∗14·122 -/

section One
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) {φ ψ χ p : RF} (hφ : TY G (rpush a rnil) φ)
/-- "φx . φy .≡ₓ,ᵧ. x = b . y = b". -/
abbrev both12 (a : RTy) (φ : RF) (b : Nat) : RF :=
  .all a (.all a (.iff (.conj (rshift φ) (lift1 φ)) (.conj (identT a (bound 1) (free b)) (identT a (bound 0) (free b)))))
theorem open12c (φ : RF) (y z : Nat) : rat2 y z (.conj (rshift φ) (lift1 φ)) = .conj (rat y φ) (rat z φ) := by
  show RF.conj (rat z (rapply (under (openA (free y))) (rshift φ))) (rat z (rapply (under (openA (free y))) (lift1 φ))) = _
  rw [under_shift, open_lift1, ratShift]
theorem open12 (φ : RF) (b y z : Nat) : rat2 y z (.iff (.conj (rshift φ) (lift1 φ)) (.conj (identT a (bound 1) (free b)) (identT a (bound 0) (free b)))) =
    .iff (.conj (rat y φ) (rat z φ)) (.conj (ident' a y b) (ident' a z b)) := by
  rw [rat2_iff, open12c]; exact congrArg (RF.iff _) (rat2_at2 y z b b)
theorem open12' (φ : RF) (y z : Nat) : rat2 y z (.imp (.conj (rshift φ) (lift1 φ)) (identT a (bound 1) (bound 0))) =
    .imp (.conj (rat y φ) (rat z φ)) (ident' a y z) := by
  rw [rat2_imp, open12c]; rfl
theorem open_Ez (φ : RF) (b : Nat) : rat b (Ez a φ) = Ds a φ (identT a (free b) (bound 0)) := by
  show RF.ex a (.conj (rapply (under (openA (free b))) (isThe a (lift1 φ))) _) = _
  rw [← lift1_isThe, open_lift1]; rfl
theorem open_Ze (φ : RF) (b : Nat) : rat b (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))) = Ds a φ (identT a (bound 0) (free b)) := by
  show RF.ex a (.conj (rapply (under (openA (free b))) (isThe a (lift1 φ))) _) = _
  rw [← lift1_isThe, open_lift1]; rfl
include rich cl pa hφ
/-- ∗14·12, before (2) [∗4·38 . ∗10·1 . ∗11·11·3]: φx .≡ₓ. x = b :⊃: φx . φy .≡ₓ,ᵧ. x = b . y = b. -/
theorem p14_12_a {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (isN a φ b) (both12 a φ b)) := by
  have o := ok_isN pa hφ hb
  refine genC2 rich pa pa (by typ2) o fun y z hy hz => ?_
  rw [open12]
  exact line [at_isN pa hφ hb hy, at_isN pa hφ hb hz]
/-- ∗14·12 (2) [∗13·172]: φx .≡ₓ. x = b :⊃: φx . φy .⊃ₓ,ᵧ. x = y. -/
theorem p14_12_2 (sy : HSymm G Ax a) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (isN a φ b) (uniq a φ)) := by
  have o := ok_isN pa hφ hb
  have oB : OK G (both12 a φ b) := by typ2
  have k : Pr G Ax (.imp (both12 a φ b) (uniq a φ)) := genC2 rich pa pa (by typ2) oB fun y z hy hz => by
    have i := at_two (Ax := Ax) cl pa pa (u := .iff (.conj (rshift φ) (lift1 φ)) (.conj (identT a (bound 1) (free b)) (identT a (bound 0) (free b)))) (by typ2) hy hz
    rw [open12] at i; rw [open12']
    exact line [i, cite172 rich cl pa sy hb hy hz]
  have oU : OK G (uniq a φ) := by typ2
  exact line [p14_12_a rich cl pa hφ hb, k]
/-- **∗14·12**, by (3) [(2) . ∗10·11·23]. -/
theorem p14_12_lines (sy : HSymm G Ax a) : Pr G Ax (elim (.imp (.E a (.base φ)) (.base (uniq a φ)))) :=
  exE rich pa (by typ2) (q_isThe pa hφ) fun b hb => by rw [rat_isThe]; exact p14_12_2 rich cl pa hφ sy hb
omit rich in
/-- ∗14·121, first line [∗10·1]: Hp .⊃: φb .≡. b = b : φb .≡. b = c. -/
theorem p14_121_a {b c : Nat} (hb : G b = some a) (hc : G c = some a) :
    Pr G Ax (.imp (.conj (isN a φ b) (isN a φ c)) (.conj (.iff (rat b φ) (ident' a b b)) (.iff (rat b φ) (ident' a b c)))) := by
  have o := ok_isN pa hφ hb; have o' := ok_isN pa hφ hc
  exact line [at_isN pa hφ hb hb, at_isN pa hφ hc hb]
/-- ∗14·121, second line [∗13·15]: Hp .⊃: φb : φb .≡. b = c. -/
theorem p14_121_b {b c : Nat} (hb : G b = some a) (hc : G c = some a) :
    Pr G Ax (.imp (.conj (isN a φ b) (isN a φ c)) (.conj (rat b φ) (.iff (rat b φ) (ident' a b c)))) := by
  have o := ok_isN pa hφ hb; have o' := ok_isN pa hφ hc
  exact line [p14_121_a cl pa hφ hb hc, q_refl rich pa hb]
/-- **∗14·121** [Ass]. -/
theorem p14_121_lines {b c : Nat} (hb : G b = some a) (hc : G c = some a) : Pr G Ax (.imp (.conj (isN a φ b) (isN a φ c)) (ident' a b c)) := by
  have o := ok_isN pa hφ hb; have o' := ok_isN pa hφ hc
  exact line [p14_121_b rich cl pa hφ hb hc]
/-- ∗14·122 (1) [∗10·22 . ∗13·191]. -/
theorem p14_122_1 (sy : HSymm G Ax a) (sφ : HSubs G Ax a φ) {b : Nat} (hb : G b = some a) : Pr G Ax (.iff (isN a φ b) (.conj (onlyN a φ b) (rat b φ))) := by
  have o := ok_isN pa hφ hb
  have a1 := all_conj rich cl pa (Ax := Ax) (u := .imp φ (identT a (bound 0) (free b))) (w := .imp (identT a (bound 0) (free b)) φ) (by typ2) (by typ2)
  exact line [a1, cite191 rich cl pa sy hφ sφ hb]
/-- ∗14·122, before (2) [∗4·71 . ∗10·11·27]: φx .⊃ₓ. x = b :⊃: φx .≡ₓ. φx . x = b. -/
theorem p14_122_a {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (onlyN a φ b) (.all a (.iff φ (.conj φ (identT a (bound 0) (free b)))))) :=
  genC rich pa (u := .iff φ (.conj φ (identT a (bound 0) (free b)))) (by typ2) (by typ2) fun y hy =>
    line [.inst (u := .imp φ (identT a (bound 0) (free b))) hy (by typ2) pa]
/-- The next [∗10·281]: … ⊃: (∃x) . φx .≡. (∃x) . φx . x = b. -/
theorem p14_122_b {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (onlyN a φ b) (.iff (.ex a φ) (.ex a (.conj φ (identT a (bound 0) (free b)))))) := by
  have k := ex_iffC rich cl pa (Ax := Ax) (C := .all a (.iff φ (.conj φ (identT a (bound 0) (free b))))) (by typ2) (u := φ) (w := .conj φ (identT a (bound 0) (free b))) hφ (by typ2) fun y hy =>
    line [.inst (u := .iff φ (.conj φ (identT a (bound 0) (free b)))) hy (by typ2) pa]
  exact line [p14_122_a rich cl pa hφ hb, k]
/-- ∗14·122 (2) [∗13·195]: … ≡. φb. -/
theorem p14_122_2 (sφ : HSubs G Ax a φ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (onlyN a φ b) (.iff (.ex a φ) (rat b φ))) := by
  have k := ex_iff rich cl pa (Ax := Ax) (u := .conj φ (identT a (bound 0) (free b))) (w := .conj (identT a (bound 0) (free b)) φ) (by typ2) (by typ2) fun y hy => line []
  exact line [p14_122_b rich cl pa hφ hb, k, cite195 rich cl pa hφ sφ hb]
/-- ∗14·122 (3) [∗5·32]. -/
theorem p14_122_3 (sφ : HSubs G Ax a φ) {b : Nat} (hb : G b = some a) : Pr G Ax (.iff (.conj (onlyN a φ b) (.ex a φ)) (.conj (onlyN a φ b) (rat b φ))) := by
  have o : OK G (onlyN a φ b) := by typ2
  exact line [p14_122_2 rich cl pa hφ sφ hb]
/-- **∗14·122** [(1) . (3)]. -/
theorem p14_122_lines (sy : HSymm G Ax a) (sφ : HSubs G Ax a φ) {b : Nat} (hb : G b = some a) :
    Pr G Ax (.conj (.iff (isN a φ b) (.conj (onlyN a φ b) (rat b φ))) (.iff (.conj (onlyN a φ b) (rat b φ)) (.conj (onlyN a φ b) (.ex a φ)))) :=
  line [p14_122_1 rich cl pa hφ sy sφ hb, p14_122_3 rich cl pa hφ sφ hb]

/-! ## 3. ∗14·16 to ∗14·201 -/

/-- ∗14·15 (1) [∗14·1 . ∗13·195]: Hp .⊃: φx .≡ₓ. x = b. -/
theorem p14_15_1 (sy : HSymm G Ax a) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (Ds a φ (identT a (bound 0) (free b))) (isN a φ b)) := by
  have t := q_isThe pa hφ
  have l0 := ex_iff rich cl pa (Ax := Ax) (u := .conj (isThe a φ) (identT a (bound 0) (free b))) (w := .conj (identT a (bound 0) (free b)) (isThe a φ)) (by typ2) (by typ2) fun y hy => line []
  exact line [l0, cite195 rich cl pa t (isThe_subs rich cl pa sy hφ) hb]
/-- ∗14·15, the next line [(1) . ∗14·1]: Hp .⊃: ψ(ιx)(φx) .≡: (∃c) : x = b .≡ₓ. x = c : ψc. -/
theorem p14_15_a (sy : HSymm G Ax a) (hψ : TY G (rpush a rnil) ψ) {b : Nat} (hb : G b = some a) :
    Pr G Ax (.imp (Ds a φ (identT a (bound 0) (free b))) (.iff (Ds a φ ψ) (.ex a (body192 a b ψ)))) := by
  have t := q_isThe pa hφ
  have o := ok_isN pa hφ hb
  exact line [p14_15_1 rich cl pa hφ sy hb, same_cond rich cl pa hφ hψ hb]
/-- ∗14·16 (2) [∗14·1 . ∗13·192]: φx .≡ₓ. x = b :⊃: χ(ιx)(φx) .≡. χb. -/
theorem p14_16_2 (sy : HSymm G Ax a) (hχ : TY G (rpush a rnil) χ) (sχ : HSubs G Ax a χ) {b : Nat} (hb : G b = some a) :
    Pr G Ax (.imp (isN a φ b) (.iff (Ds a φ χ) (rat b χ))) := by
  have t := q_isThe pa hφ
  have o := ok_isN pa hφ hb
  exact line [same_cond rich cl pa hφ hχ hb, cite192 rich pa sy hχ sχ hb]
/-- ∗14·16 (3) [∗14·13·15], ψ being φ here: b = (ιx)(φx) .⊃: χb .≡. χ(ιx)(φx). -/
theorem p14_16_3 (sy : HSymm G Ax a) (hχ : TY G (rpush a rnil) χ) (sχ : HSubs G Ax a χ) {b : Nat} (hb : G b = some a) :
    Pr G Ax (.imp (Ds a φ (identT a (free b) (bound 0))) (.iff (rat b χ) (Ds a φ χ))) := by
  have t := q_isThe pa hφ
  have l1 := route_13 (Ax := Ax) rich pa hφ sy hb
  have l2 := p14_15 rich cl pa hφ sy hχ sχ hb
  simp only [elim] at l1 l2
  exact line [l1, l2]
/-- ∗14·16 (4) [(2) . (3)]. -/
theorem p14_16_4 (sy : HSymm G Ax a) (hψ : TY G (rpush a rnil) ψ) (hχ : TY G (rpush a rnil) χ) (sχ : HSubs G Ax a χ) {b : Nat} (hb : G b = some a) :
    Pr G Ax (.imp (.conj (isN a φ b) (Ds a ψ (identT a (free b) (bound 0)))) (.iff (Ds a φ χ) (Ds a ψ χ))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  have o := ok_isN pa hφ hb
  exact line [p14_16_2 rich cl pa hφ sy hχ sχ hb, p14_16_3 rich cl pa hψ sy hχ sχ hb]
/-- **∗14·16** [(1) . (4) . ∗10·11·23]. PM print "∗10·1·23": ∗10·1 has nothing to do here, and the
    generalization of (4) is ∗10·11. -/
theorem p14_16_lines (sy : HSymm G Ax a) (hψ : TY G (rpush a rnil) ψ) (hχ : TY G (rpush a rnil) χ) (sχ : HSubs G Ax a χ) :
    Pr G Ax (elim (.imp (dd a φ ψ) (.iff (.scope a (.base φ) (.base χ)) (.scope a (.base ψ) (.base χ))))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  simp only [elim]
  exact exE rich pa (u := .conj (isThe a φ) (.ex a (.conj (isThe a (lift1 ψ)) (identT a (bound 1) (bound 0))))) (by typ2) (by typ2) fun b hb => by
    show Pr G Ax (.imp (.conj (rat b (isThe a φ)) (rat b (Ez a ψ))) _)
    rw [rat_isThe, open_Ez]; exact p14_16_4 rich cl pa hφ sy hψ hχ sχ hb
/-- ∗14·17, before (2) [∗10·1 . ∗4·22]: χ!x .≡ₓ. x = b : ψ!(ιx)(φx) .≡_ψ. ψ!b :⊃: (ιx)(φx) = b .≡. b = b. -/
theorem p14_17_a {b f : Nat} (hb : G b = some a) (hf : G f = some (P1 a)) :
    Pr G Ax (.imp (.conj (.all a (.iff (eqz a b) (.atom (app (free f) (bound 0))))) (all17 a φ b)) (.iff (Ds a φ (identT a (bound 0) (free b))) (ident' a b b))) := by
  have t := q_isThe pa hφ
  have hP : Predicative (P1 a) := pred_one pa
  have tι : TY G (rpush (P1 a) rnil) (atThe a φ) := by typ2
  have tW : TY G (rpush (P1 a) rnil) (.iff (atThe a φ) (.atom (app (bound 0) (free b)))) := by typ2
  have oW : OK G (all17 a φ b) := ⟨hP, tW⟩
  have i1 := QTrace.inst (Ax := Ax) hf tW hP
  have tD : TY G (rpush a rnil) (.iff (eqz a b) (.atom (app (free f) (bound 0)))) := by typ2
  have oD : OK G (.all a (.iff (eqz a b) (.atom (app (free f) (bound 0))))) := ⟨pa, tD⟩
  have i2 := QTrace.inst (Ax := Ax) hb tD pa
  have i3 := ex_iffC rich cl pa (Ax := Ax) oD (u := .conj (isThe a φ) (identT a (bound 0) (free b))) (w := .conj (isThe a φ) (.atom (app (free f) (bound 0)))) (by typ2) (by typ2) fun c hc =>
    line [QTrace.inst (Ax := Ax) hc tD pa]
  exact line [i1, i2, i3]
/-- ∗14·17 (2) [∗13·15]. -/
theorem p14_17_2 {b f : Nat} (hb : G b = some a) (hf : G f = some (P1 a)) :
    Pr G Ax (.imp (.conj (.all a (.iff (eqz a b) (.atom (app (free f) (bound 0))))) (all17 a φ b)) (Ds a φ (identT a (bound 0) (free b)))) := by
  have t := q_isThe pa hφ
  have hP : Predicative (P1 a) := pred_one pa
  have tι : TY G (rpush (P1 a) rnil) (atThe a φ) := by typ2
  have oW : OK G (all17 a φ b) := ⟨hP, by typ2⟩
  have oD : OK G (.all a (.iff (eqz a b) (.atom (app (free f) (bound 0))))) := by typ2
  exact line [p14_17_a rich cl pa hφ hb hf, q_refl (Ax := Ax) rich pa hb]
/-- "ψ!b .⊃_ψ. ψ!(ιx)(φx)". -/
abbrev all171 (a : RTy) (φ : RF) (b : Nat) : RF := .all (P1 a) (.imp (.atom (app (bound 0) (free b))) (atThe a φ))
/-- ∗14·171, before (2) [∗10·1 . ∗12·1]: ψ!b .⊃_ψ. ψ!(ιx)(φx) :⊃: b = b .⊃. (ιx)(φx) = b. The χ of
    ∗12·1 goes by ∗10·23, which is not cited. -/
theorem p14_171_a {b : Nat} (hb : G b = some a) (r12 : HTrace G Ax (some17 a b)) :
    Pr G Ax (.imp (all171 a φ b) (.imp (ident' a b b) (Ds a φ (identT a (bound 0) (free b))))) := by
  have t := q_isThe pa hφ
  have hP : Predicative (P1 a) := pred_one pa
  have tι : TY G (rpush (P1 a) rnil) (atThe a φ) := by typ2
  have tW : TY G (rpush (P1 a) rnil) (.imp (.atom (app (bound 0) (free b))) (atThe a φ)) := by typ2
  have oW : OK G (all171 a φ b) := ⟨hP, tW⟩
  have te : TY G (rpush a rnil) (eqz a b) := by typ2
  refine .mp (qtrace_predicative.mpr r12) (exE rich hP (a := P1 a) (by typ2) (u := .all a (.iff (lift1 (eqz a b)) (.atom (app (bound 1) (bound 0))))) (by typ2) fun f hf => ?_)
  have i1 := QTrace.inst (Ax := Ax) hf tW hP
  have tD : TY G (rpush a rnil) (.iff (eqz a b) (.atom (app (free f) (bound 0)))) := by typ2
  have oD : OK G (.all a (.iff (eqz a b) (.atom (app (free f) (bound 0))))) := ⟨pa, tD⟩
  have i2 := QTrace.inst (Ax := Ax) hb tD pa
  have i3 := ex_impC rich cl pa (Ax := Ax) oD (u := .conj (isThe a φ) (.atom (app (free f) (bound 0)))) (w := .conj (isThe a φ) (identT a (bound 0) (free b))) (by typ2) (by typ2) fun c hc =>
    line [QTrace.inst (Ax := Ax) hc tD pa]
  exact line [i1, i2, i3]
/-- ∗14·171 (2) [∗13·15]. -/
theorem p14_171_2 {b : Nat} (hb : G b = some a) (r12 : HTrace G Ax (some17 a b)) : Pr G Ax (.imp (all171 a φ b) (Ds a φ (identT a (bound 0) (free b)))) := by
  have t := q_isThe pa hφ
  have hP : Predicative (P1 a) := pred_one pa
  have tι : TY G (rpush (P1 a) rnil) (atThe a φ) := by typ2
  have oW : OK G (all171 a φ b) := ⟨hP, by typ2⟩
  exact line [p14_171_a rich cl pa hφ hb r12, q_refl (Ax := Ax) rich pa hb]
/-- ∗14·171 (1) [∗14·17], with ∗10·27 not cited. -/
theorem p14_171_1 (sy : HSymm G Ax a) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (Ds a φ (identT a (bound 0) (free b))) (all171 a φ b)) := by
  have t := q_isThe pa hφ
  have hP : Predicative (P1 a) := pred_one pa
  have tι : TY G (rpush (P1 a) rnil) (atThe a φ) := by typ2
  refine genC rich hP (a := P1 a) (by typ2) (u := .imp (.atom (app (bound 0) (free b))) (atThe a φ)) (by typ2) fun f hf => ?_
  have i := QTrace.inst (Ax := Ax) hf (u := .iff (atThe a φ) (.atom (app (bound 0) (free b)))) (by typ2) hP
  exact line [p14_17a rich cl pa hφ sy hb, i]
omit rich in
/-- ∗14·18, second line [∗10·1 . Fact]: φx .≡ₓ. x = b : (x) . ψx :⊃: φx .≡ₓ. x = b : ψb. -/
theorem p14_18_a (hψ : TY G (rpush a rnil) ψ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (.conj (isN a φ b) (.all a ψ)) (.conj (isN a φ b) (rat b ψ))) := by
  have o := ok_isN pa hφ hb
  have oA : OK G (.all a ψ) := ⟨pa, hψ⟩
  exact line [.inst hb hψ pa]
/-- Third line [∗10·11·28]: (∃b) : φx .≡ₓ. x = b : (x) . ψx :⊃: (∃b) : φx .≡ₓ. x = b : ψb. -/
theorem p14_18_b (hψ : TY G (rpush a rnil) ψ) : Pr G Ax (.imp (.ex a (.conj (isThe a φ) (rshift (.all a ψ)))) (Ds a φ ψ)) := by
  have t := q_isThe pa hφ
  have oA : OK G (.all a ψ) := ⟨pa, hψ⟩
  have tA : TY G (rpush a rnil) (rshift (.all a ψ)) := q_shift oA a
  refine ex_imp rich cl pa (Ax := Ax) (u := .conj (isThe a φ) (rshift (.all a ψ))) ⟨t, tA⟩ (w := .conj (isThe a φ) ψ) (by typ2) fun y hy => ?_
  show Pr G Ax (.imp (.conj (rat y (isThe a φ)) (rat y (rshift (.all a ψ)))) (.conj (rat y (isThe a φ)) (rat y ψ)))
  rw [show rat y (rshift (.all a ψ)) = .all a ψ from ratShift y _, rat_isThe]
  exact p14_18_a cl pa hφ hψ hy
/-- Fourth line [∗10·35], which with ∗14·1·11 is **∗14·18**. -/
theorem p14_18_lines (hψ : TY G (rpush a rnil) ψ) : Pr G Ax (.imp (.conj (.ex a (isThe a φ)) (.all a ψ)) (Ds a φ ψ)) := by
  have t := q_isThe pa hφ
  have oA : OK G (.all a ψ) := ⟨pa, hψ⟩
  have tA : TY G (rpush a rnil) (rshift (.all a ψ)) := q_shift oA a
  have l := cite10_35 rich cl (Ax := Ax) pa oA t
  have c := ex_iff rich cl pa (Ax := Ax) (u := .conj (rshift (.all a ψ)) (isThe a φ)) (w := .conj (isThe a φ) (rshift (.all a ψ))) ⟨tA, t⟩ ⟨t, tA⟩ fun y hy => by
    have o1 := qrat_ok hy tA; have o2 := qrat_ok hy t
    show Pr G Ax (.iff (.conj (rat y (rshift (.all a ψ))) (rat y (isThe a φ))) (.conj (rat y (isThe a φ)) (rat y (rshift (.all a ψ)))))
    generalize rat y (rshift (.all a ψ)) = A at *
    exact line []
  have o3 : OK G (.ex a (.conj (rshift (.all a ψ)) (isThe a φ))) := ⟨pa, tA, t⟩
  have o4 : OK G (.ex a (.conj (isThe a φ) (rshift (.all a ψ)))) := ⟨pa, t, tA⟩
  exact line [l, c, p14_18_b rich cl pa hφ hψ]
omit hφ in
/-- ∗14·2 (1) [∗14·101 . ∗13·195]: (ιx)(x = a) = a .≡: x = a .≡ₓ. x = a. -/
theorem p14_2_1 (sy : HSymm G Ax a) {b : Nat} (hb : G b = some a) :
    Pr G Ax (.iff (Ds a (identT a (bound 0) (free b)) (identT a (bound 0) (free b))) (isN a (identT a (bound 0) (free b)) b)) := by
  have h : TY G (rpush a rnil) (identT a (bound 0) (free b)) := by typ2
  have t := q_isThe pa h
  have l0 := ex_iff rich cl pa (Ax := Ax) (u := .conj (isThe a (identT a (bound 0) (free b))) (identT a (bound 0) (free b))) (w := .conj (identT a (bound 0) (free b)) (isThe a (identT a (bound 0) (free b)))) (by typ2) (by typ2) fun y hy => line []
  have k := cite195 rich cl pa t (isThe_subs rich cl pa sy h) hb
  rw [rat_isThe] at k
  exact line [l0, k]
omit hφ in
/-- **∗14·2** [(1) . Id], Id being taken under (x). -/
theorem p14_2_lines (sy : HSymm G Ax a) {b : Nat} (hb : G b = some a) : Pr G Ax (elim (dEq a (identT a (bound 0) (free b)) b)) := by
  have h : TY G (rpush a rnil) (identT a (bound 0) (free b)) := by typ2
  have t := q_isThe pa h
  have l2 := gen0 (Ax := Ax) rich pa (u := .iff (identT a (bound 0) (free b)) (identT a (bound 0) (free b))) fun y hy => line []
  simp only [elim]
  exact line [p14_2_1 rich cl pa sy hb, l2]
/-- ∗14·201, second line [∗10·1]: Hp .⊃: (∃b) : φb .≡. b = b. -/
theorem p14_201_a : Pr G Ax (.imp (.ex a (isThe a φ)) (.ex a (.iff φ (identT a (bound 0) (bound 0))))) :=
  ex_imp rich cl pa (Ax := Ax) (q_isThe pa hφ) (w := .iff φ (identT a (bound 0) (bound 0))) (by typ2) fun b hb => by
    have o := ok_isN pa hφ hb
    have i := at_isN (Ax := Ax) pa hφ hb hb
    rw [rat_isThe]
    exact line [i]
/-- **∗14·201**, third line [∗13·15]: Hp .⊃: (∃b) . φb. -/
theorem p14_201_lines : Pr G Ax (elim (.imp (.E a (.base φ)) (.base (.ex a φ)))) := by
  have t := q_isThe pa hφ
  have k := ex_imp rich cl pa (Ax := Ax) (u := .iff φ (identT a (bound 0) (bound 0))) (w := φ) (by typ2) hφ fun b hb => line [q_refl rich pa hb]
  simp only [elim]
  exact line [p14_201_a rich cl pa hφ, k]

/-! ## 4. ∗14·204 to ∗14·23 -/

/-- ∗14·204, first line [∗14·202 . ∗10·11]: (b) :. φx .≡ₓ. x = b :≡: (ιx)(φx) = b. -/
theorem p14_204_a (sy : HSymm G Ax a) : Pr G Ax (.all a (.iff (isThe a φ) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))))) := by
  have t := q_isThe pa hφ
  refine gen0 rich pa (u := .iff (isThe a φ) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1))))) fun b hb => ?_
  have l := p14_202 (Ax := Ax) rich cl pa hφ sy hb
  have o := ok_isN pa hφ hb
  simp only [elim] at l
  show Pr G Ax (.iff (rat b (isThe a φ)) (rat b (.ex a _)))
  rw [rat_isThe, open_Ze]
  exact line [l]
/-- **∗14·204** [(1), by ∗10·281 . ∗14·11]. -/
theorem p14_204_lines (sy : HSymm G Ax a) : Pr G Ax (elim (.iff (.E a (.base φ)) (.ex a (.scope a (.base (lift1 φ)) (.base (identT a (bound 0) (bound 1))))))) := by
  have t := q_isThe pa hφ
  have te : TY G (rpush a rnil) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))) := by typ2
  simp only [elim]
  exact .mp (p14_204_a rich cl pa hφ sy) (ex_iffC rich cl pa (Ax := Ax) (C := .all a (.iff (isThe a φ) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))))) (by typ2) t te fun b hb =>
    .inst (u := .iff (isThe a φ) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1))))) hb (by typ2) pa)
/-- **∗14·21** [∗14·1 . ∗10·5 . ∗14·11]. -/
theorem p14_21_lines (hψ : TY G (rpush a rnil) ψ) : Pr G Ax (elim (.imp (.scope a (.base φ) (.base ψ)) (.E a (.base φ)))) := by
  have t := q_isThe pa hφ
  simp only [elim]
  exact line [cite10_5 rich cl pa (Ax := Ax) t hψ]
/-- ∗14·22 (1) [∗14·122]: φx .≡ₓ. x = b :⊃. φb. -/
theorem p14_22_1 (sy : HSymm G Ax a) (sφ : HSubs G Ax a φ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (isN a φ b) (rat b φ)) := by
  have o := ok_isN pa hφ hb
  have oO : OK G (onlyN a φ b) := by typ2
  exact line [p14_122_lines rich cl pa hφ sy sφ hb]
/-- **∗14·22** [(1) . ∗4·71 . ∗10·11·281 . ∗14·11·101]. -/
theorem p14_22_lines (sy : HSymm G Ax a) (sφ : HSubs G Ax a φ) : Pr G Ax (elim (.iff (.E a (.base φ)) (.scope a (.base φ) (.base φ)))) :=
  ex_iff rich cl pa (Ax := Ax) (q_isThe pa hφ) (w := .conj (isThe a φ) φ) ⟨q_isThe pa hφ, hφ⟩ fun b hb => by
    have o := ok_isN pa hφ hb
    show Pr G Ax (.iff (rat b (isThe a φ)) (.conj (rat b (isThe a φ)) (rat b φ)))
    rw [rat_isThe]
    exact line [p14_22_1 rich cl pa hφ sy sφ hb]
/-- ∗14·23 (1) [∗14·22 . ∗10·5 . ∗3·26]. -/
theorem p14_23_1 (hψ : TY G (rpush a rnil) ψ) (sy : HSymm G Ax a) (s : HSubs G Ax a (.conj φ ψ)) : Pr G Ax (.imp (.ex a (isThe a (.conj φ ψ))) (Ds a (.conj φ ψ) φ)) := by
  have h : TY G (rpush a rnil) (.conj φ ψ) := ⟨hφ, hψ⟩
  have t := q_isThe pa h
  have l1 := p14_22_lines rich cl pa h sy s
  have c := ex_iff rich cl pa (Ax := Ax) (u := .conj (isThe a (.conj φ ψ)) (.conj φ ψ)) (w := .conj (.conj (isThe a (.conj φ ψ)) φ) ψ) (by typ2) (by typ2) fun y hy => line []
  simp only [elim] at l1
  exact line [l1, c, cite10_5 rich cl pa (Ax := Ax) (u := .conj (isThe a (.conj φ ψ)) φ) (by typ2) hψ]
/-- **∗14·23** [(1) . (2)], (2) being ∗14·21. -/
theorem p14_23_lines (hψ : TY G (rpush a rnil) ψ) (sy : HSymm G Ax a) (s : HSubs G Ax a (.conj φ ψ)) : Pr G Ax (elim (.iff (.E a (.base (.conj φ ψ))) (.scope a (.base (.conj φ ψ)) (.base φ)))) := by
  have h : TY G (rpush a rnil) (.conj φ ψ) := ⟨hφ, hψ⟩
  have t := q_isThe pa h
  have l2 := p14_21_lines (Ax := Ax) rich cl pa h hφ
  simp only [elim] at l2 ⊢
  exact line [p14_23_1 rich cl pa hφ hψ sy s, l2]

/-! ## 5. ∗14·25 to ∗14·272 -/

/-- ∗14·25, first line [∗4·84 . ∗10·27·271]: φx .≡ₓ. x = b :⊃:. φx ⊃ₓ ψx .≡: x = b .⊃ₓ. ψx. -/
theorem p14_25_a (hψ : TY G (rpush a rnil) ψ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (isN a φ b) (.iff (.all a (.imp φ ψ)) (.all a (.imp (identT a (bound 0) (free b)) ψ)))) :=
  all_iffC rich cl pa (ok_isN pa hφ hb) (Ax := Ax) (u := .imp φ ψ) (w := .imp (identT a (bound 0) (free b)) ψ) (by typ2) (by typ2) fun x hx => by
    have o := ok_isN pa hφ hb
    exact line [at_isN pa hφ hb hx]
/-- Second line [∗13·191]: … ≡. ψb. -/
theorem p14_25_b (sy : HSymm G Ax a) (hψ : TY G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (isN a φ b) (.iff (.all a (.imp φ ψ)) (rat b ψ))) := by
  have o := ok_isN pa hφ hb
  exact line [p14_25_a rich cl pa hφ hψ hb, cite191 rich cl pa sy hψ sψ hb]
/-- ∗14·25 (1) [∗14·242]. (2) and the conclusion are ∗10·11·23 and ∗14·11. -/
theorem p14_25_1 (sy : HSymm G Ax a) (hψ : TY G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (isN a φ b) (.iff (.all a (.imp φ ψ)) (Ds a φ ψ))) := by
  have t := q_isThe pa hφ
  have o := ok_isN pa hφ hb
  exact line [p14_25_b rich cl pa hφ sy hψ sψ hb, at_242 rich cl pa hφ sy hψ sψ hb]
/-- **∗14·25** [(2) . ∗14·11]. -/
theorem p14_25_lines (sy : HSymm G Ax a) (hψ : TY G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) :
    Pr G Ax (elim (.imp (.E a (.base φ)) (.iff (.base (.all a (.imp φ ψ))) (.scope a (.base φ) (.base ψ))))) := by
  have t := q_isThe pa hφ
  simp only [elim]
  exact exE rich pa (by typ2) t fun b hb => by rw [rat_isThe]; exact p14_25_1 rich cl pa hφ sy hψ sψ hb
/-- ∗14·26, first of (2) [∗10·311]: φx .≡ₓ. x = b :⊃:. φx . ψx .≡ₓ. x = b . ψx. -/
theorem p14_26_a (hψ : TY G (rpush a rnil) ψ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (isN a φ b) (.all a (.iff (.conj φ ψ) (.conj (identT a (bound 0) (free b)) ψ)))) :=
  cite10_311 rich cl pa (Ax := Ax) hφ (v := identT a (bound 0) (free b)) (by typ2) hψ
/-- Second [∗10·281]. -/
theorem p14_26_b (hψ : TY G (rpush a rnil) ψ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (isN a φ b) (.iff (.ex a (.conj φ ψ)) (.ex a (.conj (identT a (bound 0) (free b)) ψ)))) := by
  have o := ok_isN pa hφ hb
  have k := ex_iffC rich cl pa (Ax := Ax) (C := .all a (.iff (.conj φ ψ) (.conj (identT a (bound 0) (free b)) ψ))) (by typ2) (u := .conj φ ψ) (w := .conj (identT a (bound 0) (free b)) ψ) (by typ2) (by typ2) fun y hy =>
    line [.inst (u := .iff (.conj φ ψ) (.conj (identT a (bound 0) (free b)) ψ)) hy (by typ2) pa]
  exact line [p14_26_a rich cl pa hφ hψ hb, k]
/-- Third [∗13·195]: … ≡. ψb. -/
theorem p14_26_c (hψ : TY G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (isN a φ b) (.iff (.ex a (.conj φ ψ)) (rat b ψ))) := by
  have o := ok_isN pa hφ hb
  exact line [p14_26_b rich cl pa hφ hψ hb, cite195 rich cl pa hψ sψ hb]
/-- ∗14·26 (2) [∗14·242]. -/
theorem p14_26_2 (sy : HSymm G Ax a) (hψ : TY G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (isN a φ b) (.iff (.ex a (.conj φ ψ)) (Ds a φ ψ))) := by
  have t := q_isThe pa hφ
  have o := ok_isN pa hφ hb
  exact line [p14_26_c rich cl pa hφ hψ sψ hb, at_242 rich cl pa hφ sy hψ sψ hb]
/-- ∗14·26 (3) [∗10·11·23]. -/
theorem p14_26_3 (sy : HSymm G Ax a) (hψ : TY G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) : Pr G Ax (.imp (.ex a (isThe a φ)) (.iff (.ex a (.conj φ ψ)) (Ds a φ ψ))) := by
  have t := q_isThe pa hφ
  exact exE rich pa (by typ2) t fun b hb => by rw [rat_isThe]; exact p14_26_2 rich cl pa hφ sy hψ sψ hb
/-- **∗14·26** [(1) . (3) . ∗14·25]. -/
theorem p14_26_lines (sy : HSymm G Ax a) (hψ : TY G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) :
    Pr G Ax (elim (.imp (.E a (.base φ)) (.conj (.iff (.base (.ex a (.conj φ ψ))) (.scope a (.base φ) (.base ψ))) (.iff (.scope a (.base φ) (.base ψ)) (.base (.all a (.imp φ ψ))))))) := by
  have t := q_isThe pa hφ
  have l := p14_25_lines rich cl pa hφ sy hψ sψ
  simp only [elim] at l ⊢
  exact line [p14_26_3 rich cl pa hφ sy hψ sψ, l]
omit rich cl in
/-- ∗14·27 (1) [∗4·86·21], x a name y: φx .≡. x = b :⊃:. φx .≡. ψx :≡: ψx .≡. x = b. As on p. 192,
    where the first "≡" has no subscript; the Gutenberg transcription gives it one. -/
theorem p14_27_1 (hψ : TY G (rpush a rnil) ψ) {b y : Nat} (hb : G b = some a) (hy : G y = some a) :
    Pr G Ax (.imp (.iff (rat y φ) (ident' a y b)) (.iff (.iff (rat y φ) (rat y ψ)) (.iff (rat y ψ) (ident' a y b)))) := by
  have o1 := qrat_ok hy hφ; have o2 := qrat_ok hy hψ
  have o3 : OK G (ident' a y b) := q_ident pa (.var hy) (.var hb)
  exact line []
/-- The next [(1) . ∗10·11·27]. -/
theorem p14_27_a (hψ : TY G (rpush a rnil) ψ) {b : Nat} (hb : G b = some a) :
    Pr G Ax (.imp (isN a φ b) (.all a (.iff (.iff φ ψ) (.iff ψ (identT a (bound 0) (free b)))))) :=
  genC rich pa (ok_isN pa hφ hb) (u := .iff (.iff φ ψ) (.iff ψ (identT a (bound 0) (free b)))) (by typ2) fun y hy => by
    have o := ok_isN pa hφ hb
    exact line [at_isN pa hφ hb hy, p14_27_1 pa hφ hψ hb hy]
/-- The next [∗10·271]: … φx .≡ₓ. ψx :≡: ψx .≡ₓ. x = b. -/
theorem p14_27_b (hψ : TY G (rpush a rnil) ψ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (isN a φ b) (.iff (co a φ ψ) (isN a ψ b))) := by
  have o := ok_isN pa hφ hb
  have k := all_iffC rich cl pa (Ax := Ax) (C := .all a (.iff (.iff φ ψ) (.iff ψ (identT a (bound 0) (free b))))) (by typ2) (u := .iff φ ψ) (w := .iff ψ (identT a (bound 0) (free b))) (by typ2) (by typ2) fun y hy =>
    line [.inst (u := .iff (.iff φ ψ) (.iff ψ (identT a (bound 0) (free b)))) hy (by typ2) pa]
  exact line [p14_27_a rich cl pa hφ hψ hb, k]
/-- The next [∗14·202]: … ≡. b = (ιx)(ψx). -/
theorem p14_27_c (sy : HSymm G Ax a) (hψ : TY G (rpush a rnil) ψ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (isN a φ b) (.iff (co a φ ψ) (Ds a ψ (identT a (free b) (bound 0))))) := by
  have t' := q_isThe pa hψ
  have o := ok_isN pa hφ hb
  have l := p14_202 (Ax := Ax) rich cl pa hψ sy hb
  simp only [elim] at l
  exact line [p14_27_b rich cl pa hφ hψ hb, l]
/-- ∗14·27 (2) [∗14·242], at the function ẑ = (ιx)(ψx). -/
theorem p14_27_2 (sy : HSymm G Ax a) (hψ : TY G (rpush a rnil) ψ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (isN a φ b) (.iff (co a φ ψ) (Ds a φ (Ez a ψ)))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  have ti : TY G (rpush a rnil) (Ez a ψ) := by typ2
  have o := ok_isN pa hφ hb
  exact line [p14_27_c rich cl pa hφ sy hψ hb, at_242 rich cl pa hφ sy ti (Ez_subs rich cl pa sy hψ) hb]
/-- **∗14·27** [(2) . ∗10·11·23 . ∗14·11]. -/
theorem p14_27_lines (sy : HSymm G Ax a) (hψ : TY G (rpush a rnil) ψ) : Pr G Ax (elim (.imp (.E a (.base φ)) (.iff (.base (co a φ ψ)) (dd a φ ψ)))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  have ti : TY G (rpush a rnil) (Ez a ψ) := by typ2
  simp only [elim]
  exact exE rich pa (by typ2) t fun b hb => by rw [rat_isThe]; exact p14_27_2 rich cl pa hφ sy hψ hb
/-- ∗14·271, second line [∗4·86 . ∗10·11·27]: Hp .⊃:. (x) :. φx .≡. x = b :≡: ψx .≡. x = b. -/
theorem p14_271_a (hψ : TY G (rpush a rnil) ψ) {b : Nat} (hb : G b = some a) :
    Pr G Ax (.imp (co a φ ψ) (.all a (.iff (.iff φ (identT a (bound 0) (free b))) (.iff ψ (identT a (bound 0) (free b)))))) :=
  genC rich pa (by typ2) (u := .iff (.iff φ (identT a (bound 0) (free b))) (.iff ψ (identT a (bound 0) (free b)))) (by typ2) fun y hy =>
    line [.inst (u := .iff φ ψ) hy (by typ2) pa]
/-- Third [∗10·271]. -/
theorem p14_271_b (hψ : TY G (rpush a rnil) ψ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (co a φ ψ) (.iff (isN a φ b) (isN a ψ b))) := by
  have k := all_iffC rich cl pa (Ax := Ax) (C := .all a (.iff (.iff φ (identT a (bound 0) (free b))) (.iff ψ (identT a (bound 0) (free b))))) (by typ2) (u := .iff φ (identT a (bound 0) (free b))) (w := .iff ψ (identT a (bound 0) (free b))) (by typ2) (by typ2) fun y hy =>
    line [.inst (u := .iff (.iff φ (identT a (bound 0) (free b))) (.iff ψ (identT a (bound 0) (free b)))) hy (by typ2) pa]
  have o : OK G (co a φ ψ) := by typ2
  have o1 := ok_isN pa hφ hb; have o2 := ok_isN pa hψ hb
  exact line [p14_271_a rich cl pa hφ hψ hb, k]
/-- Fourth [∗10·11·21]: Hp .⊃:. (b) :. φx .≡ₓ. x = b :≡: ψx .≡ₓ. x = b. -/
theorem p14_271_c (hψ : TY G (rpush a rnil) ψ) : Pr G Ax (.imp (co a φ ψ) (.all a (.iff (isThe a φ) (isThe a ψ)))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  exact genC rich pa (by typ2) (u := .iff (isThe a φ) (isThe a ψ)) (by typ2) fun b hb => by
    show Pr G Ax (.imp _ (.iff (rat b (isThe a φ)) (rat b (isThe a ψ))))
    rw [rat_isThe, rat_isThe]; exact p14_271_b rich cl pa hφ hψ hb
/-- **∗14·271** [∗10·281]. -/
theorem p14_271_lines (hψ : TY G (rpush a rnil) ψ) : Pr G Ax (elim (.imp (.base (co a φ ψ)) (.iff (.E a (.base φ)) (.E a (.base ψ))))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  have k := ex_iffC rich cl pa (Ax := Ax) (C := .all a (.iff (isThe a φ) (isThe a ψ))) (by typ2) t t' fun b hb =>
    .inst (u := .iff (isThe a φ) (isThe a ψ)) hb (by typ2) pa
  simp only [elim]
  exact line [p14_271_c rich cl pa hφ hψ, k]
/-- ∗14·272, second line [∗10·11·414], with ∗10·271, not cited, to put (x) on each side. -/
theorem p14_272_a (hψ : TY G (rpush a rnil) ψ) {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (co a φ ψ) (.iff (isN a φ b) (isN a ψ b))) := by
  have r := gen0 rich pa (Ax := Ax) (u := .iff (identT a (bound 0) (free b)) (identT a (bound 0) (free b))) fun y hy => line []
  have l := cite10_414 rich cl pa (Ax := Ax) hφ hψ (w := identT a (bound 0) (free b)) (by typ2) (z := identT a (bound 0) (free b)) (by typ2)
  have k := all_iffC rich cl pa (Ax := Ax) (C := .all a (.iff (.iff φ (identT a (bound 0) (free b))) (.iff ψ (identT a (bound 0) (free b))))) (by typ2) (u := .iff φ (identT a (bound 0) (free b))) (w := .iff ψ (identT a (bound 0) (free b))) (by typ2) (by typ2) fun y hy =>
    line [.inst (u := .iff (.iff φ (identT a (bound 0) (free b))) (.iff ψ (identT a (bound 0) (free b)))) hy (by typ2) pa]
  have o : OK G (co a φ ψ) := by typ2
  have o1 := ok_isN pa hφ hb; have o2 := ok_isN pa hψ hb
  exact line [r, l, k]
/-- Fourth line [Fact . ∗10·11·21]: Hp .⊃:. (b) :. φx .≡ₓ. x = b : χb :≡: ψx .≡ₓ. x = b : χb. -/
theorem p14_272_b (hψ : TY G (rpush a rnil) ψ) (hχ : TY G (rpush a rnil) χ) : Pr G Ax (.imp (co a φ ψ) (.all a (.iff (.conj (isThe a φ) χ) (.conj (isThe a ψ) χ)))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  exact genC rich pa (by typ2) (u := .iff (.conj (isThe a φ) χ) (.conj (isThe a ψ) χ)) (by typ2) fun b hb => line [p14_272_a rich cl pa hφ hψ hb]
/-- **∗14·272** [∗10·281 . ∗14·101]. -/
theorem p14_272_lines (hψ : TY G (rpush a rnil) ψ) (hχ : TY G (rpush a rnil) χ) :
    Pr G Ax (elim (.imp (.base (co a φ ψ)) (.iff (.scope a (.base φ) (.base χ)) (.scope a (.base ψ) (.base χ))))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  have k := ex_iffC rich cl pa (Ax := Ax) (C := .all a (.iff (.conj (isThe a φ) χ) (.conj (isThe a ψ) χ))) (by typ2) (u := .conj (isThe a φ) χ) (w := .conj (isThe a ψ) χ) (by typ2) (by typ2) fun b hb =>
    .inst (u := .iff (.conj (isThe a φ) χ) (.conj (isThe a ψ) χ)) hb (by typ2) pa
  simp only [elim]
  exact line [p14_272_b rich cl pa hφ hψ hχ, k]

/-! ## 6. ∗14·31 to ∗14·34 -/

section Scope
variable (sy : HSymm G Ax a) (hχ : TY G (rpush a rnil) χ) (sχ : HSubs G Ax a χ) (hp : OK G p) {b : Nat} (hb : G b = some a)
include sy hχ sχ hp hb
/-- ∗14·31 (1) [∗14·242, at p ∨ χẑ]. -/
theorem p14_31_1 : Pr G Ax (.imp (isN a φ b) (.iff (Ds a φ (.disj (rshift p) χ)) (.disj p (rat b χ)))) := by
  have t := q_isThe pa hφ
  have o := ok_isN pa hφ hb
  have k := at_242 rich cl pa hφ sy (χ := .disj (rshift p) χ) (by typ2) (subs_two cl pa sy hχ sχ hp (.d (.v 1) (.v 0))) hb
  exact line [k]
/-- ∗14·31 (2) [∗14·242 . ∗4·37]. -/
theorem p14_31_2 : Pr G Ax (.imp (isN a φ b) (.iff (.disj p (Ds a φ χ)) (.disj p (rat b χ)))) := by
  have t := q_isThe pa hφ
  have o := ok_isN pa hφ hb
  exact line [at_242 rich cl pa hφ sy hχ sχ hb]
/-- ∗14·31 (3) [(1) . (2)]; the conclusion is ∗10·23 and ∗14·11, as in `p14_31`. -/
theorem p14_31_3 : Pr G Ax (.imp (isN a φ b) (.iff (Ds a φ (.disj (rshift p) χ)) (.disj p (Ds a φ χ)))) := by
  have t := q_isThe pa hφ
  have o := ok_isN pa hφ hb
  exact line [p14_31_1 rich cl pa hφ sy hχ sχ hp hb, p14_31_2 rich cl pa hφ sy hχ sχ hp hb]
/-- ∗14·33, the three lines as in ∗14·31 [∗14·242 . ∗4·85]. -/
theorem p14_33_3 : Pr G Ax (.conj (.imp (isN a φ b) (.iff (Ds a φ (.imp (rshift p) χ)) (.imp p (rat b χ))))
    (.conj (.imp (isN a φ b) (.iff (.imp p (Ds a φ χ)) (.imp p (rat b χ)))) (.imp (isN a φ b) (.iff (Ds a φ (.imp (rshift p) χ)) (.imp p (Ds a φ χ)))))) := by
  have t := q_isThe pa hφ
  have o := ok_isN pa hφ hb
  have k := at_242 rich cl pa hφ sy (χ := .imp (rshift p) χ) (by typ2) (subs_two cl pa sy hχ sχ hp (.d (.n (.v 1)) (.v 0))) hb
  exact line [k, at_242 rich cl pa hφ sy hχ sχ hb]
/-- ∗14·331, the same [∗4·84 . ∗14·242]. -/
theorem p14_331_3 : Pr G Ax (.conj (.imp (isN a φ b) (.iff (Ds a φ (.imp χ (rshift p))) (.imp (rat b χ) p)))
    (.conj (.imp (isN a φ b) (.iff (.imp (Ds a φ χ) p) (.imp (rat b χ) p))) (.imp (isN a φ b) (.iff (Ds a φ (.imp χ (rshift p))) (.imp (Ds a φ χ) p))))) := by
  have t := q_isThe pa hφ
  have o := ok_isN pa hφ hb
  have k := at_242 rich cl pa hφ sy (χ := .imp χ (rshift p)) (by typ2) (subs_two cl pa sy hχ sχ hp (.d (.n (.v 0)) (.v 1))) hb
  exact line [k, at_242 rich cl pa hφ sy hχ sχ hb]
/-- ∗14·332, the same [∗4·86 . ∗14·242]. -/
theorem p14_332_3 : Pr G Ax (.conj (.imp (isN a φ b) (.iff (Ds a φ (.iff (rshift p) χ)) (.iff p (rat b χ))))
    (.conj (.imp (isN a φ b) (.iff (.iff p (Ds a φ χ)) (.iff p (rat b χ)))) (.imp (isN a φ b) (.iff (Ds a φ (.iff (rshift p) χ)) (.iff p (Ds a φ χ)))))) := by
  have t := q_isThe pa hφ
  have o := ok_isN pa hφ hb
  have k := at_242 rich cl pa hφ sy (χ := .iff (rshift p) χ) (by typ2) (subs_two cl pa sy hχ sχ hp (.n (.d (.n (.d (.n (.v 1)) (.v 0))) (.n (.d (.n (.v 0)) (.v 1)))))) hb
  exact line [k, at_242 rich cl pa hφ sy hχ sχ hb]
end Scope
/-- ∗14·34, second line [∗10·35]: p : (∃b) : φx .≡ₓ. x = b : χb :≡: (∃b) : p : φx .≡ₓ. x = b : χb. -/
theorem p14_34_a (hχ : TY G (rpush a rnil) χ) (hp : OK G p) : Pr G Ax (.iff (.conj p (Ds a φ χ)) (.ex a (.conj (rshift p) (.conj (isThe a φ) χ)))) :=
  cite10_35 rich cl (Ax := Ax) pa hp ⟨q_isThe pa hφ, hχ⟩
end One
end M3

#print axioms M3.cite10_5
#print axioms M3.cite10_311
#print axioms M3.cite10_414
#print axioms M3.open12c
#print axioms M3.open12
#print axioms M3.open12'
#print axioms M3.open_Ez
#print axioms M3.open_Ze
#print axioms M3.p14_12_a
#print axioms M3.p14_12_2
#print axioms M3.p14_12_lines
#print axioms M3.p14_121_a
#print axioms M3.p14_121_b
#print axioms M3.p14_121_lines
#print axioms M3.p14_122_1
#print axioms M3.p14_122_a
#print axioms M3.p14_122_b
#print axioms M3.p14_122_2
#print axioms M3.p14_122_3
#print axioms M3.p14_122_lines
#print axioms M3.p14_15_1
#print axioms M3.p14_15_a
#print axioms M3.p14_16_2
#print axioms M3.p14_16_3
#print axioms M3.p14_16_4
#print axioms M3.p14_16_lines
#print axioms M3.p14_17_a
#print axioms M3.p14_17_2
#print axioms M3.p14_171_a
#print axioms M3.p14_171_2
#print axioms M3.p14_171_1
#print axioms M3.p14_18_a
#print axioms M3.p14_18_b
#print axioms M3.p14_18_lines
#print axioms M3.p14_2_1
#print axioms M3.p14_2_lines
#print axioms M3.p14_201_a
#print axioms M3.p14_201_lines
#print axioms M3.p14_204_a
#print axioms M3.p14_204_lines
#print axioms M3.p14_21_lines
#print axioms M3.p14_22_1
#print axioms M3.p14_22_lines
#print axioms M3.p14_23_1
#print axioms M3.p14_23_lines
#print axioms M3.p14_25_a
#print axioms M3.p14_25_b
#print axioms M3.p14_25_1
#print axioms M3.p14_25_lines
#print axioms M3.p14_26_a
#print axioms M3.p14_26_b
#print axioms M3.p14_26_c
#print axioms M3.p14_26_2
#print axioms M3.p14_26_3
#print axioms M3.p14_26_lines
#print axioms M3.p14_27_1
#print axioms M3.p14_27_a
#print axioms M3.p14_27_b
#print axioms M3.p14_27_c
#print axioms M3.p14_27_2
#print axioms M3.p14_27_lines
#print axioms M3.p14_271_a
#print axioms M3.p14_271_b
#print axioms M3.p14_271_c
#print axioms M3.p14_271_lines
#print axioms M3.p14_272_a
#print axioms M3.p14_272_b
#print axioms M3.p14_272_lines
#print axioms M3.p14_31_1
#print axioms M3.p14_31_2
#print axioms M3.p14_31_3
#print axioms M3.p14_33_3
#print axioms M3.p14_331_3
#print axioms M3.p14_332_3
#print axioms M3.p14_34_a
