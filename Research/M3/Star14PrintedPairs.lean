import Research.M3.Star14PrintedB
/-
CC-099 · The printed demonstrations of ∗14, two descriptions: ∗14·111·112·113·131.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

The printed proof of ∗14·111 cites only ∗14·1 and ∗11·55; it also needs an exchange of
(∃c) and (∃b), here ∗11·23, which is proved below from ∗10·23·24.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

section Pairs
variable (rich : Rich G) (cl : Closed Predicative G Ax)
include rich cl
/-- ∗10·35: p : (∃x) . φx .≡ : (∃x) : p . φx. -/
theorem cite10_35 (pa : Predicative a) {p u : RF} (hp : OK G p) (hu : TY G (rpush a rnil) u) : Pr G Ax (.iff (.conj p (.ex a u)) (.ex a (.conj (rshift p) u))) := by
  have t : TY G (rpush a rnil) (.conj (rshift p) u) := by typ2
  have k1 : Pr G Ax (.imp (.ex a u) (.imp p (.ex a (.conj (rshift p) u)))) := exE rich pa (by typ2) hu fun y hy => line [.exI hy t pa]
  have k2 : Pr G Ax (.imp (.ex a (.conj (rshift p) u)) (.conj p (.ex a u))) := exE rich pa (by typ2) t fun y hy => line [.exI hy hu pa]
  exact line [k1, k2]
/-- ∗11·23: (∃x,y) and (∃y,x). -/
theorem cite11_23 (pa : Predicative a) (pb : Predicative b) {f : RF} (hf : TY G (rpush b (rpush a rnil)) f)
    (op : ∀ x y, rat y (rapply (under (openA (free x))) f) = rat x (rapply (under (openA (free y))) (exch f))) :
    Pr G Ax (.iff (.ex a (.ex b f)) (.ex b (.ex a (exch f)))) := by
  have hf' : TY G (rpush a (rpush b rnil)) (exch f) := q_swap hf
  have t1 : TY G (rpush a rnil) (.ex b f) := ⟨pb, hf⟩
  have t2 : TY G (rpush b rnil) (.ex a (exch f)) := ⟨pa, hf'⟩
  have k1 : Pr G Ax (.imp (.ex a (.ex b f)) (.ex b (.ex a (exch f)))) := exE rich pa (by typ2) t1 fun x hx => by
    refine exE rich pb (by typ2) (u := rapply (under (openA (free x))) f) (q_at hf hx) fun y hy => ?_
    have i := QTrace.exI (Ax := Ax) hx (u := rapply (under (openA (free y))) (exch f)) (q_at hf' hy) pa
    rw [← op x y] at i
    exact line [i, .exI hy t2 pb]
  have k2 : Pr G Ax (.imp (.ex b (.ex a (exch f))) (.ex a (.ex b f))) := exE rich pb (by typ2) t2 fun y hy => by
    refine exE rich pa (by typ2) (u := rapply (under (openA (free y))) (exch f)) (q_at hf' hy) fun x hx => ?_
    have i := QTrace.exI (Ax := Ax) hy (u := rapply (under (openA (free x))) f) (q_at hf hx) pb
    rw [op x y] at i
    exact line [i, .exI hx t1 pa]
  exact line [k1, k2]
end Pairs
theorem open_exch (x y : Nat) (f : RF) : rat y (rapply (under (openA (free x))) f) = rat x (rapply (under (openA (free y))) (exch f)) := by
  let e : Action := ⟨free, fun | 0 => free y | 1 => free x | i+2 => bound i⟩
  have h1 : rat y (rapply (under (openA (free x))) f) = rapply e f := rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
  have h2 : rapply (under (openA (free y))) (exch f) = rapply ⟨free, fun | 0 => bound 0 | 1 => free y | i+2 => bound (i+1)⟩ (rapply swapA f) := by
    refine congrArg (fun s => rapply s (rapply swapA f)) ?_
    show Action.mk _ _ = Action.mk _ _
    rw [Action.mk.injEq]
    exact ⟨rfl, funext fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
  have h3 : rat x (rapply (under (openA (free y))) (exch f)) = rapply e f := by
    have : rapply (under (openA (free y))) (rapply swapA f) = rapply ⟨free, fun | 0 => free y | 1 => bound 0 | i+2 => bound (i+1)⟩ f := rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
    show rat x (rapply (under (openA (free y))) (rapply swapA f)) = _
    rw [this]
    exact rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
  exact h1.trans h3.symm

theorem exch_shift (p : RF) : exch (rshift p) = lift1 p := rapply_then ⟨fun _ => rfl, fun i => by cases i <;> rfl⟩
theorem exch_lift (p : RF) : exch (lift1 p) = rshift p := rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | _+1 => rfl⟩
section Two
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) {φ ψ f : RF} (hφ : TY G (rpush a rnil) φ) (hψ : TY G (rpush b rnil) ψ) (hf : TY G (rpush b (rpush a rnil)) f)
include rich cl pa pb hφ hψ hf
/-- **∗14·112** ["Proof as in ∗14·111"]: ∗14·1 twice, ∗11·55. -/
theorem p14_112 : Pr G Ax (elim (.iff (.scope a (.base φ) (.scope b (.base (lift1 ψ)) (.base f))) (.base (pairEx a b φ ψ f)))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pb hψ
  have t2 : TY G (rpush b (rpush a rnil)) (isThe b (lift1 ψ)) := q_isThe pb (q_lift hψ a)
  simp only [elim]
  have tu : TY G (rpush a rnil) (.conj (isThe a φ) (.ex b (.conj (isThe b (lift1 ψ)) f))) := by typ2
  have tw : TY G (rpush a rnil) (.ex b (.conj (.conj (rshift (isThe a φ)) (lift1 (isThe b ψ))) f)) := by typ2
  refine ex_iff rich cl pa tu tw fun x hx => ?_
  have ou := qrat_ok hx tu; have ow := qrat_ok hx tw
  have o := ok_isN pa hφ hx
  have tf := q_at hf hx
  have to : TY G (rpush b rnil) (rshift (isN a φ x)) := q_shift o b
  have k := ex_iff rich cl pb (Ax := Ax) (u := .conj (rshift (isN a φ x)) (.conj (isThe b ψ) (rapply (under (openA (free x))) f))) (w := .conj (.conj (rshift (isN a φ x)) (isThe b ψ)) (rapply (under (openA (free x))) f)) (by typ2) (by typ2) fun y hy => line []
  exact line [cite10_35 rich cl pb o (u := .conj (isThe b ψ) (rapply (under (openA (free x))) f)) (by typ2), k]
/-- **∗14·111** [∗14·1 . ∗14·1 . ∗11·55], and then ∗11·23 to bring (∃c,b) to the printed
    (∃b,c), which the printed proof does not cite. -/
theorem p14_111 : Pr G Ax (elim (.iff (.scope b (.base ψ) (.scope a (.base (lift1 φ)) (.base (exch f)))) (.base (pairEx a b φ ψ f)))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pb hψ
  have hf' : TY G (rpush a (rpush b rnil)) (exch f) := q_swap hf
  have l1 := p14_112 rich cl pb pa hψ hφ hf'
  let m : RF := .conj (.conj (rshift (isThe a φ)) (lift1 (isThe b ψ))) f
  have tm : TY G (rpush b (rpush a rnil)) m := by typ2
  have l2 := cite11_23 (Ax := Ax) rich cl pa pb tm fun x y => open_exch x y m
  have t1 : TY G (rpush b rnil) (.ex a (.conj (.conj (rshift (isThe b ψ)) (lift1 (isThe a φ))) (exch f))) := by typ2
  have t2 : TY G (rpush b rnil) (.ex a (exch m)) := ⟨pa, q_swap tm⟩
  have l3 := ex_iff rich cl pb (Ax := Ax) t1 t2 fun y hy => by
    have u1 := q_at (x := y) (G := G) t1.2 hy; have u2 := q_at (x := y) (G := G) t2.2 hy
    exact ex_iff rich cl pa (Ax := Ax) u1 u2 fun x hx => by
      have v1 := qrat_ok hx u1; have v2 := qrat_ok hx u2
      have e : exch m = .conj (.conj (lift1 (isThe a φ)) (rshift (isThe b ψ))) (exch f) := by
        show RF.conj (.conj (exch (rshift (isThe a φ))) (exch (lift1 (isThe b ψ)))) (exch f) = _
        rw [exch_shift, exch_lift]
      rw [e] at v2 ⊢
      exact line []
  simp only [elim] at l1 ⊢
  exact line [l1, l2, l3]
/-- **∗14·113** [∗14·111·112]. -/
theorem p14_113 : Pr G Ax (elim (.iff (.scope b (.base ψ) (.scope a (.base (lift1 φ)) (.base (exch f)))) (.scope a (.base φ) (.scope b (.base (lift1 ψ)) (.base f))))) := by
  have l1 := p14_111 rich cl pa pb hφ hψ hf
  have l2 := p14_112 rich cl pa pb hφ hψ hf
  simp only [elim] at l1 l2 ⊢
  exact line [l1, l2]
end Two

section Same
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) {φ ψ : RF} (hφ : TY G (rpush a rnil) φ) (hψ : TY G (rpush a rnil) ψ)
include rich cl pa hφ hψ
/-- **∗14·131**, first proof [∗14·1 . ∗14·1 . ∗11·6 . ∗14·1 . ∗14·13 . ∗14·1]. The step
    by ∗11·6 is ∗14·113 at b = c. -/
theorem p14_131 (sy : HSymm G Ax a) : Pr G Ax (elim (.iff (dd a φ ψ) (dd a ψ φ))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  have tf : TY G (rpush a (rpush a rnil)) (identT a (bound 1) (bound 0)) := by typ2
  have l1 := p14_113 (Ax := Ax) rich cl pa pa hφ hψ tf
  have ee : exch (identT a (bound 1) (bound 0)) = identT a (bound 0) (bound 1) := by rw [exch, r_ident]; rfl
  have te : TY G (rpush a rnil) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1)))) := by typ2
  have te' : TY G (rpush a rnil) (Ez a φ) := by typ2
  have t1 : TY G (rpush a rnil) (.conj (isThe a ψ) (.ex a (.conj (isThe a (lift1 φ)) (identT a (bound 0) (bound 1))))) := ⟨t', te⟩
  have t2 : TY G (rpush a rnil) (.conj (isThe a ψ) (Ez a φ)) := ⟨t', te'⟩
  have l2 := ex_iff rich cl pa (Ax := Ax) t1 t2 fun c hc => by
    have k := route_13 (Ax := Ax) rich pa hφ sy hc
    simp only [elim] at k
    have v1 := qrat_ok hc t1; have v2 := qrat_ok hc t2
    exact line [k]
  simp only [elim, ee] at l1 ⊢
  exact line [l1, l2]
/-- **∗14·131**, second proof [∗14·111 . ∗4·3 . ∗13·16 . ∗11·11·341 . ∗11·2 . ∗14·111]; p. 187
    has ∗13·16, as here; "∗13·6" was the transcription's. The form of ∗14·111 used is ∗14·112. -/
theorem p14_131' (sy : HSymm G Ax a) : Pr G Ax (elim (.iff (dd a φ ψ) (dd a ψ φ))) := by
  have t := q_isThe pa hφ; have t' := q_isThe pa hψ
  have tf : TY G (rpush a (rpush a rnil)) (identT a (bound 1) (bound 0)) := by typ2
  have l1 := p14_112 (Ax := Ax) rich cl pa pa hφ hψ tf
  have l2 := p14_112 (Ax := Ax) rich cl pa pa hψ hφ tf
  let m : RF := .conj (.conj (rshift (isThe a φ)) (lift1 (isThe a ψ))) (identT a (bound 1) (bound 0))
  have tm : TY G (rpush a (rpush a rnil)) m := by typ2
  have l3 := cite11_23 (Ax := Ax) rich cl pa pa tm fun x y => open_exch x y m
  have em : exch m = .conj (.conj (lift1 (isThe a φ)) (rshift (isThe a ψ))) (identT a (bound 0) (bound 1)) := by
    show RF.conj (.conj (exch (rshift (isThe a φ))) (exch (lift1 (isThe a ψ)))) (exch _) = _
    rw [exch_shift, exch_lift, exch, r_ident]; rfl
  have t1 : TY G (rpush a rnil) (.ex a (exch m)) := ⟨pa, q_swap tm⟩
  have t2 : TY G (rpush a rnil) (.ex a (.conj (.conj (rshift (isThe a ψ)) (lift1 (isThe a φ))) (identT a (bound 1) (bound 0)))) := by typ2
  have l4 := ex_iff rich cl pa (Ax := Ax) t1 t2 fun y hy => by
    have u1 := q_at (x := y) (G := G) t1.2 hy; have u2 := q_at (x := y) (G := G) t2.2 hy
    exact ex_iff rich cl pa (Ax := Ax) u1 u2 fun x hx => by
      have v1 := qrat_ok hx u1; have v2 := qrat_ok hx u2
      rw [em] at v1 ⊢
      exact line [cite16 cl sy hx hy]
  simp only [elim] at l1 l2 ⊢
  exact line [l1, l2, l3, l4]
end Same
end M3

#print axioms M3.cite10_35
#print axioms M3.cite11_23
#print axioms M3.open_exch
#print axioms M3.exch_shift
#print axioms M3.exch_lift
#print axioms M3.p14_112
#print axioms M3.p14_111
#print axioms M3.p14_113
#print axioms M3.p14_131
#print axioms M3.p14_131'
