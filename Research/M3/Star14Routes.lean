import Research.M3.Star14Strength
/-
CC-085 · Printed demonstrations of ∗14, step by step.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

`Star14` obtains its derivations from truth in all structures. The ones below are
built directly, following the demonstrations printed on pp. 184–193. A number in a
comment is a proposition cited there. Earlier propositions of ∗13 that a printed
proof cites are given as premisses, so that a proof shows what its *route* uses;
`Star14` and `Star14Strength` show what the proposition needs. Where the two differ
the comment says so. Everything is in `QTrace Predicative`, that is, in `HTrace`.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}

local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative

/-! ## 1. Under the quantifier -/

theorem open_lift1 (y : Nat) (p : RF) : rapply (under (openA (free y))) (lift1 p) = p := by
  have e : p = rapply (under ⟨free, bound⟩) p := by
    have : ∀ (p : RF) (s : Action), (∀ z, s.name z = free z) → (∀ i, s.idx i = bound i) → rapply s p = p := by
      have at' : ∀ (t : T) (s : Action), (∀ z, s.name z = free z) → (∀ i, s.idx i = bound i) → act s t = t := by
        intro t
        induction t with
        | free z => exact fun s h _ => h z
        | bound i => exact fun s _ k => k i
        | app f u ih jh => exact fun s h k => congrArg₂ app (ih s h k) (jh s h k)
        | all b t ih => exact fun s h k => congrArg (T.all b) (ih _ (fun z => by show liftT (s.name z) = _; rw [h z]; rfl) fun i => by
            cases i with | zero => rfl | succ j => show liftT (s.idx j) = _; rw [k j]; rfl)
      intro p
      induction p with
      | atom t => exact fun s h k => congrArg RF.atom (at' t s h k)
      | neg _ ih => exact fun s h k => congrArg RF.neg (ih s h k)
      | disj _ _ ih jh => intro s h k; show RF.disj _ _ = _; rw [ih s h k, jh s h k]
      | bind q b _ ih => exact fun s h k => congrArg (RF.bind q b) (ih _ (fun z => by show liftT (s.name z) = _; rw [h z]; rfl) fun i => by
          cases i with | zero => rfl | succ j => show liftT (s.idx j) = _; rw [k j]; rfl)
    exact (this p _ (fun _ => rfl) (fun i => by cases i <;> rfl)).symm
  conv => rhs; rw [e]
  exact rapply_then (then_under ⟨fun _ => rfl, fun _ => rfl⟩)
/-- (φx .≡ₓ. x = b) at the name y. -/
theorem rat_isThe (a : RTy) (φ : RF) (y : Nat) : rat y (isThe a φ) = isN a φ y := by
  show RF.all a (.iff (rapply (under (openA (free y))) (lift1 φ)) (identT a (bound 0) (free y))) = _
  rw [open_lift1]

section Under
variable (pa : Predicative a) (sa : Sup G a) {u w : RF} (hu : QTyped Predicative G (rpush a rnil) u) (hw : QTyped Predicative G (rpush a rnil) w)
include pa sa hu hw
/-- ∗10·28. -/
theorem q_ex_mono (d : ∀ y, G y = some a → Pr G Ax (.imp (rat y u) (rat y w))) : Pr G Ax (.imp (.ex a u) (.ex a w)) := by
  obtain ⟨y, y1, hy⟩ := sa (top u + top w)
  exact BT.ex_elim hy pa ⟨pa, hw⟩ hu (show ¬ mentions y w from top_fresh (by omega)) (top_fresh (by omega))
    (BT.imp_trans (d y hy) (.exI hy hw pa) (qrat_ok hy hu) (qrat_ok hy hw) ⟨pa, hw⟩)
/-- ∗10·281. -/
theorem q_ex_iff (d : ∀ y, G y = some a → Pr G Ax (.iff (rat y u) (rat y w))) : Pr G Ax (.iff (.ex a u) (.ex a w)) :=
  BT.iff_mk ⟨pa, hu⟩ ⟨pa, hw⟩ (q_ex_mono pa sa hu hw fun y h => .mp (d y h) (BT.iff_left (qrat_ok h hu) (qrat_ok h hw)))
    (q_ex_mono pa sa hw hu fun y h => .mp (d y h) (BT.iff_right (qrat_ok h hu) (qrat_ok h hw)))
end Under

section Routes
variable (rich : Rich G) (pa : Predicative a) {φ ψ : RF} (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ)
include rich pa

/-- ∗13·15, derived. -/
theorem q_refl {x : Nat} (hx : G x = some a) : Pr G Ax (ident' a x x) := by
  have hP := pred_one pa
  obtain ⟨f, f1, hf⟩ := rich _ (predicative_wf _ hP) (x + 1)
  have n : x ≠ f := by omega
  exact BT.gen_all (u := .imp (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free x)))) hf hP (by simp [mentions, FV, n])
    (BT.ident (p := .atom (app (free f) (free x))) ⟨_, .ap (.var hf) (.var hx)⟩)

omit rich pa in
theorem q_id {B : RCtx} {s t : T} (pa : Predicative a) (hs : RHas G B s a) (ht : RHas G B t a) : QTyped Predicative G B (identT a s t) := q_ident pa hs ht
omit rich in
include hφ in
theorem ok_isN {x : Nat} (hx : G x = some a) : OK G (isN a φ x) := by typ
omit rich in
include hφ in
theorem at_isN {x y : Nat} (hx : G x = some a) (hy : G y = some a) : Pr G Ax (.imp (isN a φ x) (.iff (rat y φ) (ident' a y x))) :=
  .inst (u := .iff φ (identT a (bound 0) (free x))) hy (by typ) pa
omit rich in
include hφ in
/-- ∗14·1, ∗14·101 [∗4·2 . (∗14·01)] and ∗14·11 [∗4·2 . (∗14·02)]. -/
theorem route_1 {ψ : RF} (hψ : QTyped Predicative G (rpush a rnil) ψ) :
    Pr G Ax (elim (.iff (.scope a (.base φ) (.base ψ)) (.base (.ex a (.conj (isThe a φ) ψ))))) ∧
    Pr G Ax (elim (.iff (.E a (.base φ)) (.base (.ex a (isThe a φ))))) :=
  have t := q_isThe pa hφ
  ⟨BT.iff_refl ⟨pa, t, hψ⟩, BT.iff_refl ⟨pa, t⟩⟩
omit rich in
include hφ hψ in
/-- **∗14·21** [∗14·1 . ∗10·5 . ∗14·11]. -/
theorem route_21 (sa : Sup G a) : Pr G Ax (elim (.imp (.scope a (.base φ) (.base ψ)) (.E a (.base φ)))) := by
  have t := q_isThe pa hφ
  refine q_ex_mono pa sa (u := .conj (isThe a φ) ψ) ⟨t, hψ⟩ t fun y hy => ?_
  have o1 := qrat_ok hy t; have o2 := qrat_ok hy hψ
  exact BT.tautL [rat y (isThe a φ), rat y ψ] (.i (.c (.v 0) (.v 1)) (.v 0)) (by oks) o1 (by table)
include hφ in
/-- **∗14·122**, the part used in ∗14·22: φx .≡ₓ. x = b :⊃. φb [∗10·1 . ∗13·15]. -/
theorem route_122 {y : Nat} (hy : G y = some a) : Pr G Ax (.imp (isN a φ y) (rat y φ)) := by
  have o := ok_isN pa hφ hy; have o1 := qrat_ok hy hφ; have o2 : OK G (ident' a y y) := by typ
  exact .mp (q_refl rich pa hy) (.mp (at_isN pa hφ hy hy) (BT.tautL [isN a φ y, rat y φ, ident' a y y] (.i (.i (.v 0) (.e (.v 1) (.v 2))) (.i (.v 2) (.i (.v 0) (.v 1)))) (by oks) o (by table)))
include hφ in
/-- **∗14·22** [∗14·122 . ∗4·71 . ∗10·281 . ∗14·11·101]. -/
theorem route_22 : Pr G Ax (elim (.iff (.E a (.base φ)) (.scope a (.base φ) (.base φ)))) := by
  have t := q_isThe pa hφ
  refine q_ex_iff pa (rich _ (predicative_wf _ pa)) (w := .conj (isThe a φ) φ) t ⟨t, hφ⟩ fun y hy => ?_
  have o1 := qrat_ok hy t; have o2 := qrat_ok hy hφ
  have k := route_122 (Ax := Ax) rich pa hφ hy
  rw [← rat_isThe] at k
  exact .mp k (BT.tautL [rat y (isThe a φ), rat y φ] (.i (.i (.v 0) (.v 1)) (.e (.v 0) (.c (.v 0) (.v 1)))) (by oks) o1 (by table))
include hφ in
/-- **∗14·28** [∗13·15 . ∗4·73 . ∗10·281 . ∗14·1·11], both descriptions being taken at
    once: [(ιx)(φx)] . (ιx)(φx) = (ιx)(φx) with one elimination. -/
theorem route_28 : Pr G Ax (elim (.iff (.E a (.base φ)) (.scope a (.base φ) (.base (identT a (bound 0) (bound 0)))))) := by
  have t := q_isThe pa hφ
  have i : QTyped Predicative G (rpush a rnil) (identT a (bound 0) (bound 0)) := by typ
  refine q_ex_iff pa (rich _ (predicative_wf _ pa)) (w := .conj (isThe a φ) (identT a (bound 0) (bound 0))) t ⟨t, i⟩ fun y hy => ?_
  have o1 := qrat_ok hy t; have o2 := qrat_ok hy i
  exact .mp (q_refl rich pa hy) (BT.tautL [rat y (isThe a φ), rat y (identT a (bound 0) (bound 0))] (.i (.v 1) (.e (.v 0) (.c (.v 0) (.v 1)))) (by oks) o1 (by table))
include hφ in
/-- **∗14·13** [∗14·1 . ∗13·16 . ∗4·36 . ∗10·281], ∗13·16 being the premiss. -/
theorem route_13 (s : HSymm G Ax a) {x : Nat} (hx : G x = some a) : Pr G Ax (elim (.iff (eqD a φ x) (dEq a φ x))) := by
  have t := q_isThe pa hφ
  have i : QTyped Predicative G (rpush a rnil) (identT a (free x) (bound 0)) := by typ
  have j : QTyped Predicative G (rpush a rnil) (identT a (bound 0) (free x)) := by typ
  refine q_ex_iff pa (rich _ (predicative_wf _ pa)) (u := .conj (isThe a φ) _) (w := .conj (isThe a φ) _) ⟨t, i⟩ ⟨t, j⟩ fun y hy => ?_
  have o1 := qrat_ok hy t; have o2 : OK G (ident' a x y) := by typ
  have o3 : OK G (ident' a y x) := by typ
  exact .mp (qtrace_predicative.mpr (s hy hx)) (.mp (qtrace_predicative.mpr (s hx hy)) (BT.tautL [rat y (isThe a φ), ident' a x y, ident' a y x]
    (.i (.i (.v 1) (.v 2)) (.i (.i (.v 2) (.v 1)) (.e (.c (.v 0) (.v 1)) (.c (.v 0) (.v 2))))) (by oks) o1 (by table)))
omit rich in
include hφ in
/-- **∗14·201** [∗14·11 . ∗10·1 . ∗13·15]. -/
theorem route_201 (rich : Rich G) : Pr G Ax (elim (.imp (.E a (.base φ)) (.base (.ex a φ)))) :=
  q_ex_mono pa (rich _ (predicative_wf _ pa)) (q_isThe pa hφ) hφ fun y hy => by rw [rat_isThe]; exact route_122 rich pa hφ hy
include hφ in
/-- **∗14·121** [∗10·1 . ∗13·15 . Ass]. -/
theorem route_121 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : Pr G Ax (.imp (.conj (isN a φ x) (isN a φ y)) (ident' a x y)) := by
  have o1 := ok_isN pa hφ hx; have o2 := ok_isN pa hφ hy; have o3 := qrat_ok hx hφ
  have o4 : OK G (ident' a x y) := by typ
  exact .mp (route_122 rich pa hφ hx) (.mp (at_isN pa hφ hy hx) (BT.tautL [isN a φ x, isN a φ y, rat x φ, ident' a x y]
    (.i (.i (.v 1) (.e (.v 2) (.v 3))) (.i (.i (.v 0) (.v 2)) (.i (.c (.v 0) (.v 1)) (.v 3)))) (by oks) o1 (by table)))
include hφ hψ in
/-- **∗14·18** [∗10·1 . Fact . ∗10·28 . ∗10·35 . ∗14·1·11]; ∗10·23 does the work of
    ∗10·28·35 here. -/
theorem route_18 : Pr G Ax (elim (.imp (.E a (.base φ)) (.imp (.base (.all a ψ)) (.scope a (.base φ) (.base ψ))))) := by
  have t := q_isThe pa hφ
  have tc : QTyped Predicative G (rpush a rnil) (.conj (isThe a φ) ψ) := ⟨t, hψ⟩
  have oA : OK G (.all a ψ) := ⟨pa, hψ⟩
  have oE : OK G (.ex a (.conj (isThe a φ) ψ)) := ⟨pa, tc⟩
  obtain ⟨y, y1, hy⟩ := rich _ (predicative_wf _ pa) (top (.imp (.all a ψ) (.ex a (.conj (isThe a φ) ψ))) + top (isThe a φ))
  have o1 := qrat_ok hy t; have o2 := qrat_ok hy hψ
  refine BT.ex_elim hy pa (C := .imp (.all a ψ) (.ex a (.conj (isThe a φ) ψ))) ⟨oA, oE⟩ t (top_fresh (by omega)) (show ¬ mentions y (isThe a φ) from top_fresh (by omega)) ?_
  exact .mp (.exI (u := .conj (isThe a φ) ψ) hy tc pa) (.mp (.inst hy hψ pa) (BT.tautL [.all a ψ, rat y ψ, rat y (isThe a φ), .ex a (.conj (isThe a φ) ψ)]
    (.i (.i (.v 0) (.v 1)) (.i (.i (.c (.v 2) (.v 1)) (.v 3)) (.i (.v 2) (.i (.v 0) (.v 3))))) (by oks) oA (by table)))
omit rich in
include hφ in
/-- **∗14·12** [∗14·11 . ∗10·1 . ∗13·172 . ∗11·11·3 . ∗10·11·23], ∗13·172 being the premiss. -/
theorem route_12 (rich : Rich G) (c172 : ∀ {x y z : Nat}, G x = some a → G y = some a → G z = some a → HTrace G Ax (.imp (.conj (ident' a y x) (ident' a z x)) (ident' a y z))) :
    Pr G Ax (elim (.imp (.E a (.base φ)) (.base (uniq a φ)))) := by
  have t := q_isThe pa hφ
  have wa := predicative_wf _ pa
  have oU : OK G (uniq a φ) := by typ
  obtain ⟨b, b1, hb⟩ := rich _ wa (top (uniq a φ) + top (isThe a φ))
  refine BT.ex_elim (C := uniq a φ) (u := isThe a φ) hb pa oU t (top_fresh (by omega)) (show ¬ mentions b (isThe a φ) from top_fresh (by omega)) ?_
  rw [rat_isThe]
  have o := ok_isN pa hφ hb
  let V : RF := .all a (.imp (.conj (rshift φ) (lift1 φ)) (identT a (bound 1) (bound 0)))
  have tV : QTyped Predicative G (rpush a rnil) V := by typ
  obtain ⟨y, y1, hy⟩ := rich _ wa (top (isN a φ b) + top V)
  refine BT.gen_imp (C := isN a φ b) (u := V) hy pa o tV (top_fresh (by omega)) (top_fresh (by omega)) ?_
  have ey : rat y V = .all a (.imp (.conj (rshift (rat y φ)) φ) (identT a (free y) (bound 0))) := by
    show RF.all a (.imp (.conj (rapply (under (openA (free y))) (rshift φ)) (rapply (under (openA (free y))) (lift1 φ))) (identT a (free y) (bound 0))) = _
    rw [open_lift1, under_shift]
  rw [ey]
  have oy := qrat_ok hy hφ
  let W : RF := .imp (.conj (rshift (rat y φ)) φ) (identT a (free y) (bound 0))
  have tW : QTyped Predicative G (rpush a rnil) W := by
    have h1 := q_shift oy a
    show QTyped Predicative G (rpush a rnil) (.imp (.conj (rshift (rat y φ)) φ) (identT a (free y) (bound 0)))
    typ
  obtain ⟨z, z1, hz⟩ := rich _ wa (top (isN a φ b) + top W)
  refine BT.gen_imp (C := isN a φ b) (u := W) hz pa o tW (top_fresh (by omega)) (top_fresh (by omega)) ?_
  have ez : rat z W = .imp (.conj (rat y φ) (rat z φ)) (ident' a y z) := by
    show RF.imp (.conj (rat z (rshift (rat y φ))) (rat z φ)) (ident' a y z) = _
    rw [ratShift]
  rw [ez]
  have oz := qrat_ok hz hφ
  have i1 : OK G (ident' a y b) := by typ
  have i2 : OK G (ident' a z b) := by typ
  have i3 : OK G (ident' a y z) := by typ
  exact .mp (qtrace_predicative.mpr (c172 hb hy hz)) (.mp (at_isN pa hφ hb hz) (.mp (at_isN pa hφ hb hy)
    (BT.tautL [isN a φ b, rat y φ, rat z φ, ident' a y b, ident' a z b, ident' a y z]
      (.i (.i (.v 0) (.e (.v 1) (.v 3))) (.i (.i (.v 0) (.e (.v 2) (.v 4))) (.i (.i (.c (.v 3) (.v 4)) (.v 5)) (.i (.v 0) (.i (.c (.v 1) (.v 2)) (.v 5))))))
      (by oks) o (by table))))

/-- **∗14·17**, the lines (2) to (5) on p. 188: from ψ!(ιx)(φx) .≡_ψ. ψ!b to
    (ιx)(φx) = b, by **∗12·1 at the expression "z = b"**: (∃χ) : χ!z .≡_z. z = b.
    The premiss is that instance of reducibility, and nothing else. The expression
    contains an apparent function variable, by ∗13·01, and no letter ψ: this use of
    ∗12·1 is one of the expression reading. -/
theorem route_17 {x : Nat} (hx : G x = some a) (hφ : QTyped Predicative G (rpush a rnil) φ) (r12 : HTrace G Ax (comp a (order a + 1) (eqz a x))) :
    Pr G Ax (elim (.imp (.all (P1 a) (.iff (.scope a (.base (lift1 φ)) (.base (.atom (app (bound 1) (bound 0))))) (.base (.atom (app (bound 0) (free x)))))) (dEq a φ x))) := by
  have hP : Predicative (P1 a) := pred_one pa
  have t := q_isThe pa hφ
  let d : DF := .iff (.scope a (.base (lift1 φ)) (.base (.atom (app (bound 1) (bound 0))))) (.base (.atom (app (bound 0) (free x))))
  have at1 : QTyped Predicative G (rpush a (rpush (P1 a) rnil)) (.atom (app (bound 1) (bound 0))) := ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  have at0 : QTyped Predicative G (rpush (P1 a) rnil) (.atom (app (bound 0) (free x))) := ⟨_, .ap (.idx rfl) (.var hx)⟩
  have td : QTyped Predicative G (rpush (P1 a) rnil) (elim d) := elim_typed (d := d) (by typ)
  have oL : OK G (.all (P1 a) (elim d)) := ⟨hP, td⟩
  have tj : QTyped Predicative G (rpush a rnil) (.conj (isThe a φ) (identT a (bound 0) (free x))) := by typ
  have oR : OK G (elim (dEq a φ x)) := ⟨pa, tj⟩
  let D0 : RF := .all a (.iff (rapply (under weak) (eqz a x)) (.atom (app (bound 1) (bound 0))))
  have tD0 : QTyped Predicative G (rpush (P1 a) rnil) D0 := by
    have e1 : QTyped Predicative G (rpush a (rpush (P1 a) rnil)) (rapply (under weak) (eqz a x)) := q_lift (by typ) _
    show QTyped Predicative G (rpush (P1 a) rnil) (.all a (.iff (rapply (under weak) (eqz a x)) (.atom (app (bound 1) (bound 0)))))
    typ
  obtain ⟨χ, c1, hχ⟩ := rich _ (predicative_wf _ hP) (top D0 + top (.imp (.all (P1 a) (elim d)) (elim (dEq a φ x))))
  refine .mp (qtrace_predicative.mpr r12) (BT.ex_elim (C := .imp (.all (P1 a) (elim d)) (elim (dEq a φ x))) (u := D0) hχ hP ⟨oL, oR⟩ tD0 (top_fresh (by omega)) (top_fresh (by omega)) ?_)
  have eD : rat χ D0 = .all a (.iff (eqz a x) (.atom (app (free χ) (bound 0)))) := by
    show RF.all a (.iff (rapply (under (openA (free χ))) (lift1 (eqz a x))) (.atom (app (free χ) (bound 0)))) = _
    rw [open_lift1]
  let ι : RF := .ex a (.conj (isThe a φ) (.atom (app (free χ) (bound 0))))
  have ed : rat χ (elim d) = .iff ι (.atom (app (free χ) (free x))) := by
    show rapply (openA (free χ)) (elim d) = _
    rw [← elim_apply d]
    show RF.iff (.ex a (.conj (isThe a (rapply (under (openA (free χ))) (lift1 φ))) (.atom (app (free χ) (bound 0))))) (.atom (app (free χ) (free x))) = _
    rw [open_lift1]
  have aχ : QTyped Predicative G (rpush a rnil) (.atom (app (free χ) (bound 0))) := ⟨_, .ap (.var hχ) (.idx rfl)⟩
  have tE : QTyped Predicative G (rpush a rnil) (.iff (eqz a x) (.atom (app (free χ) (bound 0)))) := by typ
  rw [eD]
  have oD : OK G (.all a (.iff (eqz a x) (.atom (app (free χ) (bound 0))))) := ⟨pa, tE⟩
  have tι : QTyped Predicative G (rpush a rnil) (.conj (isThe a φ) (.atom (app (free χ) (bound 0)))) := by typ
  have oι : OK G ι := ⟨pa, tι⟩
  have ox : OK G (.atom (app (free χ) (free x))) := ⟨_, .ap (.var hχ) (.var hx)⟩
  have oxx : OK G (ident' a x x) := by typ
  -- (2): under χ!z .≡_z. z = b, what is true of (ιx)(φx) by χ is identical with b
  have two : Pr G Ax (.imp ι (.imp (.all a (.iff (eqz a x) (.atom (app (free χ) (bound 0))))) (elim (dEq a φ x)))) := by
    obtain ⟨c, k1, hc⟩ := rich _ (predicative_wf _ pa) (top (.imp (.all a (.iff (eqz a x) (.atom (app (free χ) (bound 0))))) (elim (dEq a φ x))) + top (.conj (isThe a φ) (.atom (app (free χ) (bound 0)))))
    refine BT.ex_elim (u := .conj (isThe a φ) (.atom (app (free χ) (bound 0)))) hc pa ⟨oD, oR⟩ tι (top_fresh (by omega)) (top_fresh (by omega)) ?_
    have o1 := qrat_ok hc t; have o2 := qrat_ok hc aχ
    have o3 : OK G (ident' a c x) := by typ
    exact .mp (.exI (u := .conj (isThe a φ) (identT a (bound 0) (free x))) hc tj pa) (.mp (.inst (u := .iff (eqz a x) (.atom (app (free χ) (bound 0)))) hc tE pa)
      (BT.tautL [.all a (.iff (eqz a x) (.atom (app (free χ) (bound 0)))), ident' a c x, rat c (.atom (app (free χ) (bound 0))), rat c (isThe a φ), elim (dEq a φ x)]
        (.i (.i (.v 0) (.e (.v 1) (.v 2))) (.i (.i (.c (.v 3) (.v 1)) (.v 4)) (.i (.c (.v 3) (.v 2)) (.i (.v 0) (.v 4))))) (by oks) oD (by table)))
  have three : Pr G Ax (.imp (.all (P1 a) (elim d)) (.iff ι (.atom (app (free χ) (free x))))) := by rw [← ed]; exact .inst hχ td hP
  -- (3) to (5)
  exact .mp two (.mp three (.mp (q_refl rich pa hx) (.mp (.inst (u := .iff (eqz a x) (.atom (app (free χ) (bound 0)))) hx tE pa)
    (BT.tautL [.all a (.iff (eqz a x) (.atom (app (free χ) (bound 0)))), ident' a x x, .atom (app (free χ) (free x)), .all (P1 a) (elim d), ι, elim (dEq a φ x)]
      (.i (.i (.v 0) (.e (.v 1) (.v 2))) (.i (.v 1) (.i (.i (.v 3) (.e (.v 4) (.v 2))) (.i (.i (.v 4) (.i (.v 0) (.v 5))) (.i (.v 0) (.i (.v 3) (.v 5)))))))
      (by oks) oD (by table)))))
end Routes
end M3

#print axioms M3.open_lift1
#print axioms M3.rat_isThe
#print axioms M3.q_ex_mono
#print axioms M3.q_ex_iff
#print axioms M3.q_refl
#print axioms M3.q_id
#print axioms M3.ok_isN
#print axioms M3.at_isN
#print axioms M3.route_1
#print axioms M3.route_21
#print axioms M3.route_122
#print axioms M3.route_22
#print axioms M3.route_28
#print axioms M3.route_13
#print axioms M3.route_201
#print axioms M3.route_121
#print axioms M3.route_18
#print axioms M3.route_12
#print axioms M3.route_17
