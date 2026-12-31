import Research.M3.Star13Complete
import Research.M3.OrderRaising
/-
CC-057, CC-058 · The exact strength of each proposition of ∗13.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

Sufficiency is shown by derivations in Star13 and Star13Complete. Necessity cannot
be read off one derivation; it is shown here by *reversal*: from the proposition
as an additional hypothesis the principle is derived back, over a stated base.

* ∗13·11, ·171, ·172, ·181, ·182, ·183 each give ∗13·16 back over A0.
* ∗13·12, ·13, ·14, ·191, ·193, ·194, ·195, ·196, ·21, ·22 each give ∗13·101
  back, over A0 or over A0 with ∗13·16; ∗13·192 over A.
* ∗13·101 at order n is the statement that agreement in predicative functions
  implies agreement in functions of order n (`subst_iff_degree`).
`d : RTrace G Ax X` in a hypothesis is a derivation of the proposition X in the
same theory; the conclusion is a derivation in that theory. Nothing is assumed
of Ax unless stated.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a : RTy} (wa : WF a) (hp : Sup G (one a (order a + 1)))
include wa

/-! ## 1. Propositions equivalent to ∗13·16 over A0 -/

section Sym
variable {x y : Nat} (hx : G x = some a) (hy : G y = some a)
include hx hy

include hp in
theorem sym_of_11 (d : RTrace G Ax (.iff (ident' a x y) (agree a x y))) : RTrace G Ax (.imp (ident' a x y) (ident' a y x)) := by
  obtain ⟨f, f1, hf⟩ := hp (x+y+1)
  have n : x ≠ f ∧ y ≠ f := ⟨by omega, by omega⟩
  have oI := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have oJ := identT_ok (G := G) (B := rnil) wa (.var hy) (.var hx)
  have oE : Ok G (agree a x y) := ⟨oI.1, oI.2, oJ.2⟩
  have fx : Ok G (.atom (app (free f) (free x))) := ⟨_, .ap (.var hf) (.var hx)⟩
  have fy : Ok G (.atom (app (free f) (free y))) := ⟨_, .ap (.var hf) (.var hy)⟩
  refine gen_imp (u := .imp (.atom (app (bound 0) (free y))) (.atom (app (bound 0) (free x)))) hf (pred_wf wa) oI oJ.2
    (by simp [mentions, FV, liftT, ren, n]) (by simp [mentions, FV, n]) ?_
  have i : RTrace G Ax (.imp (agree a x y) (.iff (.atom (app (free f) (free x))) (.atom (app (free f) (free y))))) := .inst hf oE.2
  exact .mp i (.mp d (tautL [ident' a x y, agree a x y, .atom (app (free f) (free x)), .atom (app (free f) (free y))]
    (.i (.e (.v 0) (.v 1)) (.i (.i (.v 1) (.e (.v 2) (.v 3))) (.i (.v 0) (.i (.v 3) (.v 2))))) (by oks) oI (by table)))
include hp in
/-- ∗13·171 at x, y, x. -/
theorem sym_of_171 (d : RTrace G Ax (.imp (.conj (ident' a x y) (ident' a x x)) (ident' a y x))) : RTrace G Ax (.imp (ident' a x y) (ident' a y x)) := by
  have o1 := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have o2 := identT_ok (G := G) (B := rnil) wa (.var hy) (.var hx)
  have o3 := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hx)
  exact .mp (star13_15 hp hx) (.mp d (tautL [ident' a x y, ident' a x x, ident' a y x]
    (.i (.i (.c (.v 0) (.v 1)) (.v 2)) (.i (.v 1) (.i (.v 0) (.v 2)))) (by oks) o1 (by table)))
include hp in
/-- ∗13·172 at y, y, x. -/
theorem sym_of_172 (d : RTrace G Ax (.imp (.conj (ident' a y y) (ident' a x y)) (ident' a y x))) : RTrace G Ax (.imp (ident' a x y) (ident' a y x)) := by
  have o1 := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have o2 := identT_ok (G := G) (B := rnil) wa (.var hy) (.var hx)
  have o3 := identT_ok (G := G) (B := rnil) wa (.var hy) (.var hy)
  exact .mp (star13_15 hp hy) (.mp d (tautL [ident' a x y, ident' a y y, ident' a y x]
    (.i (.i (.c (.v 1) (.v 0)) (.v 2)) (.i (.v 1) (.i (.v 0) (.v 2)))) (by oks) o1 (by table)))
include hp in
/-- ∗13·181 at x, y, x. -/
theorem sym_of_181 (d : RTrace G Ax (.imp (.conj (ident' a x y) (.neg (ident' a y x))) (.neg (ident' a x x)))) : RTrace G Ax (.imp (ident' a x y) (ident' a y x)) := by
  have o1 := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have o2 := identT_ok (G := G) (B := rnil) wa (.var hy) (.var hx)
  have o3 := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hx)
  exact .mp (star13_15 hp hx) (.mp d (tautL [ident' a x y, ident' a x x, ident' a y x]
    (.i (.i (.c (.v 0) (.n (.v 2))) (.n (.v 1))) (.i (.v 1) (.i (.v 0) (.v 2)))) (by oks) o1 (by table)))
include hp in
/-- ∗13·182 at x, y, y. -/
theorem sym_of_182 (d : RTrace G Ax (.imp (ident' a x y) (.iff (ident' a y x) (ident' a y y)))) : RTrace G Ax (.imp (ident' a x y) (ident' a y x)) := by
  have o1 := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have o2 := identT_ok (G := G) (B := rnil) wa (.var hy) (.var hx)
  have o3 := identT_ok (G := G) (B := rnil) wa (.var hy) (.var hy)
  exact .mp (star13_15 hp hy) (.mp d (tautL [ident' a x y, ident' a y y, ident' a y x]
    (.i (.i (.v 0) (.e (.v 2) (.v 1))) (.i (.v 1) (.i (.v 0) (.v 2)))) (by oks) o1 (by table)))
include hp in
theorem sym_of_183 (d : RTrace G Ax (.iff (ident' a x y) (same a x y))) : RTrace G Ax (.imp (ident' a x y) (ident' a y x)) := by
  have o1 := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have o2 := identT_ok (G := G) (B := rnil) wa (.var hy) (.var hx)
  have o3 := identT_ok (G := G) (B := rnil) wa (.var hy) (.var hy)
  have o4 := same_typed (G := G) wa hx hy
  exact .mp (star13_15 hp hy) (.mp (same_at wa hx hy hy) (.mp d (tautL [ident' a x y, same a x y, ident' a y x, ident' a y y]
    (.i (.e (.v 0) (.v 1)) (.i (.i (.v 1) (.e (.v 2) (.v 3))) (.i (.v 3) (.i (.v 0) (.v 2))))) (by oks) o1 (by table))))
end Sym

/-! ## 2. Propositions equivalent to ∗13·101 -/

/-- ∗13·101 for a matrix p at the names x, y. -/
abbrev sub101 (a : RTy) (p : RF) (x y : Nat) : RF := .imp (ident' a x y) (.imp (rat x p) (rat y p))
abbrev Sym (G : RCtx) (Ax : RF → Prop) (a : RTy) (x y : Nat) : Prop := RTrace G Ax (.imp (ident' a x y) (ident' a y x))

section Subst
variable {p : RF} (tp : RTyped G (rpush a rnil) p) {x y : Nat} (hx : G x = some a) (hy : G y = some a)
include tp hx hy

theorem subst_of_12 (d : RTrace G Ax (.imp (ident' a x y) (.iff (rat x p) (rat y p)))) : RTrace G Ax (sub101 a p x y) := by
  have oI := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp d (tautL [ident' a x y, rat x p, rat y p] (.i (.i (.v 0) (.e (.v 1) (.v 2))) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) px (by table))
theorem subst_of_13 (d : RTrace G Ax (.imp (.conj (rat x p) (ident' a x y)) (rat y p))) : RTrace G Ax (sub101 a p x y) := by
  have oI := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp d (tautL [ident' a x y, rat x p, rat y p] (.i (.i (.c (.v 1) (.v 0)) (.v 2)) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) px (by table))
theorem subst_of_14 (d : RTrace G Ax (.imp (.conj (rat x p) (.neg (rat y p))) (.neg (ident' a x y)))) : RTrace G Ax (sub101 a p x y) := by
  have oI := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp d (tautL [ident' a x y, rat x p, rat y p] (.i (.i (.c (.v 1) (.n (.v 2))) (.n (.v 0))) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) px (by table))
theorem subst_of_193 (d : RTrace G Ax (.iff (.conj (rat x p) (ident' a x y)) (.conj (rat y p) (ident' a x y)))) : RTrace G Ax (sub101 a p x y) := by
  have oI := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp d (tautL [ident' a x y, rat x p, rat y p] (.i (.e (.c (.v 1) (.v 0)) (.c (.v 2) (.v 0))) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) px (by table))
theorem subst_of_194 (d : RTrace G Ax (.iff (.conj (rat x p) (ident' a x y)) (.conj (.conj (rat x p) (rat y p)) (ident' a x y)))) : RTrace G Ax (sub101 a p x y) := by
  have oI := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp d (tautL [ident' a x y, rat x p, rat y p] (.i (.e (.c (.v 1) (.v 0)) (.c (.c (.v 1) (.v 2)) (.v 0))) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) px (by table))
/-- ∗13·191 at x, with ∗13·16. -/
theorem subst_of_191 (s : Sym G Ax a x y) (d : RTrace G Ax (.iff (.all a (.imp (identT a (bound 0) (free x)) p)) (rat x p))) : RTrace G Ax (sub101 a p x y) := by
  have oI := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have oJ := identT_ok (G := G) (B := rnil) wa (.var hy) (.var hx)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  have tb : RTyped G (rpush a rnil) (.imp (identT a (bound 0) (free x)) p) := ⟨identT_ok wa (.idx rfl) (.var hx), tp⟩
  have oL : Ok G (.all a (.imp (identT a (bound 0) (free x)) p)) := ⟨wa, tb⟩
  have i : RTrace G Ax (.imp (.all a (.imp (identT a (bound 0) (free x)) p)) (.imp (ident' a y x) (rat y p))) := .inst hy tb
  exact .mp s (.mp i (.mp d (tautL [.all a (.imp (identT a (bound 0) (free x)) p), rat x p, ident' a y x, rat y p, ident' a x y]
    (.i (.e (.v 0) (.v 1)) (.i (.i (.v 0) (.i (.v 2) (.v 3))) (.i (.i (.v 4) (.v 2)) (.i (.v 4) (.i (.v 1) (.v 3)))))) (by oks) px (by table))))
/-- ∗13·195 at y; over A0. -/
theorem subst_of_195 (d : RTrace G Ax (.iff (.ex a (.conj (identT a (bound 0) (free y)) p)) (rat y p))) : RTrace G Ax (sub101 a p x y) := by
  have oI := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  have tb : RTyped G (rpush a rnil) (.conj (identT a (bound 0) (free y)) p) := ⟨identT_ok wa (.idx rfl) (.var hy), tp⟩
  have oL : Ok G (.ex a (.conj (identT a (bound 0) (free y)) p)) := ⟨wa, tb⟩
  have i : RTrace G Ax (.imp (.conj (ident' a x y) (rat x p)) (.ex a (.conj (identT a (bound 0) (free y)) p))) := .exI hx tb
  exact .mp i (.mp d (tautL [.ex a (.conj (identT a (bound 0) (free y)) p), rat y p, ident' a x y, rat x p]
    (.i (.e (.v 0) (.v 1)) (.i (.i (.c (.v 2) (.v 3)) (.v 0)) (.i (.v 2) (.i (.v 3) (.v 1))))) (by oks) px (by table)))
/-- ∗13·196 at y; over A0. -/
theorem subst_of_196 (d : RTrace G Ax (.iff (.neg (rat y p)) (.all a (.imp p (.neg (identT a (bound 0) (free y))))))) : RTrace G Ax (sub101 a p x y) := by
  have oI := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  have tb : RTyped G (rpush a rnil) (.imp p (.neg (identT a (bound 0) (free y)))) := ⟨tp, identT_ok wa (.idx rfl) (.var hy)⟩
  have oL : Ok G (.all a (.imp p (.neg (identT a (bound 0) (free y))))) := ⟨wa, tb⟩
  have i : RTrace G Ax (.imp (.all a (.imp p (.neg (identT a (bound 0) (free y))))) (.imp (rat x p) (.neg (ident' a x y)))) := .inst hx tb
  exact .mp i (.mp d (tautL [.all a (.imp p (.neg (identT a (bound 0) (free y)))), rat y p, ident' a x y, rat x p]
    (.i (.e (.n (.v 1)) (.v 0)) (.i (.i (.v 0) (.i (.v 3) (.n (.v 2)))) (.i (.v 2) (.i (.v 3) (.v 1))))) (by oks) px (by table)))
/-- ∗13·192 at y; ∗13·183 supplies the premise, so over A. -/
theorem subst_of_192 (h183 : RTrace G Ax (.iff (ident' a y x) (same a y x))) (s : Sym G Ax a x y)
    (d : RTrace G Ax (.iff (.ex a (body192 a y p)) (rat y p))) : RTrace G Ax (sub101 a p x y) := by
  have oI := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have oJ := identT_ok (G := G) (B := rnil) wa (.var hy) (.var hx)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  have oS := same_typed (G := G) wa hy hx
  have tb := body192_typed (G := G) wa hy tp
  have oL : Ok G (.ex a (body192 a y p)) := ⟨wa, tb⟩
  have i : RTrace G Ax (.imp (.conj (same a y x) (rat x p)) (.ex a (body192 a y p))) := .exI hx tb
  exact .mp s (.mp h183 (.mp i (.mp d (tautL [.ex a (body192 a y p), rat y p, same a y x, rat x p, ident' a y x, ident' a x y]
    (.i (.e (.v 0) (.v 1)) (.i (.i (.c (.v 2) (.v 3)) (.v 0)) (.i (.e (.v 4) (.v 2)) (.i (.i (.v 5) (.v 4)) (.i (.v 5) (.i (.v 3) (.v 1)))))))
    (by oks) px (by table)))))
end Subst

section Pair
variable {b : RTy} (wb : WF b) (hb : Sup G (one b (order b + 1))) {f n x y v : Nat} (hf : G f = some (one a n)) (hx : G x = some a) (hy : G y = some a) (hv : G v = some b)
include wb hf hx hy hv
omit wa wb hx hy hv in
theorem idle_typed : RTyped G (rpush b (rpush a rnil)) (.atom (app (free f) (bound 1))) := ⟨n, .ap (.var hf) (.idx rfl)⟩
include hb in
/-- ∗13·21 for φ(z,w) = fz, with ∗13·16. -/
theorem subst_of_21 (s : Sym G Ax a x y)
    (d : RTrace G Ax (.iff (.all a (.all b (.imp (at2 a b x v) (.atom (app (free f) (bound 1)))))) (.atom (app (free f) (free x))))) :
    RTrace G Ax (.imp (ident' a x y) (.imp (.atom (app (free f) (free x))) (.atom (app (free f) (free y))))) := by
  let p : RF := .atom (app (free f) (bound 1))
  have oI := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have oJ := identT_ok (G := G) (B := rnil) wa (.var hy) (.var hx)
  have ov := identT_ok (G := G) (B := rnil) wb (.var hv) (.var hv)
  have fx : Ok G (.atom (app (free f) (free x))) := ⟨_, .ap (.var hf) (.var hx)⟩
  have fy : Ok G (.atom (app (free f) (free y))) := ⟨_, .ap (.var hf) (.var hy)⟩
  have tb : RTyped G (rpush b (rpush a rnil)) (.imp (at2 a b x v) p) := ⟨at2_typed wa wb hx hv, idle_typed hf⟩
  have oL : Ok G (.all a (.all b (.imp (at2 a b x v) p))) := ⟨wa, wb, tb⟩
  have ts := slot_typed tb hy
  have oM : Ok G (rat y (.all b (.imp (at2 a b x v) p))) := ⟨wb, ts⟩
  have i1 : RTrace G Ax (.imp (.all a (.all b (.imp (at2 a b x v) p))) (rat y (.all b (.imp (at2 a b x v) p)))) := .inst hy ⟨wb, tb⟩
  have i2 : RTrace G Ax (.imp (rat y (.all b (.imp (at2 a b x v) p))) (.imp (.conj (ident' a y x) (ident' b v v)) (.atom (app (free f) (free y))))) := .inst hv ts
  exact .mp (star13_15 hb hv) (.mp s (.mp i2 (.mp i1 (.mp d (tautL [.all a (.all b (.imp (at2 a b x v) p)), rat y (.all b (.imp (at2 a b x v) p)),
    ident' a y x, ident' b v v, ident' a x y, .atom (app (free f) (free x)), .atom (app (free f) (free y))]
    (.i (.e (.v 0) (.v 5)) (.i (.i (.v 0) (.v 1)) (.i (.i (.v 1) (.i (.c (.v 2) (.v 3)) (.v 6))) (.i (.i (.v 4) (.v 2)) (.i (.v 3) (.i (.v 4) (.i (.v 5) (.v 6))))))))
    (by oks) fx (by table))))))
include hb in
/-- ∗13·22 at y for φ(z,w) = fz; over A0. -/
theorem subst_of_22
    (d : RTrace G Ax (.iff (.ex a (.ex b (.conj (at2 a b y v) (.atom (app (free f) (bound 1)))))) (.atom (app (free f) (free y))))) :
    RTrace G Ax (.imp (ident' a x y) (.imp (.atom (app (free f) (free x))) (.atom (app (free f) (free y))))) := by
  let p : RF := .atom (app (free f) (bound 1))
  have oI := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have ov := identT_ok (G := G) (B := rnil) wb (.var hv) (.var hv)
  have fx : Ok G (.atom (app (free f) (free x))) := ⟨_, .ap (.var hf) (.var hx)⟩
  have fy : Ok G (.atom (app (free f) (free y))) := ⟨_, .ap (.var hf) (.var hy)⟩
  have tb : RTyped G (rpush b (rpush a rnil)) (.conj (at2 a b y v) p) := ⟨at2_typed wa wb hy hv, idle_typed hf⟩
  have oL : Ok G (.ex a (.ex b (.conj (at2 a b y v) p))) := ⟨wa, wb, tb⟩
  have ts := slot_typed tb hx
  have oM : Ok G (rat x (.ex b (.conj (at2 a b y v) p))) := ⟨wb, ts⟩
  have i1 : RTrace G Ax (.imp (rat x (.ex b (.conj (at2 a b y v) p))) (.ex a (.ex b (.conj (at2 a b y v) p)))) := .exI hx ⟨wb, tb⟩
  have i2 : RTrace G Ax (.imp (.conj (.conj (ident' a x y) (ident' b v v)) (.atom (app (free f) (free x)))) (rat x (.ex b (.conj (at2 a b y v) p)))) := .exI hv ts
  exact .mp (star13_15 hb hv) (.mp i2 (.mp i1 (.mp d (tautL [.ex a (.ex b (.conj (at2 a b y v) p)), rat x (.ex b (.conj (at2 a b y v) p)),
    ident' b v v, ident' a x y, .atom (app (free f) (free x)), .atom (app (free f) (free y))]
    (.i (.e (.v 0) (.v 5)) (.i (.i (.v 1) (.v 0)) (.i (.i (.c (.c (.v 3) (.v 2)) (.v 4)) (.v 1)) (.i (.v 2) (.i (.v 3) (.i (.v 4) (.v 5)))))))
    (by oks) fx (by table)))))
end Pair

/-! ## 3. ∗13·101 as a principle of its own -/

omit wa in
/-- **CC-058.** Over A0, ∗13·101 for functions of order n is the same as: agreement
    in predicative functions implies agreement in functions of order n. This is
    the least that a theory must add to prove it, and it creates no function. -/
theorem subst_iff_degree {n x y : Nat} (wn : WF (one a n)) (sn : Sup G (one a n)) (hx : G x = some a) (hy : G y = some a) :
    (∀ f, G f = some (one a n) → RTrace G Ax (sub101 a (.atom (app (free f) (bound 0))) x y)) ↔ RTrace G Ax (.imp (ident' a x y) (identD a n x y)) := by
  have wa : WF a := wn.1.1
  have oI := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hy)
  have oN := identD_ok (G := G) wn hx hy
  constructor
  · intro d
    obtain ⟨f, f1, hf⟩ := sn (x + y + 1)
    have n1 : x ≠ f ∧ y ≠ f := ⟨by omega, by omega⟩
    exact gen_imp (u := .imp (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y)))) hf wn oI oN.2
      (by simp [mentions, FV, liftT, ren, n1]) (by simp [mentions, FV, n1]) (d f hf)
  · intro d f hf
    have fx : Ok G (.atom (app (free f) (free x))) := ⟨_, .ap (.var hf) (.var hx)⟩
    have fy : Ok G (.atom (app (free f) (free y))) := ⟨_, .ap (.var hf) (.var hy)⟩
    have i : RTrace G Ax (.imp (identD a n x y) (.imp (.atom (app (free f) (free x))) (.atom (app (free f) (free y))))) := .inst hf oN.2
    exact imp_trans d i oI oN ⟨fx, fy⟩

omit wa in
/-- Up to the predicative order nothing need be added to A. -/
theorem subst_low (hG : WFC G) {n x y f : Nat} (le : n ≤ order a + 1) (sn : Sup G (one a n)) (hp : Sup G (one a (order a + 1)))
    (hx : G x = some a) (hy : G y = some a) (hf : G f = some (one a n)) : RTrace G (ThA G) (sub101 a (.atom (app (free f) (bound 0))) x y) :=
  (subst_iff_degree (hG _ _ hf) sn hx hy).mpr (degree_down hG (hG _ _ hf) le sn hp hx hy) f hf

omit wa in
/-- **The three theories in line**: A proves less than A with ∗13·101, which
    proves less than B; B proves ∗13·101. -/
theorem substitution_strictly_between {x y z n : Nat} (hx : G x = some .ind) (hy : G y = some .ind) (hz : G z = some (one .ind n)) (hn : 2 ≤ n) (ne : x ≠ y)
    (rich : Rich G) :
    ¬ RTrace G (ThA G) (sub101 .ind (.atom (app (free z) (bound 0))) x y) ∧
    (∀ u, Subst13 G u → RTrace G (ThB G) u) ∧
    ¬ RTrace G (Or' (ThA G) (Subst13 G)) (pm121 .ind z) ∧ RTrace G (ThB G) (pm121 .ind z) :=
  ⟨star13_101_needs_reducibility hx hy hz hn ne, fun _ h => by cases h with | mk wa hx hy hz => exact star13_101 wa (rich _ (pred_wf wa)) hx hy hz,
    star13_101_not_reducibility hz hn, .ax (.inr (.inl ⟨rfl, .mk hz⟩))⟩

/-! ## 4. What the two classes amount to for A0 and A -/

omit wa in
/-- None of the propositions of the first class is provable in A0. -/
theorem first_class_not_A0 {x y : Nat} (hp : Sup G (one .ind 1)) (hx : G x = some .ind) (hy : G y = some .ind) (ne : x ≠ y) :
    ¬ RTrace G None' (.iff (ident' .ind x y) (agree .ind x y)) ∧
    ¬ RTrace G None' (.imp (.conj (ident' .ind x y) (ident' .ind x x)) (ident' .ind y x)) ∧
    ¬ RTrace G None' (.imp (.conj (ident' .ind y y) (ident' .ind x y)) (ident' .ind y x)) ∧
    ¬ RTrace G None' (.imp (.conj (ident' .ind x y) (.neg (ident' .ind y x))) (.neg (ident' .ind x x))) ∧
    ¬ RTrace G None' (.imp (ident' .ind x y) (.iff (ident' .ind y x) (ident' .ind y y))) ∧
    ¬ RTrace G None' (.iff (ident' .ind x y) (same .ind x y)) :=
  have no := star13_16_needs_comprehension (G := G) hx hy ne
  have wi : WF .ind := trivial
  ⟨fun d => no (sym_of_11 wi hp hx hy d), fun d => no (sym_of_171 wi hp hx hy d), fun d => no (sym_of_172 wi hp hx hy d),
    fun d => no (sym_of_181 wi hp hx hy d), fun d => no (sym_of_182 wi hp hx hy d), fun d => no (sym_of_183 wi hp hx hy d)⟩

omit wa in
/-- The three propositions of CC-056, at a function of order n ≥ 2, are not
    provable in A. -/
theorem new_three_not_A {x y f v n : Nat} (rich : Rich G) (hx : G x = some .ind) (hy : G y = some .ind) (hv : G v = some .ind)
    (hf : G f = some (one .ind n)) (hn : 2 ≤ n) (ne : x ≠ y) :
    ¬ RTrace G (ThA G) (.iff (.ex .ind (body192 .ind y (.atom (app (free f) (bound 0))))) (.atom (app (free f) (free y)))) ∧
    ¬ RTrace G (ThA G) (.iff (.all .ind (.all .ind (.imp (at2 .ind .ind x v) (.atom (app (free f) (bound 1)))))) (.atom (app (free f) (free x)))) ∧
    ¬ RTrace G (ThA G) (.iff (.ex .ind (.ex .ind (.conj (at2 .ind .ind y v) (.atom (app (free f) (bound 1)))))) (.atom (app (free f) (free y)))) := by
  have no := star13_101_needs_reducibility (G := G) hx hy hf hn ne
  have wi : WF .ind := trivial
  have hp : Sup G (one .ind (order .ind + 1)) := rich _ (pred_wf wi)
  have s := star13_16 wi hp hx hy
  exact ⟨fun d => no (subst_of_192 wi (p := .atom (app (free f) (bound 0))) ⟨n, .ap (.var hf) (.idx rfl)⟩ hx hy (star13_183 wi hp (rich _ wi) hy hx) s d),
    fun d => no (subst_of_21 wi wi hp hf hx hy hv s d), fun d => no (subst_of_22 wi wi hp hf hx hy hv d)⟩

end M3

#print axioms M3.sym_of_11
#print axioms M3.sym_of_171
#print axioms M3.sym_of_172
#print axioms M3.sym_of_181
#print axioms M3.sym_of_182
#print axioms M3.sym_of_183
#print axioms M3.subst_of_12
#print axioms M3.subst_of_13
#print axioms M3.subst_of_14
#print axioms M3.subst_of_193
#print axioms M3.subst_of_194
#print axioms M3.subst_of_191
#print axioms M3.subst_of_195
#print axioms M3.subst_of_196
#print axioms M3.subst_of_192
#print axioms M3.idle_typed
#print axioms M3.subst_of_21
#print axioms M3.subst_of_22
#print axioms M3.subst_iff_degree
#print axioms M3.subst_low
#print axioms M3.substitution_strictly_between
#print axioms M3.first_class_not_A0
#print axioms M3.new_three_not_A
