import Research.M3.Star13Strength
/-
CC-057, CC-058 · ∗13·101 is enough for the second class of ∗13.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

`Star13Strength` derives ∗13·101 back from each proposition of the second class.
The converse is not read off the proofs in `Star13` and `Star13Complete`: they
start from a coextensive predicative function (`Rep`), which ∗12·1 supplies and
∗13·101 does not. Here the same proofs are given with ∗13·101 itself as premise
(`Subs`), so that with the reversals the two are equivalent.

* `subs_any`        A with ∗13·101 at function variables gives it at every matrix.
* `second_class`    A with ∗13·101 proves ∗13·12, ·13, ·14, ·191, ·192, ·193,
                    ·194, ·195, ·196, ·21 and ·22 at every matrix. It does not
                    prove ∗12·1 (`star13_101_not_reducibility`).
* `star13_11_sym` … `star13_183_sym`
                    The first class from ∗13·16 alone, over A0.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}

/-- ∗13·101 at the matrix p, for all names. -/
abbrev Subs (G : RCtx) (Ax : RF → Prop) (a : RTy) (p : RF) : Prop :=
  ∀ {x y : Nat}, G x = some a → G y = some a → RTrace G Ax (sub101 a p x y)

/-! ## 1. One variable -/

section One
variable (wa : WF a)
include wa
theorem star13_12_sub (hp : Sup G (one a (order a + 1))) (up : ∀ w, ThA G w → Ax w) {p : RF} (tp : RTyped G (rpush a rnil) p)
    (r : Subs G Ax a p) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G Ax (.imp (ident' a x y) (.iff (rat x p) (rat y p))) := by
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have oJ : Ok G (ident' a y x) := identT_ok wa (.var hy) (.var hx)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp ((star13_16 wa hp hx hy).mono up) (.mp (r hy hx) (.mp (r hx hy)
    (tautL [ident' a x y, ident' a y x, rat x p, rat y p] (.i (.i (.v 0) (.i (.v 2) (.v 3))) (.i (.i (.v 1) (.i (.v 3) (.v 2)))
      (.i (.i (.v 0) (.v 1)) (.i (.v 0) (.e (.v 2) (.v 3)))))) (by oks) px (by table))))
theorem star13_13_sub {p : RF} (tp : RTyped G (rpush a rnil) p) (r : Subs G Ax a p) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G Ax (.imp (.conj (rat x p) (ident' a x y)) (rat y p)) := by
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp (r hx hy) (tautL [ident' a x y, rat x p, rat y p]
    (.i (.i (.v 0) (.i (.v 1) (.v 2))) (.i (.c (.v 1) (.v 0)) (.v 2))) (by oks) px (by table))
theorem star13_14_sub {p : RF} (tp : RTyped G (rpush a rnil) p) (r : Subs G Ax a p) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G Ax (.imp (.conj (rat x p) (.neg (rat y p))) (.neg (ident' a x y))) := by
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp (r hx hy) (tautL [ident' a x y, rat x p, rat y p]
    (.i (.i (.v 0) (.i (.v 1) (.v 2))) (.i (.c (.v 1) (.n (.v 2))) (.n (.v 0)))) (by oks) px (by table))
theorem star13_191_sub (hp : Sup G (one a (order a + 1))) (up : ∀ w, ThA G w → Ax w) (sa : Sup G a) {p : RF}
    (tp : RTyped G (rpush a rnil) p) (r : Subs G Ax a p) {x : Nat} (hx : G x = some a) :
    RTrace G Ax (.iff (.all a (.imp (identT a (bound 0) (free x)) p)) (rat x p)) := by
  obtain ⟨y, y1, hy⟩ := sa (x + top p + 1)
  have ne : x ≠ y := by omega
  have yp : ¬ mentions y p := top_fresh (by omega)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  have tb : RTyped G (rpush a rnil) (.imp (identT a (bound 0) (free x)) p) := ⟨identT_ok wa (.idx rfl) (.var hx), tp⟩
  have oL : Ok G (.all a (.imp (identT a (bound 0) (free x)) p)) := ⟨wa, tb⟩
  have oxx : Ok G (ident' a x x) := identT_ok wa (.var hx) (.var hx)
  have oyx : Ok G (ident' a y x) := identT_ok wa (.var hy) (.var hx)
  have oxy : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  refine iff_mk oL px ?_ ?_
  · have i : RTrace G Ax (.imp (.all a (.imp (identT a (bound 0) (free x)) p)) (.imp (ident' a x x) (rat x p))) := .inst hx tb
    exact .mp (star13_15 hp hx) (.mp i (tautL [.all a (.imp (identT a (bound 0) (free x)) p), ident' a x x, rat x p]
      (.i (.i (.v 0) (.i (.v 1) (.v 2))) (.i (.v 1) (.i (.v 0) (.v 2)))) (by oks) px (by table)))
  · refine gen_imp hy wa px tb (rat_fresh ne yp) (by simp [mentions, FV, liftT, ren, ne, yp]) ?_
    show RTrace G Ax (.imp (rat x p) (.imp (ident' a y x) (rat y p)))
    exact .mp ((star13_16 wa hp hy hx).mono up) (.mp (r hx hy)
      (tautL [ident' a x y, ident' a y x, rat x p, rat y p] (.i (.i (.v 0) (.i (.v 2) (.v 3))) (.i (.i (.v 1) (.v 0))
        (.i (.v 2) (.i (.v 1) (.v 3))))) (by oks) px (by table)))
theorem star13_195_sub (hp : Sup G (one a (order a + 1))) (sa : Sup G a) {p : RF} (tp : RTyped G (rpush a rnil) p) (r : Subs G Ax a p) {x : Nat} (hx : G x = some a) :
    RTrace G Ax (.iff (.ex a (.conj (identT a (bound 0) (free x)) p)) (rat x p)) := by
  obtain ⟨y, y1, hy⟩ := sa (x + top p + 1)
  have ne : x ≠ y := by omega
  have yp : ¬ mentions y p := top_fresh (by omega)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  have tb : RTyped G (rpush a rnil) (.conj (identT a (bound 0) (free x)) p) := ⟨identT_ok wa (.idx rfl) (.var hx), tp⟩
  have oL : Ok G (.ex a (.conj (identT a (bound 0) (free x)) p)) := ⟨wa, tb⟩
  have oxx : Ok G (ident' a x x) := identT_ok wa (.var hx) (.var hx)
  have oyx : Ok G (ident' a y x) := identT_ok wa (.var hy) (.var hx)
  refine iff_mk oL px ?_ ?_
  · refine ex_elim hy wa px tb (rat_fresh ne yp) (by simp [mentions, FV, liftT, ren, ne, yp]) ?_
    show RTrace G Ax (.imp (.conj (ident' a y x) (rat y p)) (rat x p))
    exact .mp (r hy hx) (tautL [ident' a y x, rat y p, rat x p]
      (.i (.i (.v 0) (.i (.v 1) (.v 2))) (.i (.c (.v 0) (.v 1)) (.v 2))) (by oks) px (by table))
  · have i : RTrace G Ax (.imp (.conj (ident' a x x) (rat x p)) (.ex a (.conj (identT a (bound 0) (free x)) p))) := .exI hx tb
    exact .mp (star13_15 hp hx) (.mp i (tautL [ident' a x x, rat x p, .ex a (.conj (identT a (bound 0) (free x)) p)]
      (.i (.i (.c (.v 0) (.v 1)) (.v 2)) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) px (by table)))
theorem star13_193_sub (hp : Sup G (one a (order a + 1))) (up : ∀ w, ThA G w → Ax w) {p : RF} (tp : RTyped G (rpush a rnil) p) (r : Subs G Ax a p) {x y : Nat}
    (hx : G x = some a) (hy : G y = some a) :
    RTrace G Ax (.iff (.conj (rat x p) (ident' a x y)) (.conj (rat y p) (ident' a x y))) := by
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp (star13_12_sub wa hp up tp r hx hy) (tautL [ident' a x y, rat x p, rat y p]
    (.i (.i (.v 0) (.e (.v 1) (.v 2))) (.e (.c (.v 1) (.v 0)) (.c (.v 2) (.v 0)))) (by oks) px (by table))
theorem star13_194_sub {p : RF} (tp : RTyped G (rpush a rnil) p) (r : Subs G Ax a p) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G Ax (.iff (.conj (rat x p) (ident' a x y)) (.conj (.conj (rat x p) (rat y p)) (ident' a x y))) := by
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp (r hx hy) (tautL [ident' a x y, rat x p, rat y p]
    (.i (.i (.v 0) (.i (.v 1) (.v 2))) (.e (.c (.v 1) (.v 0)) (.c (.c (.v 1) (.v 2)) (.v 0)))) (by oks) px (by table))
theorem star13_196_sub (hp : Sup G (one a (order a + 1))) (sa : Sup G a) {p : RF} (tp : RTyped G (rpush a rnil) p) (r : Subs G Ax a p) {x : Nat} (hx : G x = some a) :
    RTrace G Ax (.iff (.neg (rat x p)) (.all a (.imp p (.neg (identT a (bound 0) (free x)))))) := by
  obtain ⟨y, y1, hy⟩ := sa (x + top p + 1)
  have ne : x ≠ y := by omega
  have yp : ¬ mentions y p := top_fresh (by omega)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  have tb : RTyped G (rpush a rnil) (.imp p (.neg (identT a (bound 0) (free x)))) := ⟨tp, identT_ok wa (.idx rfl) (.var hx)⟩
  have oL : Ok G (.all a (.imp p (.neg (identT a (bound 0) (free x))))) := ⟨wa, tb⟩
  have oxx : Ok G (ident' a x x) := identT_ok wa (.var hx) (.var hx)
  have oyx : Ok G (ident' a y x) := identT_ok wa (.var hy) (.var hx)
  have on : Ok G (.neg (rat x p)) := px
  refine iff_mk on oL ?_ ?_
  · refine gen_imp hy wa on tb (rat_fresh ne yp) (by simp [mentions, FV, liftT, ren, ne, yp]) ?_
    show RTrace G Ax (.imp (.neg (rat x p)) (.imp (rat y p) (.neg (ident' a y x))))
    exact .mp (r hy hx) (tautL [ident' a y x, rat y p, rat x p]
      (.i (.i (.v 0) (.i (.v 1) (.v 2))) (.i (.n (.v 2)) (.i (.v 1) (.n (.v 0))))) (by oks) px (by table))
  · have i : RTrace G Ax (.imp (.all a (.imp p (.neg (identT a (bound 0) (free x))))) (.imp (rat x p) (.neg (ident' a x x)))) := .inst hx tb
    exact .mp (star13_15 hp hx) (.mp i (tautL [ident' a x x, rat x p, .all a (.imp p (.neg (identT a (bound 0) (free x))))]
      (.i (.i (.v 2) (.i (.v 1) (.n (.v 0)))) (.i (.v 0) (.i (.v 2) (.n (.v 1))))) (by oks) px (by table)))
theorem star13_192_sub (hp : Sup G (one a (order a + 1))) (sa : Sup G a) {p : RF} {c : Nat} (hc : G c = some a) (tp : RTyped G (rpush a rnil) p) (r : Subs G Ax a p) : RTrace G Ax (.iff (.ex a (body192 a c p)) (rat c p)) := by
  refine star13_192_close wa hc sa tp fun d hd => ?_
  have oS := same_typed wa hc hd
  have pc := rat_ok hc tp; have pd := rat_ok hd tp
  have odd := identT_ok (G := G) (B := rnil) wa (.var hd) (.var hd)
  have odc := identT_ok (G := G) (B := rnil) wa (.var hd) (.var hc)
  exact .mp (star13_13_sub wa tp r hd hc) (.mp (star13_15 hp hd) (.mp (same_at wa hc hd hd)
    (tautL [same a c d, ident' a d d, ident' a d c, rat c p, rat d p]
      (.i (.i (.v 0) (.e (.v 2) (.v 1))) (.i (.v 1) (.i (.i (.c (.v 4) (.v 2)) (.v 3)) (.i (.c (.v 0) (.v 4)) (.v 3))))) (by oks) oS (by table))))
end One

/-! ## 2. Two variables -/

section Two
variable (wa : WF a) (wb : WF b) {x y : Nat} (hx : G x = some a) (hy : G y = some b) {p : RF}
include wa wb hx hy
theorem substitution2_sub (tp : RTyped G (rpush b (rpush a rnil)) p)
    {z w : Nat} (hz : G z = some a) (hw : G w = some b) (r1 : Subs G Ax a (rat y p)) (r2 : Subs G Ax b (rapply (under (openA (free z))) p)) :
    RTrace G Ax (.imp (.conj (ident' a x z) (ident' b y w)) (.imp (rat2 x y p) (rat2 z w p))) := by
  have o1 := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hz)
  have o2 := identT_ok (G := G) (B := rnil) wb (.var hy) (.var hw)
  have q1 := rat_ok hx (col_typed tp hy)
  have q2 := rat_ok hz (col_typed tp hy)
  have q3 := rat_ok hw (slot_typed tp hz)
  have s1 : RTrace G Ax (.imp (ident' a x z) (.imp (rat x (rat y p)) (rat z (rat y p)))) := r1 hx hz
  have s2 := r2 hy hw
  rw [open_swap] at q1 q2
  rw [open_swap, open_swap] at s1
  exact .mp s2 (.mp s1 (tautL [ident' a x z, ident' b y w, rat2 x y p, rat2 z y p, rat2 z w p]
    (.i (.i (.v 0) (.i (.v 2) (.v 3))) (.i (.i (.v 1) (.i (.v 3) (.v 4))) (.i (.c (.v 0) (.v 1)) (.i (.v 2) (.v 4))))) (by oks) o1 (by table)))
theorem star13_21_sub (ha : Sup G (one a (order a + 1))) (hb : Sup G (one b (order b + 1))) (sa : Sup G a) (sb : Sup G b)
    (up : ∀ w, ThA G w → Ax w) (tp : RTyped G (rpush b (rpush a rnil)) p) (r1 : Subs G Ax a (rat y p))
    (r2 : ∀ z, G z = some a → Subs G Ax b (rapply (under (openA (free z))) p)) :
    RTrace G Ax (.iff (.all a (.all b (.imp (at2 a b x y) p))) (rat2 x y p)) := by
  obtain ⟨z, z1, hz⟩ := sa (x + y + top p + 1)
  obtain ⟨w, w1, hw⟩ := sb (z + 1)
  have fz : ¬ mentions z p := top_fresh (by omega)
  have fw : ¬ mentions w p := top_fresh (by omega)
  have n1 : x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w := by omega
  have tm := at2_typed (G := G) wa wb hx hy
  have tb : RTyped G (rpush b (rpush a rnil)) (.imp (at2 a b x y) p) := ⟨tm, tp⟩
  have oL : Ok G (.all a (.all b (.imp (at2 a b x y) p))) := ⟨wa, wb, tb⟩
  have oR : Ok G (rat2 x y p) := rat_ok hy (slot_typed tp hx)
  have oZ : Ok G (rat2 z w p) := rat_ok hw (slot_typed tp hz)
  have oxx := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hx)
  have oyy := identT_ok (G := G) (B := rnil) wb (.var hy) (.var hy)
  have ozx := identT_ok (G := G) (B := rnil) wa (.var hz) (.var hx)
  have owy := identT_ok (G := G) (B := rnil) wb (.var hw) (.var hy)
  have oxz := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hz)
  have oyw := identT_ok (G := G) (B := rnil) wb (.var hy) (.var hw)
  refine iff_mk oL oR ?_ ?_
  · have i1 : RTrace G Ax (.imp (.all a (.all b (.imp (at2 a b x y) p))) (rat x (.all b (.imp (at2 a b x y) p)))) := .inst hx ⟨wb, tb⟩
    have ts : RTyped G (rpush b rnil) (rapply (under (openA (free x))) (.imp (at2 a b x y) p)) := slot_typed tb hx
    have oM : Ok G (rat x (.all b (.imp (at2 a b x y) p))) := ⟨wb, ts⟩
    have i2 : RTrace G Ax (.imp (rat x (.all b (.imp (at2 a b x y) p))) (.imp (.conj (ident' a x x) (ident' b y y)) (rat2 x y p))) := .inst hy ts
    exact .mp (star13_15 hb hy) (.mp (star13_15 ha hx) (.mp i2 (.mp i1 (tautL [.all a (.all b (.imp (at2 a b x y) p)),
      rat x (.all b (.imp (at2 a b x y) p)), ident' a x x, ident' b y y, rat2 x y p]
      (.i (.i (.v 0) (.v 1)) (.i (.i (.v 1) (.i (.c (.v 2) (.v 3)) (.v 4))) (.i (.v 2) (.i (.v 3) (.i (.v 0) (.v 4)))))) (by oks) oR (by table)))))
  · refine gen_imp hz wa oR (u := .all b (.imp (at2 a b x y) p)) ⟨wb, tb⟩ (rat2_fresh n1.1 n1.2.1 fz) (by simp [mentions, FV, liftT, ren, n1, fz]) ?_
    refine gen_imp hw wb oR (u := rapply (under (openA (free z))) (.imp (at2 a b x y) p)) (slot_typed tb hz) (rat2_fresh n1.2.2.1 n1.2.2.2.1 fw) ?_ ?_
    · exact mentions_misses (misses_under ⟨fun _ => id, fun i => by cases i with | zero => exact n1.2.2.2.2 | succ _ => exact id⟩)
        (by simp [mentions, FV, liftT, ren, n1, fw])
    show RTrace G Ax (.imp (rat2 x y p) (.imp (.conj (ident' a z x) (ident' b w y)) (rat2 z w p)))
    exact .mp ((star13_16 wb hb hw hy).mono up) (.mp ((star13_16 wa ha hz hx).mono up) (.mp (substitution2_sub wa wb hx hy tp hz hw r1 (r2 z hz))
      (tautL [ident' a x z, ident' b y w, ident' a z x, ident' b w y, rat2 x y p, rat2 z w p]
        (.i (.i (.c (.v 0) (.v 1)) (.i (.v 4) (.v 5))) (.i (.i (.v 2) (.v 0)) (.i (.i (.v 3) (.v 1)) (.i (.v 4) (.i (.c (.v 2) (.v 3)) (.v 5))))))
        (by oks) oR (by table))))
theorem star13_22_sub (ha : Sup G (one a (order a + 1))) (hb : Sup G (one b (order b + 1))) (sa : Sup G a) (sb : Sup G b)
    (tp : RTyped G (rpush b (rpush a rnil)) p) (r1 : ∀ w, G w = some b → Subs G Ax a (rat w p))
    (r2 : Subs G Ax b (rapply (under (openA (free x))) p)) :
    RTrace G Ax (.iff (.ex a (.ex b (.conj (at2 a b x y) p))) (rat2 x y p)) := by
  obtain ⟨z, z1, hz⟩ := sa (x + y + top p + 1)
  obtain ⟨w, w1, hw⟩ := sb (z + 1)
  have fz : ¬ mentions z p := top_fresh (by omega)
  have fw : ¬ mentions w p := top_fresh (by omega)
  have n1 : x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w := by omega
  have tm := at2_typed (G := G) wa wb hx hy
  have tb : RTyped G (rpush b (rpush a rnil)) (.conj (at2 a b x y) p) := ⟨tm, tp⟩
  have oL : Ok G (.ex a (.ex b (.conj (at2 a b x y) p))) := ⟨wa, wb, tb⟩
  have oR : Ok G (rat2 x y p) := rat_ok hy (slot_typed tp hx)
  have oZ : Ok G (rat2 z w p) := rat_ok hw (slot_typed tp hz)
  have oxx := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hx)
  have oyy := identT_ok (G := G) (B := rnil) wb (.var hy) (.var hy)
  have ozx := identT_ok (G := G) (B := rnil) wa (.var hz) (.var hx)
  have owy := identT_ok (G := G) (B := rnil) wb (.var hw) (.var hy)
  refine iff_mk oL oR ?_ ?_
  · refine ex_elim hz wa oR (u := .ex b (.conj (at2 a b x y) p)) ⟨wb, tb⟩ (rat2_fresh n1.1 n1.2.1 fz) (by simp [mentions, FV, liftT, ren, n1, fz]) ?_
    refine ex_elim hw wb oR (u := rapply (under (openA (free z))) (.conj (at2 a b x y) p)) (slot_typed tb hz) (rat2_fresh n1.2.2.1 n1.2.2.2.1 fw) ?_ ?_
    · exact mentions_misses (misses_under ⟨fun _ => id, fun i => by cases i with | zero => exact n1.2.2.2.2 | succ _ => exact id⟩)
        (by simp [mentions, FV, liftT, ren, n1, fw])
    show RTrace G Ax (.imp (.conj (.conj (ident' a z x) (ident' b w y)) (rat2 z w p)) (rat2 x y p))
    exact .mp (substitution2_sub wa wb hz hw tp hx hy (r1 w hw) r2)
      (tautL [ident' a z x, ident' b w y, rat2 z w p, rat2 x y p]
        (.i (.i (.c (.v 0) (.v 1)) (.i (.v 2) (.v 3))) (.i (.c (.c (.v 0) (.v 1)) (.v 2)) (.v 3))) (by oks) oR (by table))
  · have i1 : RTrace G Ax (.imp (rat x (.ex b (.conj (at2 a b x y) p))) (.ex a (.ex b (.conj (at2 a b x y) p)))) := .exI hx ⟨wb, tb⟩
    have ts : RTyped G (rpush b rnil) (rapply (under (openA (free x))) (.conj (at2 a b x y) p)) := slot_typed tb hx
    have oM : Ok G (rat x (.ex b (.conj (at2 a b x y) p))) := ⟨wb, ts⟩
    have i2 : RTrace G Ax (.imp (.conj (.conj (ident' a x x) (ident' b y y)) (rat2 x y p)) (rat x (.ex b (.conj (at2 a b x y) p)))) := .exI hy ts
    exact .mp (star13_15 hb hy) (.mp (star13_15 ha hx) (.mp i2 (.mp i1 (tautL [.ex a (.ex b (.conj (at2 a b x y) p)),
      rat x (.ex b (.conj (at2 a b x y) p)), ident' a x x, ident' b y y, rat2 x y p]
      (.i (.i (.v 1) (.v 0)) (.i (.i (.c (.c (.v 2) (.v 3)) (.v 4)) (.v 1)) (.i (.v 2) (.i (.v 3) (.i (.v 4) (.v 0)))))) (by oks) oR (by table)))))
end Two

/-! ## 3. In A with ∗13·101 -/

abbrev ThS (G : RCtx) : RF → Prop := Or' (ThA G) (Subst13 G)

/-- From function variables to every matrix: name the matrix, by comprehension at
    its own order, and use ∗13·101 at the name. -/
theorem subs_any (rich : Rich G) (wa : WF a) {p : RF} (tp : RTyped G (rpush a rnil) p) : Subs G (ThS G) a p := by
  intro x y hx hy
  let n := max (order a + 1) (ordF G (rpush a rnil) p)
  have wn : WF (one a n) := ⟨⟨wa, trivial⟩, Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.max_le.mpr ⟨Nat.le_refl _, Nat.zero_le _⟩)) (Nat.le_max_left _ _)⟩
  have c : RTrace G (ThS G) (comp a n p) := .ax (.inl (.inl (.inl (.mk ⟨wn, tp, Nat.le_max_right _ _⟩))))
  obtain ⟨f, f1, hf⟩ := rich _ wn (x + y + top p + 1)
  have ne : x ≠ f ∧ y ≠ f := ⟨by omega, by omega⟩
  have fp : ¬ mentions f p := top_fresh (by omega)
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have tf : RTyped G (rpush a rnil) (.atom (app (free f) (bound 0))) := ⟨_, .ap (.var hf) (.idx rfl)⟩
  let A : RF := .all a (.iff p (.atom (app (free f) (bound 0))))
  have oA : Ok G A := ⟨wa, ⟨tp, tf⟩, tf, tp⟩
  have px := rat_ok hx tp; have py := rat_ok hy tp
  have fx : Ok G (.atom (app (free f) (free x))) := ⟨_, .ap (.var hf) (.var hx)⟩
  have fy : Ok G (.atom (app (free f) (free y))) := ⟨_, .ap (.var hf) (.var hy)⟩
  have i1 : RTrace G (ThS G) (.imp A (.iff (rat x p) (.atom (app (free f) (free x))))) := .inst hx oA.2
  have i2 : RTrace G (ThS G) (.imp A (.iff (rat y p) (.atom (app (free f) (free y))))) := .inst hy oA.2
  have s : RTrace G (ThS G) (.imp (ident' a x y) (.imp (.atom (app (free f) (free x))) (.atom (app (free f) (free y))))) := .ax (.inr (.mk wa hx hy hf))
  have k : RTrace G (ThS G) (.imp A (.imp (ident' a x y) (.imp (rat x p) (rat y p)))) :=
    .mp s (.mp i2 (.mp i1 (tautL
      [A, ident' a x y, rat x p, rat y p, .atom (app (free f) (free x)), .atom (app (free f) (free y))]
      (.i (.i (.v 0) (.e (.v 2) (.v 4))) (.i (.i (.v 0) (.e (.v 3) (.v 5))) (.i (.i (.v 1) (.i (.v 4) (.v 5)))
        (.i (.v 0) (.i (.v 1) (.i (.v 2) (.v 3))))))) (by oks) px (by table))))
  exact .mp c (ex_elim hf wn ⟨oI, px, py⟩ (comp_typed wn tp).2
    (by simp [mentions, FV, liftT, ren, ne, rat_fresh ne.1 fp, rat_fresh ne.2 fp])
    (by simp [mentions, FV, mentions_lift, fp]) (by rw [comp_open]; exact k))

/-- **A with ∗13·101 proves the second class**, at every matrix of every order. -/
theorem second_class (rich : Rich G) (wa : WF a) {p : RF} (tp : RTyped G (rpush a rnil) p) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G (ThS G) (.imp (ident' a x y) (.iff (rat x p) (rat y p))) ∧
    RTrace G (ThS G) (.imp (.conj (rat x p) (ident' a x y)) (rat y p)) ∧
    RTrace G (ThS G) (.imp (.conj (rat x p) (.neg (rat y p))) (.neg (ident' a x y))) ∧
    RTrace G (ThS G) (.iff (.all a (.imp (identT a (bound 0) (free x)) p)) (rat x p)) ∧
    RTrace G (ThS G) (.iff (.ex a (body192 a x p)) (rat x p)) ∧
    RTrace G (ThS G) (.iff (.conj (rat x p) (ident' a x y)) (.conj (rat y p) (ident' a x y))) ∧
    RTrace G (ThS G) (.iff (.conj (rat x p) (ident' a x y)) (.conj (.conj (rat x p) (rat y p)) (ident' a x y))) ∧
    RTrace G (ThS G) (.iff (.ex a (.conj (identT a (bound 0) (free x)) p)) (rat x p)) ∧
    RTrace G (ThS G) (.iff (.neg (rat x p)) (.all a (.imp p (.neg (identT a (bound 0) (free x)))))) :=
  have hp := rich _ (pred_wf wa)
  have sa := rich _ wa
  have r : Subs G (ThS G) a p := subs_any rich wa tp
  have up : ∀ w, ThA G w → ThS G w := fun _ => .inl
  ⟨star13_12_sub wa hp up tp r hx hy, star13_13_sub wa tp r hx hy, star13_14_sub wa tp r hx hy, star13_191_sub wa hp up sa tp r hx,
    star13_192_sub wa hp sa hx tp r, star13_193_sub wa hp up tp r hx hy, star13_194_sub wa tp r hx hy, star13_195_sub wa hp sa tp r hx,
    star13_196_sub wa hp sa tp r hx⟩
/-- ∗13·21 and ∗13·22 in the same theory. -/
theorem second_class_two (rich : Rich G) (wa : WF a) (wb : WF b) {p : RF} (tp : RTyped G (rpush b (rpush a rnil)) p) {x y : Nat} (hx : G x = some a) (hy : G y = some b) :
    RTrace G (ThS G) (.iff (.all a (.all b (.imp (at2 a b x y) p))) (rat2 x y p)) ∧
    RTrace G (ThS G) (.iff (.ex a (.ex b (.conj (at2 a b x y) p))) (rat2 x y p)) :=
  have ha := rich _ (pred_wf wa)
  have hb := rich _ (pred_wf wb)
  ⟨star13_21_sub wa wb hx hy ha hb (rich _ wa) (rich _ wb) (fun _ => .inl) tp (subs_any rich wa (col_typed tp hy)) fun _ hz => subs_any rich wb (slot_typed tp hz),
    star13_22_sub wa wb hx hy ha hb (rich _ wa) (rich _ wb) tp (fun _ hw => subs_any rich wa (col_typed tp hw)) (subs_any rich wb (slot_typed tp hx))⟩

/-! ## 4. The first class from ∗13·16 alone -/

/-- ∗13·16 for all names. -/
abbrev Symm (G : RCtx) (Ax : RF → Prop) (a : RTy) : Prop := ∀ {x y : Nat}, G x = some a → G y = some a → RTrace G Ax (.imp (ident' a x y) (ident' a y x))

section First
variable (wa : WF a) (hp : Sup G (one a (order a + 1))) (s : Symm G Ax a)
include wa hp s
theorem star13_11_sym {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G Ax (.iff (ident' a x y) (agree a x y)) := by
  obtain ⟨f, f1, hf⟩ := hp (x+y+1)
  have n : x ≠ f ∧ y ≠ f := ⟨by omega, by omega⟩
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have oJ : Ok G (ident' a y x) := identT_ok wa (.var hy) (.var hx)
  have oE : Ok G (agree a x y) := ⟨oI.1, oI.2, oJ.2⟩
  have fx : Ok G (.atom (app (free f) (free x))) := ⟨_, .ap (.var hf) (.var hx)⟩
  have fy : Ok G (.atom (app (free f) (free y))) := ⟨_, .ap (.var hf) (.var hy)⟩
  refine iff_mk oI oE ?_ ?_
  · refine gen_imp (u := .iff (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y)))) hf (pred_wf wa) oI oE.2
      (by simp [mentions, FV, liftT, ren, n]) (by simp [mentions, FV, n]) ?_
    exact .mp (star13_101_predicative wa hy hx hf) (.mp (star13_101_predicative wa hx hy hf) (.mp (s hx hy)
      (tautL [ident' a x y, ident' a y x, .atom (app (free f) (free x)), .atom (app (free f) (free y))]
        (.i (.i (.v 0) (.v 1)) (.i (.i (.v 0) (.i (.v 2) (.v 3))) (.i (.i (.v 1) (.i (.v 3) (.v 2))) (.i (.v 0) (.e (.v 2) (.v 3))))))
        (by oks) oI (by table))))
  · refine gen_imp (u := .imp (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y)))) hf (pred_wf wa) oE oI.2
      (by simp [mentions, FV, n]) (by simp [mentions, FV, n]) ?_
    have i : RTrace G Ax (.imp (agree a x y) (.iff (.atom (app (free f) (free x))) (.atom (app (free f) (free y))))) := .inst hf oE.2
    exact .mp i (tautL [agree a x y, .atom (app (free f) (free x)), .atom (app (free f) (free y))]
      (.i (.i (.v 0) (.e (.v 1) (.v 2))) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) oE (by table))
theorem star13_171_sym {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) :
    RTrace G Ax (.imp (.conj (ident' a x y) (ident' a x z)) (ident' a y z)) := by
  have o : ∀ {u v}, G u = some a → G v = some a → Ok G (ident' a u v) := fun h k => identT_ok wa (.var h) (.var k)
  have o1 := o hx hy; have o2 := o hx hz; have o3 := o hy hz; have o4 := o hy hx
  exact .mp (s hx hy) (.mp (star13_17 wa hp hy hx hz) (tautL [ident' a x y, ident' a x z, ident' a y z, ident' a y x]
    (.i (.i (.c (.v 3) (.v 1)) (.v 2)) (.i (.i (.v 0) (.v 3)) (.i (.c (.v 0) (.v 1)) (.v 2)))) (by oks) o1 (by table)))
theorem star13_172_sym {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) :
    RTrace G Ax (.imp (.conj (ident' a y x) (ident' a z x)) (ident' a y z)) := by
  have o : ∀ {u v}, G u = some a → G v = some a → Ok G (ident' a u v) := fun h k => identT_ok wa (.var h) (.var k)
  have o1 := o hy hx; have o2 := o hz hx; have o3 := o hy hz; have o4 := o hx hz
  exact .mp (s hz hx) (.mp (star13_17 wa hp hy hx hz) (tautL [ident' a y x, ident' a z x, ident' a y z, ident' a x z]
    (.i (.i (.c (.v 0) (.v 3)) (.v 2)) (.i (.i (.v 1) (.v 3)) (.i (.c (.v 0) (.v 1)) (.v 2)))) (by oks) o1 (by table)))
theorem star13_181_sym {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) :
    RTrace G Ax (.imp (.conj (ident' a x y) (.neg (ident' a y z))) (.neg (ident' a x z))) := by
  have o : ∀ {u v}, G u = some a → G v = some a → Ok G (ident' a u v) := fun h k => identT_ok wa (.var h) (.var k)
  have o1 := o hx hy; have o2 := o hx hz; have o3 := o hy hz
  exact .mp (star13_171_sym wa hp s hx hy hz) (tautL [ident' a x y, ident' a x z, ident' a y z]
    (.i (.i (.c (.v 0) (.v 1)) (.v 2)) (.i (.c (.v 0) (.n (.v 2))) (.n (.v 1)))) (by oks) o1 (by table))
theorem star13_182_sym {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) :
    RTrace G Ax (.imp (ident' a x y) (.iff (ident' a z x) (ident' a z y))) := by
  have o : ∀ {u v}, G u = some a → G v = some a → Ok G (ident' a u v) := fun h k => identT_ok wa (.var h) (.var k)
  have o1 := o hx hy; have o2 := o hz hx; have o3 := o hz hy
  exact .mp (star13_172_sym wa hp s hy hz hx) (.mp (star13_17 wa hp hz hx hy) (tautL [ident' a x y, ident' a z x, ident' a z y]
    (.i (.i (.c (.v 1) (.v 0)) (.v 2)) (.i (.i (.c (.v 2) (.v 0)) (.v 1)) (.i (.v 0) (.e (.v 1) (.v 2))))) (by oks) o1 (by table)))
theorem star13_183_sym (sa : Sup G a) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G Ax (.iff (ident' a x y) (.all a (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free y))))) := by
  obtain ⟨z, z1, hz⟩ := sa (x + y + 1)
  have n : x ≠ z ∧ y ≠ z := ⟨by omega, by omega⟩
  have oxy : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have oxx : Ok G (ident' a x x) := identT_ok wa (.var hx) (.var hx)
  have b1 : RTyped G (rpush a rnil) (identT a (bound 0) (free x)) := identT_ok wa (.idx rfl) (.var hx)
  have b2 : RTyped G (rpush a rnil) (identT a (bound 0) (free y)) := identT_ok wa (.idx rfl) (.var hy)
  have tb : RTyped G (rpush a rnil) (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free y))) := ⟨⟨b1, b2⟩, b2, b1⟩
  have oL : Ok G (.all a (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free y)))) := ⟨wa, tb⟩
  refine iff_mk oxy oL ?_ ?_
  · exact gen_imp hz wa oxy tb (by simp [mentions, FV, liftT, ren, n]) (by simp [mentions, FV, liftT, ren, n]) (star13_182_sym wa hp s hx hy hz)
  · have i : RTrace G Ax (.imp (.all a (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free y))))
      (.iff (ident' a x x) (ident' a x y))) := .inst hx tb
    exact .mp (star13_15 hp hx) (.mp i (tautL [.all a (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free y))),
      ident' a x x, ident' a x y] (.i (.i (.v 0) (.e (.v 1) (.v 2))) (.i (.v 1) (.i (.v 0) (.v 2)))) (by oks) oxx (by table)))
end First

end M3

#print axioms M3.star13_12_sub
#print axioms M3.star13_13_sub
#print axioms M3.star13_14_sub
#print axioms M3.star13_191_sub
#print axioms M3.star13_195_sub
#print axioms M3.star13_193_sub
#print axioms M3.star13_194_sub
#print axioms M3.star13_196_sub
#print axioms M3.star13_192_sub
#print axioms M3.substitution2_sub
#print axioms M3.star13_21_sub
#print axioms M3.star13_22_sub
#print axioms M3.subs_any
#print axioms M3.second_class
#print axioms M3.second_class_two
#print axioms M3.star13_11_sym
#print axioms M3.star13_171_sym
#print axioms M3.star13_172_sym
#print axioms M3.star13_181_sym
#print axioms M3.star13_182_sym
#print axioms M3.star13_183_sym
