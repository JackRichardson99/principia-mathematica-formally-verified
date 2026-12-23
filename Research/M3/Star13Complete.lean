import Research.M3.RestrictedVariables
import Research.M3.ScopeKit
/-
CC-056 · ∗13·192, ∗13·21 and ∗13·22, by PM's own steps and, where these ask for
more than the proposition does, directly.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

p stands for ψ or φ; `Rep` says that a predicative function coextensive with it
is available (by comprehension if p is of the predicative order, else by ∗12·1).

* ∗13·192. PM takes the instance at b, obtains b = c, and applies ∗13·13 to ψc:
  that needs c = b, so ∗13·16 is used without mention (`star13_192_printed`). The
  instance at c gives c = b at once (`star13_192`).
* ∗13·21, ∗13·22. PM applies ∗13·191 and ∗13·195 to (w) : w = y .⊃. φ(z, w) as a
  function of z. Since = quantifies over functions, that expression is of a higher
  order than φ (`printed_step_order`): the printed route needs ∗12·1 even where φ
  is predicative. The direct derivations do not.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}

theorem iff_chain {p q r : RF} (op : Ok G p) (oq : Ok G q) (or' : Ok G r) (d : RTrace G Ax (.iff p q)) (e : RTrace G Ax (.iff q r)) : RTrace G Ax (.iff p r) :=
  .mp e (.mp d (tautL [p, q, r] (.i (.e (.v 0) (.v 1)) (.i (.e (.v 1) (.v 2)) (.e (.v 0) (.v 2)))) (by oks) op (by table)))

/-! ## 1. ∗13·192 -/

/-- x = b .≡ₓ. x = c : ψc, with c the loose variable. -/
abbrev body192 (a : RTy) (b : Nat) (p : RF) : RF :=
  .conj (.all a (.iff (identT a (bound 0) (free b)) (identT a (bound 0) (bound 1)))) p
abbrev same (a : RTy) (b c : Nat) : RF := .all a (.iff (identT a (bound 0) (free b)) (identT a (bound 0) (free c)))

section One
variable (wa : WF a) (hp : Sup G (one a (order a + 1))) (sa : Sup G a) {p : RF} {c : Nat} (hc : G c = some a)
include wa hc

theorem same_typed {d : Nat} (hd : G d = some a) : Ok G (same a c d) :=
  have i1 : RTyped G (rpush a rnil) (identT a (bound 0) (free c)) := identT_ok wa (.idx rfl) (.var hc)
  have i2 : RTyped G (rpush a rnil) (identT a (bound 0) (free d)) := identT_ok wa (.idx rfl) (.var hd)
  ⟨wa, ⟨i1, i2⟩, i2, i1⟩
theorem body192_typed (tp : RTyped G (rpush a rnil) p) : RTyped G (rpush a rnil) (body192 a c p) :=
  have i1 : RTyped G (rpush a (rpush a rnil)) (identT a (bound 0) (free c)) := identT_ok wa (.idx rfl) (.var hc)
  have i2 : RTyped G (rpush a (rpush a rnil)) (identT a (bound 0) (bound 1)) := identT_ok wa (.idx rfl) (.idx rfl)
  ⟨⟨wa, ⟨i1, i2⟩, i2, i1⟩, tp⟩
theorem same_at {d x : Nat} (hd : G d = some a) (hx : G x = some a) : RTrace G Ax (.imp (same a c d) (.iff (ident' a x c) (ident' a x d))) :=
  .inst (u := .iff (identT a (bound 0) (free c)) (identT a (bound 0) (free d))) hx (same_typed wa hc hd).2

include sa in
/-- (1) of the printed proof: ∗4·2, ∗3·2, ∗10·24. No property of ψ is used. -/
theorem star13_192_one (tp : RTyped G (rpush a rnil) p) : RTrace G Ax (.imp (rat c p) (.ex a (body192 a c p))) := by
  obtain ⟨x, x1, hx⟩ := sa (c+1)
  have ne : c ≠ x := by omega
  have o := same_typed wa hc hc
  have refl : RTrace G Ax (same a c c) := gen_all (u := .iff (identT a (bound 0) (free c)) (identT a (bound 0) (free c))) hx
    (by simp [mentions, FV, liftT, ren, ne]) (iff_refl (identT_ok wa (.var hx) (.var hc)))
  have px := rat_ok hc tp
  have tb := body192_typed wa hc tp
  have oE : Ok G (.ex a (body192 a c p)) := ⟨wa, tb⟩
  have i : RTrace G Ax (.imp (.conj (same a c c) (rat c p)) (.ex a (body192 a c p))) := .exI hc tb
  exact .mp refl (.mp i (tautL [same a c c, rat c p, .ex a (body192 a c p)] (.i (.i (.c (.v 0) (.v 1)) (.v 2)) (.i (.v 0) (.i (.v 1) (.v 2))))
    (by oks) px (by table)))

/-- From the matrix to the proposition: the last line of the printed proof. -/
theorem star13_192_close (sa : Sup G a) (tp : RTyped G (rpush a rnil) p)
    (k : ∀ d, G d = some a → RTrace G Ax (.imp (.conj (same a c d) (rat d p)) (rat c p))) :
    RTrace G Ax (.iff (.ex a (body192 a c p)) (rat c p)) := by
  obtain ⟨d, d1, hd⟩ := sa (c + top p + 1)
  have ne : c ≠ d := by omega
  have dp : ¬ mentions d p := top_fresh (by omega)
  have px := rat_ok hc tp
  have tb := body192_typed wa hc tp
  exact iff_mk ⟨wa, tb⟩ px (ex_elim hd wa px tb (rat_fresh ne dp) (by simp [mentions, FV, liftT, ren, ne, dp]) (k d hd)) (star13_192_one wa sa hc tp)

include hp sa in
/-- The printed route to (2): ∗10·1 at b, ∗5·501, ∗13·15 give b = c; then ∗13·13
    takes ψc to ψb, which asks for c = b. The change of direction is ∗13·16 and
    is not cited. -/
theorem star13_192_printed (up : ∀ w, ThA G w → Ax w) (tp : RTyped G (rpush a rnil) p) (r : Rep G Ax a p) :
    RTrace G Ax (.iff (.ex a (body192 a c p)) (rat c p)) := by
  refine star13_192_close wa hc sa tp fun d hd => ?_
  have oS := same_typed wa hc hd
  have pc := rat_ok hc tp; have pd := rat_ok hd tp
  have occ := identT_ok (G := G) (B := rnil) wa (.var hc) (.var hc)
  have ocd := identT_ok (G := G) (B := rnil) wa (.var hc) (.var hd)
  have odc := identT_ok (G := G) (B := rnil) wa (.var hd) (.var hc)
  exact .mp ((star13_16 wa hp hc hd).mono up) (.mp (star13_13 wa hp tp r hd hc) (.mp (star13_15 hp hc) (.mp (same_at wa hc hd hc)
    (tautL [same a c d, ident' a c c, ident' a c d, ident' a d c, rat c p, rat d p]
      (.i (.i (.v 0) (.e (.v 1) (.v 2))) (.i (.v 1) (.i (.i (.c (.v 5) (.v 3)) (.v 4)) (.i (.i (.v 2) (.v 3)) (.i (.c (.v 0) (.v 5)) (.v 4))))))
      (by oks) oS (by table)))))

include hp sa in
/-- **∗13·192.** The instance at c gives c = b directly; ∗13·16 is not needed. -/
theorem star13_192 (tp : RTyped G (rpush a rnil) p) (r : Rep G Ax a p) : RTrace G Ax (.iff (.ex a (body192 a c p)) (rat c p)) := by
  refine star13_192_close wa hc sa tp fun d hd => ?_
  have oS := same_typed wa hc hd
  have pc := rat_ok hc tp; have pd := rat_ok hd tp
  have odd := identT_ok (G := G) (B := rnil) wa (.var hd) (.var hd)
  have odc := identT_ok (G := G) (B := rnil) wa (.var hd) (.var hc)
  exact .mp (star13_13 wa hp tp r hd hc) (.mp (star13_15 hp hd) (.mp (same_at wa hc hd hd)
    (tautL [same a c d, ident' a d d, ident' a d c, rat c p, rat d p]
      (.i (.i (.v 0) (.e (.v 2) (.v 1))) (.i (.v 1) (.i (.i (.c (.v 4) (.v 2)) (.v 3)) (.i (.c (.v 0) (.v 4)) (.v 3))))) (by oks) oS (by table))))
end One

/-! ## 2. ∗13·21 and ∗13·22 -/

/-- φ(x̂, y). -/
theorem open_swap (x y : Nat) (p : RF) : rat x (rat y p) = rat2 x y p := by
  rw [show rat2 x y p = rapply (cons y (openA (free x))) p from open_under y _ p]
  exact rapply_then ⟨fun _ => rfl, fun i => by cases i <;> rfl⟩

/-- z = x . w = y, the loose variables being z and w. -/
abbrev at2 (a b : RTy) (x y : Nat) : RF := .conj (identT a (bound 1) (free x)) (identT b (bound 0) (free y))

section Two
variable (wa : WF a) (wb : WF b) (ha : Sup G (one a (order a + 1))) (hb : Sup G (one b (order b + 1))) (sa : Sup G a) (sb : Sup G b)
  {p : RF} (tp : RTyped G (rpush b (rpush a rnil)) p) {x y : Nat} (hx : G x = some a) (hy : G y = some b)
include wa wb hx hy

theorem at2_typed : RTyped G (rpush b (rpush a rnil)) (at2 a b x y) := ⟨identT_ok wa (.idx rfl) (.var hx), identT_ok wb (.idx rfl) (.var hy)⟩
omit wa wb hx hy in
theorem slot_typed {p : RF} (tp : RTyped G (rpush b (rpush a rnil)) p) {z : Nat} (hz : G z = some a) : RTyped G (rpush b rnil) (rapply (under (openA (free z))) p) :=
  rtyped_apply (rmaps_under (open_maps hz) b) tp
omit wa wb hx hy in
theorem col_typed {p : RF} (tp : RTyped G (rpush b (rpush a rnil)) p) {y : Nat} (hy : G y = some b) : RTyped G (rpush a rnil) (rat y p) :=
  rtyped_apply (open_maps hy) tp

/-- φ(x,y) goes over into φ(z,w) under z = x, w = y: one substitution in each
    place, each asking that the function *of that place* be represented. -/
theorem substitution2 (ha : Sup G (one a (order a + 1))) (hb : Sup G (one b (order b + 1))) (tp : RTyped G (rpush b (rpush a rnil)) p)
    {z w : Nat} (hz : G z = some a) (hw : G w = some b) (r1 : Rep G Ax a (rat y p)) (r2 : Rep G Ax b (rapply (under (openA (free z))) p)) :
    RTrace G Ax (.imp (.conj (ident' a x z) (ident' b y w)) (.imp (rat2 x y p) (rat2 z w p))) := by
  have o1 := identT_ok (G := G) (B := rnil) wa (.var hx) (.var hz)
  have o2 := identT_ok (G := G) (B := rnil) wb (.var hy) (.var hw)
  have q1 := rat_ok hx (col_typed tp hy)
  have q2 := rat_ok hz (col_typed tp hy)
  have q3 := rat_ok hw (slot_typed tp hz)
  have s1 := substitution wa ha (col_typed tp hy) r1 hx hz
  have s2 := substitution wb hb (slot_typed tp hz) r2 hy hw
  rw [open_swap] at q1 q2
  rw [open_swap, open_swap] at s1
  exact .mp s2 (.mp s1 (tautL [ident' a x z, ident' b y w, rat2 x y p, rat2 z y p, rat2 z w p]
    (.i (.i (.v 0) (.i (.v 2) (.v 3))) (.i (.i (.v 1) (.i (.v 3) (.v 4))) (.i (.c (.v 0) (.v 1)) (.i (.v 2) (.v 4))))) (by oks) o1 (by table)))

omit wa wb hx hy in
theorem rat2_fresh {x y v : Nat} (n1 : x ≠ v) (n2 : y ≠ v) (h : ¬ mentions v p) : ¬ mentions v (rat2 x y p) := by
  rw [← open_swap]; exact rat_fresh n1 (rat_fresh n2 h)

/-- **∗13·21** (z, w) : z = x . w = y .⊃. φ(z, w) :≡. φ(x, y). -/
theorem star13_21 (ha : Sup G (one a (order a + 1))) (hb : Sup G (one b (order b + 1))) (sa : Sup G a) (sb : Sup G b)
    (up : ∀ w, ThA G w → Ax w) (tp : RTyped G (rpush b (rpush a rnil)) p) (r1 : Rep G Ax a (rat y p))
    (r2 : ∀ z, G z = some a → Rep G Ax b (rapply (under (openA (free z))) p)) :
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
    exact .mp ((star13_16 wb hb hw hy).mono up) (.mp ((star13_16 wa ha hz hx).mono up) (.mp (substitution2 wa wb hx hy ha hb tp hz hw r1 (r2 z hz))
      (tautL [ident' a x z, ident' b y w, ident' a z x, ident' b w y, rat2 x y p, rat2 z w p]
        (.i (.i (.c (.v 0) (.v 1)) (.i (.v 4) (.v 5))) (.i (.i (.v 2) (.v 0)) (.i (.i (.v 3) (.v 1)) (.i (.v 4) (.i (.c (.v 2) (.v 3)) (.v 5))))))
        (by oks) oR (by table))))

/-- **∗13·22** (∃z, w) . z = x . w = y . φ(z, w) .≡. φ(x, y). ∗13·16 is not needed. -/
theorem star13_22 (ha : Sup G (one a (order a + 1))) (hb : Sup G (one b (order b + 1))) (sa : Sup G a) (sb : Sup G b)
    (tp : RTyped G (rpush b (rpush a rnil)) p) (r1 : ∀ w, G w = some b → Rep G Ax a (rat w p))
    (r2 : Rep G Ax b (rapply (under (openA (free x))) p)) :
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
    exact .mp (substitution2 wa wb hz hw ha hb tp hx hy (r1 w hw) r2)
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

/-! ## 3. Where the hypotheses come from -/

/-- In theory B every matrix of every order is represented. -/
theorem rep_any (rich : Rich G) (wa : WF a) {p : RF} (tp : RTyped G (rpush a rnil) p) : Rep G (ThB G) a p :=
  rep_matrix (n := max (order a + 1) (ordF G (rpush a rnil) p)) ⟨⟨⟨wa, trivial⟩, Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.max_le.mpr ⟨Nat.le_refl _, Nat.zero_le _⟩)) (Nat.le_max_left _ _)⟩, tp, Nat.le_max_right _ _⟩ rich

theorem pm13_192 (rich : Rich G) (wa : WF a) {p : RF} (tp : RTyped G (rpush a rnil) p) {c : Nat} (hc : G c = some a) :
    RTrace G (ThB G) (.iff (.ex a (body192 a c p)) (rat c p)) := star13_192 wa (rich _ (pred_wf wa)) (rich _ wa) hc tp (rep_any rich wa tp)
theorem pm13_21 (rich : Rich G) (wa : WF a) (wb : WF b) {p : RF} (tp : RTyped G (rpush b (rpush a rnil)) p) {x y : Nat} (hx : G x = some a) (hy : G y = some b) :
    RTrace G (ThB G) (.iff (.all a (.all b (.imp (at2 a b x y) p))) (rat2 x y p)) :=
  star13_21 wa wb hx hy (rich _ (pred_wf wa)) (rich _ (pred_wf wb)) (rich _ wa) (rich _ wb) A_in_B tp (rep_any rich wa (col_typed tp hy)) fun _ hz => rep_any rich wb (slot_typed tp hz)
theorem pm13_22 (rich : Rich G) (wa : WF a) (wb : WF b) {p : RF} (tp : RTyped G (rpush b (rpush a rnil)) p) {x y : Nat} (hx : G x = some a) (hy : G y = some b) :
    RTrace G (ThB G) (.iff (.ex a (.ex b (.conj (at2 a b x y) p))) (rat2 x y p)) :=
  star13_22 wa wb hx hy (rich _ (pred_wf wa)) (rich _ (pred_wf wb)) (rich _ wa) (rich _ wb) tp (fun _ hw => rep_any rich wa (col_typed tp hw)) (rep_any rich wb (slot_typed tp hx))

/-- The function of z to which PM applies ∗13·191 in ∗13·21, and ∗13·195 in
    ∗13·22, exceeds the predicative order whenever a is of no higher order than b,
    whatever the order of φ. -/
theorem printed_step_order (h : order a ≤ order b) (y : Nat) (p : RF) :
    order a + 1 < ordF G (rpush a rnil) (.all b (.imp (identT b (bound 0) (free y)) p)) ∧
    order a + 1 < ordF G (rpush a rnil) (.ex b (.conj (identT b (bound 0) (free y)) p)) := by
  have k : order b + 1 + 1 ≤ ordF G (rpush b (rpush a rnil)) (identT b (bound 0) (free y)) := Nat.le_max_left _ _
  constructor
  · refine Nat.lt_of_lt_of_le (show order a + 1 < order b + 1 + 1 by omega) (Nat.le_trans k ?_)
    exact Nat.le_trans (Nat.le_max_left _ (ordF G (rpush b (rpush a rnil)) p)) (Nat.le_max_right _ _)
  · refine Nat.lt_of_lt_of_le (show order a + 1 < order b + 1 + 1 by omega) (Nat.le_trans k ?_)
    exact Nat.le_trans (Nat.le_max_left _ (ordF G (rpush b (rpush a rnil)) p)) (Nat.le_max_right _ _)

end M3

#print axioms M3.iff_chain
#print axioms M3.same_typed
#print axioms M3.body192_typed
#print axioms M3.same_at
#print axioms M3.star13_192_one
#print axioms M3.star13_192_close
#print axioms M3.star13_192_printed
#print axioms M3.star13_192
#print axioms M3.open_swap
#print axioms M3.at2_typed
#print axioms M3.slot_typed
#print axioms M3.col_typed
#print axioms M3.substitution2
#print axioms M3.rat2_fresh
#print axioms M3.star13_21
#print axioms M3.star13_22
#print axioms M3.rep_any
#print axioms M3.pm13_192
#print axioms M3.pm13_21
#print axioms M3.pm13_22
#print axioms M3.printed_step_order
