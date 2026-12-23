import Research.M3.PartitionModels
/-
CC-039 · A pilot of ∗13, identity, in the ramified calculus.
Experimental, AI-drafted, pending review by Codex.

∗13·01 is an abbreviation: x = y stands for (φ) : φ!x ⊃ φ!y, φ of the
predicative order over the type of x. Three things are kept apart:

* formal equivalence  (x) . φx ≡ ψx        `coext`, between functions
* indiscernibility    (φ) : φ!x ⊃ φ!y      `ident`, which is ∗13·01
* identity in the model, u = v             Lean's equality, never used as a rule

Which axioms each theorem needs is in its `Ax`:
  any `Ax`                 no comprehension and no reducibility
  `Comp`-instance only     theory A
  `ThB`                    ∗12·1
  `ThC`                    ∗12·11 with comprehension for two arguments
The necessity statements in §4 are about these calculi, not about PM.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a : RTy}

/-- ∗13·01 for terms: (φ) . φ!t ⊃ φ!u. -/
abbrev identT (a : RTy) (t u : T) : RF :=
  .all (one a (order a + 1)) (.imp (.atom (app (bound 0) (liftT t))) (.atom (app (bound 0) (liftT u))))
/-- ∗13·01 for names. -/
abbrev ident' (a : RTy) (x y : Nat) : RF := identT a (free x) (free y)

theorem pred_wf (wa : WF a) : WF (one a (order a + 1)) := ⟨⟨wa, trivial⟩, by show max (order a) 0 < _; omega⟩

theorem identT_ok (wa : WF a) {B : RCtx} {t u : T} (ht : RHas G B t a) (hu : RHas G B u a) : RTyped G B (identT a t u) :=
  ⟨pred_wf wa, ⟨_, .ap (.idx rfl) (rhas_ren ht Nat.succ fun _ _ e => e)⟩, ⟨_, .ap (.idx rfl) (rhas_ren hu Nat.succ fun _ _ e => e)⟩⟩

variable (wa : WF a) (hp : Sup G (one a (order a + 1)))
include wa

/-! ## 1. No comprehension, no reducibility -/

/-- ∗13·1: the definition, used as an equivalence. -/
theorem star13_1 {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G Ax (.iff (ident' a x y) (.all (one a (order a + 1)) (.imp (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y)))))) :=
  iff_refl (identT_ok wa (.var hx) (.var hy))

/-- ∗13·101 for a *predicative* ψ: an instance of the definition. -/
theorem star13_101_predicative {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some (one a (order a + 1))) :
    RTrace G Ax (.imp (ident' a x y) (.imp (.atom (app (free z) (free x))) (.atom (app (free z) (free y))))) :=
  .inst (u := .imp (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y)))) hz (identT_ok wa (.var hx) (.var hy)).2

include hp in
omit wa in
/-- ∗13·15. PM: Id, ∗10·11, ∗13·1. -/
theorem star13_15 {x : Nat} (hx : G x = some a) : RTrace G Ax (ident' a x x) := by
  obtain ⟨f, f1, hf⟩ := hp (x+1)
  have n : x ≠ f := by omega
  exact gen_all (u := .imp (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free x)))) hf
    (by simp [mentions, FV, n]) (ident ⟨_, .ap (.var hf) (.var hx)⟩)

include hp in
/-- ∗13·17. PM: ∗13·1, ∗10·3. -/
theorem star13_17 {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) :
    RTrace G Ax (.imp (.conj (ident' a x y) (ident' a y z)) (ident' a x z)) := by
  obtain ⟨f, f1, hf⟩ := hp (x+y+z+1)
  have n : x ≠ f ∧ y ≠ f ∧ z ≠ f := ⟨by omega, by omega, by omega⟩
  have o1 : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have o2 : Ok G (ident' a y z) := identT_ok wa (.var hy) (.var hz)
  have o3 : Ok G (ident' a x z) := identT_ok wa (.var hx) (.var hz)
  have t : ∀ {w}, G w = some a → Ok G (.atom (app (free f) (free w))) := fun h => ⟨_, .ap (.var hf) (.var h)⟩
  refine gen_imp (u := .imp (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free z)))) hf (pred_wf wa) ⟨o1, o2⟩ o3.2
    (by simp [mentions, FV, liftT, ren, n]) (by simp [mentions, FV, n]) ?_
  have tx := t hx; have ty := t hy; have tz := t hz
  exact .mp (star13_101_predicative wa hy hz hf) (.mp (star13_101_predicative wa hx hy hf)
    (tautL [ident' a x y, ident' a y z, .atom (app (free f) (free x)), .atom (app (free f) (free y)), .atom (app (free f) (free z))]
      (.i (.i (.v 0) (.i (.v 2) (.v 3))) (.i (.i (.v 1) (.i (.v 3) (.v 4))) (.i (.c (.v 0) (.v 1)) (.i (.v 2) (.v 4)))))
      (by oks) o1 (by table)))

/-! ## 2. The step on which everything turns -/

omit wa in
theorem comp_open (z : Nat) (p : RF) : rat z (.all a (.iff (rapply (under weak) p) (.atom (app (bound 1) (bound 0))))) =
    .all a (.iff p (.atom (app (free z) (bound 0)))) := by
  show RF.bind univ a (.iff (rapply (under (openA (free z))) (rapply (under weak) p)) _) = _
  rw [away_rf (y := top p) (s := under weak) (d := under (openA (free z)))
    (away_under ⟨fun _ _ => rfl, fun _ => rfl⟩) (top_fresh (Nat.le_refl _))]
  rfl

include hp in
/-- PM's demonstration of ∗13·101, for any matrix p in place of ψx: all it uses
    is a predicative function coextensive with p. -/
theorem substitution {p : RF} (tp : RTyped G (rpush a rnil) p) (c : RTrace G Ax (comp a (order a + 1) p)) {x y : Nat}
    (hx : G x = some a) (hy : G y = some a) : RTrace G Ax (.imp (ident' a x y) (.imp (rat x p) (rat y p))) := by
  obtain ⟨f, f1, hf⟩ := hp (x + y + top p + 1)
  have n : x ≠ f ∧ y ≠ f := ⟨by omega, by omega⟩
  have fp : ¬ mentions f p := top_fresh (by omega)
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have tf : RTyped G (rpush a rnil) (.atom (app (free f) (bound 0))) := ⟨_, .ap (.var hf) (.idx rfl)⟩
  let A : RF := .all a (.iff p (.atom (app (free f) (bound 0))))
  have oA : Ok G A := ⟨wa, ⟨tp, tf⟩, tf, tp⟩
  have px := rat_ok hx tp; have py := rat_ok hy tp
  have fx : Ok G (.atom (app (free f) (free x))) := ⟨_, .ap (.var hf) (.var hx)⟩
  have fy : Ok G (.atom (app (free f) (free y))) := ⟨_, .ap (.var hf) (.var hy)⟩
  have i1 : RTrace G Ax (.imp A (.iff (rat x p) (.atom (app (free f) (free x))))) := .inst hx oA.2
  have i2 : RTrace G Ax (.imp A (.iff (rat y p) (.atom (app (free f) (free y))))) := .inst hy oA.2
  have k : RTrace G Ax (.imp A (.imp (ident' a x y) (.imp (rat x p) (rat y p)))) :=
    .mp (star13_101_predicative wa hx hy hf) (.mp i2 (.mp i1 (tautL
      [A, ident' a x y, rat x p, rat y p, .atom (app (free f) (free x)), .atom (app (free f) (free y))]
      (.i (.i (.v 0) (.e (.v 2) (.v 4))) (.i (.i (.v 0) (.e (.v 3) (.v 5))) (.i (.i (.v 1) (.i (.v 4) (.v 5)))
        (.i (.v 0) (.i (.v 1) (.i (.v 2) (.v 3))))))) (by oks) px (by table))))
  exact .mp c (ex_elim hf (pred_wf wa) ⟨oI, px, py⟩ (comp_typed (pred_wf wa) tp).2
    (by simp [mentions, FV, liftT, ren, n, rat_fresh n.1 fp, rat_fresh n.2 fp])
    (by simp [mentions, FV, mentions_lift, fp]) (by rw [comp_open]; exact k))

/-! ## 3. The numbered propositions

`Rep G Ax a p` says that the theory has a predicative function coextensive with
p. For p of the predicative order it is an instance of comprehension (theory A);
for other p it is what ∗12·1 adds (theory B). -/

abbrev Rep (G : RCtx) (Ax : RF → Prop) (a : RTy) (p : RF) : Prop := RTrace G Ax (comp a (order a + 1) p)

omit wa in
theorem rep_predicative (wa : WF a) {p : RF} (tp : RTyped G (rpush a rnil) p) (o : ordF G (rpush a rnil) p ≤ order a + 1) :
    Rep G (ThA G) a p := .ax (.inl (.inl (.mk ⟨pred_wf wa, tp, o⟩)))
omit wa in
/-- ∗12·1 is the statement that a function variable is represented. -/
theorem rep_name {z n : Nat} (hz : G z = some (one a n)) : Rep G (ThB G) a (.atom (app (free z) (bound 0))) :=
  .ax (.inr (.inl ⟨rfl, .mk hz⟩))
omit wa in
theorem rep_matrix {p : RF} {n : Nat} (h : Admissible G a n p) (rich : Rich G) : Rep G (ThB G) a p :=
  expression_reduces h (rich _ h.wf.1.1) (rich _ h.wf) (rich _ (pred_wf h.wf.1.1))

omit wa in
theorem ok_neg {B : RCtx} {p : RF} (h : RTyped G B p) : RTyped G B (.neg p) := h

/-- The negation of a predicative function is one, by comprehension alone. -/
theorem rep_neg {f : Nat} (hf : G f = some (one a (order a + 1))) :
    Rep G (ThA G) a (.neg (.atom (app (free f) (bound 0)))) :=
  rep_predicative wa ⟨_, .ap (.var hf) (.idx rfl)⟩ (by
    show max (look G f) (order a) ≤ _
    simp only [look, hf]; show max (order a + 1) (order a) ≤ _; omega)

include hp in
/-- **∗13·16, one direction, in theory A.** PM goes through ∗13·11 and ∗13·101,
    hence through ∗12·1; comprehension at ∼φ!x suffices. -/
theorem star13_16 {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G (ThA G) (.imp (ident' a x y) (ident' a y x)) := by
  obtain ⟨f, f1, hf⟩ := hp (x+y+1)
  have n : x ≠ f ∧ y ≠ f := ⟨by omega, by omega⟩
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have oJ : Ok G (ident' a y x) := identT_ok wa (.var hy) (.var hx)
  have fx : Ok G (.atom (app (free f) (free x))) := ⟨_, .ap (.var hf) (.var hx)⟩
  have fy : Ok G (.atom (app (free f) (free y))) := ⟨_, .ap (.var hf) (.var hy)⟩
  have s : RTrace G (ThA G) (.imp (ident' a x y) (.imp (.neg (.atom (app (free f) (free x)))) (.neg (.atom (app (free f) (free y)))))) :=
    substitution wa hp (p := .neg (.atom (app (free f) (bound 0)))) ⟨_, .ap (.var hf) (.idx rfl)⟩ (rep_neg wa hf) hx hy
  refine gen_imp (u := .imp (.atom (app (bound 0) (free y))) (.atom (app (bound 0) (free x)))) hf (pred_wf wa) oI oJ.2
    (by simp [mentions, FV, liftT, ren, n]) (by simp [mentions, FV, n]) ?_
  exact .mp s (tautL [ident' a x y, .atom (app (free f) (free x)), .atom (app (free f) (free y))]
    (.i (.i (.v 0) (.i (.n (.v 1)) (.n (.v 2)))) (.i (.v 0) (.i (.v 2) (.v 1)))) (by oks) oI (by table))

include hp in
/-- ∗13·16 as printed. -/
theorem star13_16_iff {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G (ThA G) (.iff (ident' a x y) (ident' a y x)) :=
  iff_mk (identT_ok wa (.var hx) (.var hy)) (identT_ok wa (.var hy) (.var hx)) (star13_16 wa hp hx hy) (star13_16 wa hp hy hx)

/-- (φ) : φ!x ≡ φ!y. -/
abbrev agree (a : RTy) (x y : Nat) : RF :=
  .all (one a (order a + 1)) (.iff (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y))))

include hp in
/-- **∗13·11, in theory A.** PM cites ∗13·101 at φ and ∼φ. -/
theorem star13_11 {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G (ThA G) (.iff (ident' a x y) (agree a x y)) := by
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
    exact .mp (star13_101_predicative wa hy hx hf) (.mp (star13_101_predicative wa hx hy hf) (.mp (star13_16 wa hp hx hy)
      (tautL [ident' a x y, ident' a y x, .atom (app (free f) (free x)), .atom (app (free f) (free y))]
        (.i (.i (.v 0) (.v 1)) (.i (.i (.v 0) (.i (.v 2) (.v 3))) (.i (.i (.v 1) (.i (.v 3) (.v 2))) (.i (.v 0) (.e (.v 2) (.v 3))))))
        (by oks) oI (by table))))
  · refine gen_imp (u := .imp (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y)))) hf (pred_wf wa) oE oI.2
      (by simp [mentions, FV, n]) (by simp [mentions, FV, n]) ?_
    have i : RTrace G (ThA G) (.imp (agree a x y) (.iff (.atom (app (free f) (free x))) (.atom (app (free f) (free y))))) := .inst hf oE.2
    exact .mp i (tautL [agree a x y, .atom (app (free f) (free x)), .atom (app (free f) (free y))]
      (.i (.i (.v 0) (.e (.v 1) (.v 2))) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) oE (by table))

/-! ### With ∗12·1 -/

include hp in
/-- **∗13·101, for ψ of any order, in theory B.** PM's own route: ∗12·1, ∗13·1,
    ∗4·84·85, ∗10·23. -/
theorem star13_101 {x y z n : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some (one a n)) :
    RTrace G (ThB G) (.imp (ident' a x y) (.imp (.atom (app (free z) (free x))) (.atom (app (free z) (free y))))) :=
  substitution wa hp (p := .atom (app (free z) (bound 0))) ⟨n, .ap (.var hz) (.idx rfl)⟩ (rep_name hz) hx hy

/-- The same with ∗12·11 in place of ∗12·1, through `unary_from_binary`. -/
theorem star13_101_binary (hG : WFC G) (rich : Rich G) {x y z n : Nat} (hx : G x = some a) (hy : G y = some a)
    (hz : G z = some (one a n)) :
    RTrace G (ThC G) (.imp (ident' a x y) (.imp (.atom (app (free z) (free x))) (.atom (app (free z) (free y))))) :=
  D_to_C hG rich (B_to_D (star13_101 wa (rich _ (pred_wf wa)) hx hy hz))

omit wa in
/-- Theory A is part of B. -/
theorem lift_A {w : RF} (d : RTrace G (ThA G) w) : RTrace G (ThB G) w := A_to_B d

/-- ∗13·12, for any represented matrix p. For ψ a function variable `rep_name`
    supplies the hypothesis, by ∗12·1. -/
theorem star13_12 (hp : Sup G (one a (order a + 1))) (up : ∀ w, ThA G w → Ax w) {p : RF} (tp : RTyped G (rpush a rnil) p)
    (r : Rep G Ax a p) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G Ax (.imp (ident' a x y) (.iff (rat x p) (rat y p))) := by
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have oJ : Ok G (ident' a y x) := identT_ok wa (.var hy) (.var hx)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp ((star13_16 wa hp hx hy).mono up) (.mp (substitution wa hp tp r hy hx) (.mp (substitution wa hp tp r hx hy)
    (tautL [ident' a x y, ident' a y x, rat x p, rat y p] (.i (.i (.v 0) (.i (.v 2) (.v 3))) (.i (.i (.v 1) (.i (.v 3) (.v 2)))
      (.i (.i (.v 0) (.v 1)) (.i (.v 0) (.e (.v 2) (.v 3)))))) (by oks) px (by table))))

include hp in
/-- ∗13·13. -/
theorem star13_13 {p : RF} (tp : RTyped G (rpush a rnil) p) (r : Rep G Ax a p) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G Ax (.imp (.conj (rat x p) (ident' a x y)) (rat y p)) := by
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp (substitution wa hp tp r hx hy) (tautL [ident' a x y, rat x p, rat y p]
    (.i (.i (.v 0) (.i (.v 1) (.v 2))) (.i (.c (.v 1) (.v 0)) (.v 2))) (by oks) px (by table))

include hp in
/-- ∗13·14. -/
theorem star13_14 {p : RF} (tp : RTyped G (rpush a rnil) p) (r : Rep G Ax a p) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G Ax (.imp (.conj (rat x p) (.neg (rat y p))) (.neg (ident' a x y))) := by
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp (substitution wa hp tp r hx hy) (tautL [ident' a x y, rat x p, rat y p]
    (.i (.i (.v 0) (.i (.v 1) (.v 2))) (.i (.c (.v 1) (.n (.v 2))) (.n (.v 0)))) (by oks) px (by table))

/-! ### More of ∗13 in theory A -/

include hp in
/-- ∗13·171. -/
theorem star13_171 {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) :
    RTrace G (ThA G) (.imp (.conj (ident' a x y) (ident' a x z)) (ident' a y z)) := by
  have o : ∀ {u v}, G u = some a → G v = some a → Ok G (ident' a u v) := fun h k => identT_ok wa (.var h) (.var k)
  have o1 := o hx hy; have o2 := o hx hz; have o3 := o hy hz; have o4 := o hy hx
  exact .mp (star13_16 wa hp hx hy) (.mp (star13_17 wa hp hy hx hz) (tautL [ident' a x y, ident' a x z, ident' a y z, ident' a y x]
    (.i (.i (.c (.v 3) (.v 1)) (.v 2)) (.i (.i (.v 0) (.v 3)) (.i (.c (.v 0) (.v 1)) (.v 2)))) (by oks) o1 (by table)))

include hp in
/-- ∗13·172. -/
theorem star13_172 {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) :
    RTrace G (ThA G) (.imp (.conj (ident' a y x) (ident' a z x)) (ident' a y z)) := by
  have o : ∀ {u v}, G u = some a → G v = some a → Ok G (ident' a u v) := fun h k => identT_ok wa (.var h) (.var k)
  have o1 := o hy hx; have o2 := o hz hx; have o3 := o hy hz; have o4 := o hx hz
  exact .mp (star13_16 wa hp hz hx) (.mp (star13_17 wa hp hy hx hz) (tautL [ident' a y x, ident' a z x, ident' a y z, ident' a x z]
    (.i (.i (.c (.v 0) (.v 3)) (.v 2)) (.i (.i (.v 1) (.v 3)) (.i (.c (.v 0) (.v 1)) (.v 2)))) (by oks) o1 (by table)))

include hp in
/-- ∗13·18. -/
theorem star13_18 {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) :
    RTrace G Ax (.imp (.conj (ident' a x y) (.neg (ident' a x z))) (.neg (ident' a y z))) := by
  have o : ∀ {u v}, G u = some a → G v = some a → Ok G (ident' a u v) := fun h k => identT_ok wa (.var h) (.var k)
  have o1 := o hx hy; have o2 := o hx hz; have o3 := o hy hz
  exact .mp (star13_17 wa hp hx hy hz) (tautL [ident' a x y, ident' a x z, ident' a y z]
    (.i (.i (.c (.v 0) (.v 2)) (.v 1)) (.i (.c (.v 0) (.n (.v 1))) (.n (.v 2)))) (by oks) o1 (by table))

include hp in
/-- ∗13·181. -/
theorem star13_181 {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) :
    RTrace G (ThA G) (.imp (.conj (ident' a x y) (.neg (ident' a y z))) (.neg (ident' a x z))) := by
  have o : ∀ {u v}, G u = some a → G v = some a → Ok G (ident' a u v) := fun h k => identT_ok wa (.var h) (.var k)
  have o1 := o hx hy; have o2 := o hx hz; have o3 := o hy hz
  exact .mp (star13_171 wa hp hx hy hz) (tautL [ident' a x y, ident' a x z, ident' a y z]
    (.i (.i (.c (.v 0) (.v 1)) (.v 2)) (.i (.c (.v 0) (.n (.v 2))) (.n (.v 1)))) (by oks) o1 (by table))

include hp in
/-- ∗13·182. -/
theorem star13_182 {x y z : Nat} (hx : G x = some a) (hy : G y = some a) (hz : G z = some a) :
    RTrace G (ThA G) (.imp (ident' a x y) (.iff (ident' a z x) (ident' a z y))) := by
  have o : ∀ {u v}, G u = some a → G v = some a → Ok G (ident' a u v) := fun h k => identT_ok wa (.var h) (.var k)
  have o1 := o hx hy; have o2 := o hz hx; have o3 := o hz hy
  exact .mp (star13_172 wa hp hy hz hx) (.mp (star13_17 wa hp hz hx hy) (tautL [ident' a x y, ident' a z x, ident' a z y]
    (.i (.i (.c (.v 1) (.v 0)) (.v 2)) (.i (.i (.c (.v 2) (.v 0)) (.v 1)) (.i (.v 0) (.e (.v 1) (.v 2))))) (by oks) o1 (by table)))

include hp in
/-- ∗13·19. PM: ∗13·15, ∗10·24. -/
theorem star13_19 {x : Nat} (hx : G x = some a) : RTrace G Ax (.ex a (identT a (bound 0) (free x))) :=
  .mp (star13_15 hp hx) (.exI (u := identT a (bound 0) (free x)) hx (identT_ok wa (.idx rfl) (.var hx)))

/-- ∗13·191 for a represented matrix p: (y) : y = x .⊃. φy :≡. φx. -/
theorem star13_191 (hp : Sup G (one a (order a + 1))) (up : ∀ w, ThA G w → Ax w) (sa : Sup G a) {p : RF}
    (tp : RTyped G (rpush a rnil) p) (r : Rep G Ax a p) {x : Nat} (hx : G x = some a) :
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
    exact .mp ((star13_16 wa hp hy hx).mono up) (.mp (substitution wa hp tp r hx hy)
      (tautL [ident' a x y, ident' a y x, rat x p, rat y p] (.i (.i (.v 0) (.i (.v 2) (.v 3))) (.i (.i (.v 1) (.v 0))
        (.i (.v 2) (.i (.v 1) (.v 3))))) (by oks) px (by table)))

include hp in
/-- ∗13·195 for a represented matrix p: (∃y) . y = x . φy .≡. φx. -/
theorem star13_195 (sa : Sup G a) {p : RF} (tp : RTyped G (rpush a rnil) p) (r : Rep G Ax a p) {x : Nat} (hx : G x = some a) :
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
    exact .mp (substitution wa hp tp r hy hx) (tautL [ident' a y x, rat y p, rat x p]
      (.i (.i (.v 0) (.i (.v 1) (.v 2))) (.i (.c (.v 0) (.v 1)) (.v 2))) (by oks) px (by table))
  · have i : RTrace G Ax (.imp (.conj (ident' a x x) (rat x p)) (.ex a (.conj (identT a (bound 0) (free x)) p))) := .exI hx tb
    exact .mp (star13_15 hp hx) (.mp i (tautL [ident' a x x, rat x p, .ex a (.conj (identT a (bound 0) (free x)) p)]
      (.i (.i (.c (.v 0) (.v 1)) (.v 2)) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) px (by table)))

include hp in
/-- ∗13·193 for a represented matrix. -/
theorem star13_193 (up : ∀ w, ThA G w → Ax w) {p : RF} (tp : RTyped G (rpush a rnil) p) (r : Rep G Ax a p) {x y : Nat}
    (hx : G x = some a) (hy : G y = some a) :
    RTrace G Ax (.iff (.conj (rat x p) (ident' a x y)) (.conj (rat y p) (ident' a x y))) := by
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp (star13_12 wa hp up tp r hx hy) (tautL [ident' a x y, rat x p, rat y p]
    (.i (.i (.v 0) (.e (.v 1) (.v 2))) (.e (.c (.v 1) (.v 0)) (.c (.v 2) (.v 0)))) (by oks) px (by table))
include hp in
/-- ∗13·194 for a represented matrix. -/
theorem star13_194 {p : RF} (tp : RTyped G (rpush a rnil) p) (r : Rep G Ax a p) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G Ax (.iff (.conj (rat x p) (ident' a x y)) (.conj (.conj (rat x p) (rat y p)) (ident' a x y))) := by
  have oI : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have px := rat_ok hx tp; have py := rat_ok hy tp
  exact .mp (substitution wa hp tp r hx hy) (tautL [ident' a x y, rat x p, rat y p]
    (.i (.i (.v 0) (.i (.v 1) (.v 2))) (.e (.c (.v 1) (.v 0)) (.c (.c (.v 1) (.v 2)) (.v 0)))) (by oks) px (by table))

include hp in
/-- ∗13·183. PM: ∗13·182, ∗10·11·21·1, ∗13·15. -/
theorem star13_183 (sa : Sup G a) {x y : Nat} (hx : G x = some a) (hy : G y = some a) :
    RTrace G (ThA G) (.iff (ident' a x y) (.all a (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free y))))) := by
  obtain ⟨z, z1, hz⟩ := sa (x + y + 1)
  have n : x ≠ z ∧ y ≠ z := ⟨by omega, by omega⟩
  have oxy : Ok G (ident' a x y) := identT_ok wa (.var hx) (.var hy)
  have oxx : Ok G (ident' a x x) := identT_ok wa (.var hx) (.var hx)
  have b1 : RTyped G (rpush a rnil) (identT a (bound 0) (free x)) := identT_ok wa (.idx rfl) (.var hx)
  have b2 : RTyped G (rpush a rnil) (identT a (bound 0) (free y)) := identT_ok wa (.idx rfl) (.var hy)
  have tb : RTyped G (rpush a rnil) (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free y))) := ⟨⟨b1, b2⟩, b2, b1⟩
  have oL : Ok G (.all a (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free y)))) := ⟨wa, tb⟩
  refine iff_mk oxy oL ?_ ?_
  · exact gen_imp hz wa oxy tb (by simp [mentions, FV, liftT, ren, n]) (by simp [mentions, FV, liftT, ren, n]) (star13_182 wa hp hx hy hz)
  · have i : RTrace G (ThA G) (.imp (.all a (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free y))))
      (.iff (ident' a x x) (ident' a x y))) := .inst hx tb
    exact .mp (star13_15 hp hx) (.mp i (tautL [.all a (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free y))),
      ident' a x x, ident' a x y] (.i (.i (.v 0) (.e (.v 1) (.v 2))) (.i (.v 1) (.i (.v 0) (.v 2)))) (by oks) oxx (by table)))

include hp in
/-- ∗13·196 for a represented matrix: ∼φx .≡: φy .⊃. y ≠ x, for every y. -/
theorem star13_196 (sa : Sup G a) {p : RF} (tp : RTyped G (rpush a rnil) p) (r : Rep G Ax a p) {x : Nat} (hx : G x = some a) :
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
    exact .mp (substitution wa hp tp r hy hx) (tautL [ident' a y x, rat y p, rat x p]
      (.i (.i (.v 0) (.i (.v 1) (.v 2))) (.i (.n (.v 2)) (.i (.v 1) (.n (.v 0))))) (by oks) px (by table))
  · have i : RTrace G Ax (.imp (.all a (.imp p (.neg (identT a (bound 0) (free x))))) (.imp (rat x p) (.neg (ident' a x x)))) := .inst hx tb
    exact .mp (star13_15 hp hx) (.mp i (tautL [ident' a x x, rat x p, .all a (.imp p (.neg (identT a (bound 0) (free x))))]
      (.i (.i (.v 2) (.i (.v 1) (.n (.v 0)))) (.i (.v 0) (.i (.v 2) (.n (.v 1))))) (by oks) px (by table)))

omit wa in
/-- ∗13·3 in fixed types is a tautology. PM states it for its bearing on
    significance, which a typed language settles in advance. -/
theorem star13_3 (wa : WF a) {p : RF} (tp : RTyped G (rpush a rnil) p) {x b : Nat} (hx : G x = some a) (hb : G b = some a) :
    RTrace G Ax (.imp (.disj (rat b p) (.neg (rat b p))) (.iff (.disj (rat x p) (.neg (rat x p))) (.disj (ident' a x b) (.neg (ident' a x b))))) := by
  have px := rat_ok hx tp; have pb := rat_ok hb tp
  have oI : Ok G (ident' a x b) := identT_ok wa (.var hx) (.var hb)
  exact tautL [rat b p, rat x p, ident' a x b] (.i (.d (.v 0) (.n (.v 0))) (.e (.d (.v 1) (.n (.v 1))) (.d (.v 2) (.n (.v 2))))) (by oks) px (by table)

/-! ### ∗12·1 supplies the hypothesis: theory B, ψ a function of any order -/

omit wa in
theorem A_in_B : ∀ w, ThA G w → ThB G w := fun _ h => h.elim .inl fun h => h.elim (fun h => by cases h.1) fun h => by cases h.1

section Any
variable {z n : Nat} (hz : G z = some (one a n))
include hz hp
omit wa hp in
theorem tyName : RTyped G (rpush a rnil) (.atom (app (free z) (bound 0))) := ⟨n, .ap (.var hz) (.idx rfl)⟩
theorem pm13_12 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : RTrace G (ThB G)
    (.imp (ident' a x y) (.iff (.atom (app (free z) (free x))) (.atom (app (free z) (free y))))) :=
  star13_12 wa hp A_in_B (tyName hz) (rep_name hz) hx hy
theorem pm13_13 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : RTrace G (ThB G)
    (.imp (.conj (.atom (app (free z) (free x))) (ident' a x y)) (.atom (app (free z) (free y)))) :=
  star13_13 wa hp (tyName hz) (rep_name hz) hx hy
theorem pm13_14 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : RTrace G (ThB G)
    (.imp (.conj (.atom (app (free z) (free x))) (.neg (.atom (app (free z) (free y))))) (.neg (ident' a x y))) :=
  star13_14 wa hp (tyName hz) (rep_name hz) hx hy
theorem pm13_191 (sa : Sup G a) {x : Nat} (hx : G x = some a) : RTrace G (ThB G)
    (.iff (.all a (.imp (identT a (bound 0) (free x)) (.atom (app (free z) (bound 0))))) (.atom (app (free z) (free x)))) :=
  star13_191 wa hp A_in_B sa (tyName hz) (rep_name hz) hx
theorem pm13_193 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : RTrace G (ThB G)
    (.iff (.conj (.atom (app (free z) (free x))) (ident' a x y)) (.conj (.atom (app (free z) (free y))) (ident' a x y))) :=
  star13_193 wa hp A_in_B (tyName hz) (rep_name hz) hx hy
theorem pm13_194 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : RTrace G (ThB G)
    (.iff (.conj (.atom (app (free z) (free x))) (ident' a x y))
      (.conj (.conj (.atom (app (free z) (free x))) (.atom (app (free z) (free y)))) (ident' a x y))) :=
  star13_194 wa hp (tyName hz) (rep_name hz) hx hy
theorem pm13_195 (sa : Sup G a) {x : Nat} (hx : G x = some a) : RTrace G (ThB G)
    (.iff (.ex a (.conj (identT a (bound 0) (free x)) (.atom (app (free z) (bound 0))))) (.atom (app (free z) (free x)))) :=
  star13_195 wa hp sa (tyName hz) (rep_name hz) hx
theorem pm13_196 (sa : Sup G a) {x : Nat} (hx : G x = some a) : RTrace G (ThB G)
    (.iff (.neg (.atom (app (free z) (free x)))) (.all a (.imp (.atom (app (free z) (bound 0))) (.neg (identT a (bound 0) (free x)))))) :=
  star13_196 wa hp sa (tyName hz) (rep_name hz) hx
end Any

end M3

#print axioms M3.pred_wf
#print axioms M3.identT_ok
#print axioms M3.star13_1
#print axioms M3.star13_101_predicative
#print axioms M3.star13_15
#print axioms M3.star13_17
#print axioms M3.comp_open
#print axioms M3.substitution
#print axioms M3.rep_predicative
#print axioms M3.rep_name
#print axioms M3.rep_matrix
#print axioms M3.ok_neg
#print axioms M3.rep_neg
#print axioms M3.star13_16
#print axioms M3.star13_16_iff
#print axioms M3.star13_11
#print axioms M3.star13_101
#print axioms M3.star13_101_binary
#print axioms M3.lift_A
#print axioms M3.star13_12
#print axioms M3.star13_13
#print axioms M3.star13_14
#print axioms M3.star13_171
#print axioms M3.star13_172
#print axioms M3.star13_18
#print axioms M3.star13_181
#print axioms M3.star13_182
#print axioms M3.star13_19
#print axioms M3.star13_191
#print axioms M3.star13_195
#print axioms M3.star13_193
#print axioms M3.star13_194
#print axioms M3.star13_183
#print axioms M3.star13_196
#print axioms M3.star13_3
#print axioms M3.A_in_B
#print axioms M3.tyName
#print axioms M3.pm13_12
#print axioms M3.pm13_13
#print axioms M3.pm13_14
#print axioms M3.pm13_191
#print axioms M3.pm13_193
#print axioms M3.pm13_194
#print axioms M3.pm13_195
#print axioms M3.pm13_196
