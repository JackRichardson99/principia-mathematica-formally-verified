import Research.M3.DerivationKit
/-
CC-034, CC-035, CC-036 · ∗12·1 and ∗12·11 as primitive schemata of separate theories.
Experimental, AI-drafted, pending review by Codex.

`RTrace` is not changed. A theory is `RTrace G` with a set of added axioms:

    Theory G u b = restricted comprehension, for one and for two arguments,
                   + ∗12·1  (if u) + ∗12·11 (if b)

      A = Theory G false false     B = Theory G true false
      C = Theory G false true      D = Theory G true true

The types and orders of a schema are parameters of the metatheory. There is no
variable for orders in the object language and no Lean axiom.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

/-! ## 1. Comprehension for two arguments -/

/-- (∃f)(x)(y)(p ≡ f(x, y)), x the outer and y the inner loose variable of p. -/
abbrev comp2 (a b : RTy) (n : Nat) (p : RF) : RF :=
  .ex (two a b n) (.all a (.all b (.iff (rapply (under (under weak)) p) (.atom (app (app (bound 2) (bound 1)) (bound 0))))))

structure Admissible2 (G : RCtx) (a b : RTy) (n : Nat) (p : RF) : Prop where
  wf : WF (two a b n)
  ty : RTyped G (rpush b (rpush a rnil)) p
  ord : ordF G (rpush b (rpush a rnil)) p ≤ n

inductive Comp2 (G : RCtx) : RF → Prop
  | mk {a b n p} : Admissible2 G a b n p → Comp2 G (comp2 a b n p)

/-- Restricted comprehension for one and two arguments. -/
abbrev BC (G : RCtx) : RF → Prop := Or' (Comp G) (Comp2 G)

/-! ## 2. The two axioms, indexed by type and order -/

/-- The instances of ∗12·1 for argument type a and source order n. The witness
    has order `order a + 1`: predicative, whatever n is. -/
def Ax121 (G : RCtx) (a : RTy) (n : Nat) : RF → Prop := fun u => ∃ y, G y = some (one a n) ∧ u = pm121 a y
/-- The instances of ∗12·11 for argument types a, b and source order n. -/
def Ax1211 (G : RCtx) (a b : RTy) (n : Nat) : RF → Prop := fun u => ∃ y, G y = some (two a b n) ∧ u = pm1211 a b y

inductive Red2 (G : RCtx) : RF → Prop
  | mk {a b y n} : G y = some (two a b n) → Red2 G (pm1211 a b y)

theorem red_family {u : RF} : Red G u ↔ ∃ a n, Ax121 G a n u :=
  ⟨fun h => by cases h with | mk e => exact ⟨_, _, _, e, rfl⟩, fun ⟨_, _, _, e, h⟩ => h ▸ .mk e⟩
theorem red2_family {u : RF} : Red2 G u ↔ ∃ a b n, Ax1211 G a b n u :=
  ⟨fun h => by cases h with | mk e => exact ⟨_, _, _, _, e, rfl⟩, fun ⟨_, _, _, _, e, h⟩ => h ▸ .mk e⟩

/-! ## 3. The four theories -/

def Theory (G : RCtx) (unary binary : Bool) : RF → Prop := fun w =>
  BC G w ∨ (unary = true ∧ Red G w) ∨ (binary = true ∧ Red2 G w)
abbrev ThA (G : RCtx) := Theory G false false
abbrev ThB (G : RCtx) := Theory G true false
abbrev ThC (G : RCtx) := Theory G false true
abbrev ThD (G : RCtx) := Theory G true true

/-- A has no axiom of reducibility: its axioms are those of comprehension. -/
theorem thA_iff {w : RF} : ThA G w ↔ BC G w := by simp [Theory]

theorem theory_mono {u b u' b' : Bool} (h : u = true → u' = true) (k : b = true → b' = true) {w : RF}
    (d : RTrace G (Theory G u b) w) : RTrace G (Theory G u' b') w :=
  d.mono fun _ a => a.imp id (Or.imp (And.imp_left h) (And.imp_left k))
theorem A_to_B {w : RF} (d : RTrace G (ThA G) w) : RTrace G (ThB G) w := theory_mono (by simp) (by simp) d
theorem A_to_C {w : RF} (d : RTrace G (ThA G) w) : RTrace G (ThC G) w := theory_mono (by simp) (by simp) d
theorem B_to_D {w : RF} (d : RTrace G (ThB G) w) : RTrace G (ThD G) w := theory_mono (by simp) (by simp) d
theorem C_to_D {w : RF} (d : RTrace G (ThC G) w) : RTrace G (ThD G) w := theory_mono (by simp) (by simp) d

/-! ## 4. Typing: every theorem of every theory is a typed formula -/

/-- Typing of the shape of comprehension needs no condition on the order of p. -/
theorem comp_typed {a : RTy} {n : Nat} {p : RF} (wf : WF (one a n)) (ty : RTyped G (rpush a rnil) p) : Ok G (comp a n p) := by
  have wa : WF a := wf.1.1
  have l : RTyped G (rpush a (rpush (one a n) rnil)) (rapply (under weak) p) := rtyped_apply (rmaps_under (weak_rmaps _ _) a) ty
  have r : RTyped G (rpush a (rpush (one a n) rnil)) (.atom (app (bound 1) (bound 0))) := ⟨n, .ap (.idx rfl) (.idx rfl)⟩
  exact ⟨wf, wa, ⟨l, r⟩, r, l⟩
theorem comp_ok {a : RTy} {n : Nat} {p : RF} (h : Admissible G a n p) : Ok G (comp a n p) := comp_typed h.wf h.ty
theorem comp2_ok {a b : RTy} {n : Nat} {p : RF} (h : Admissible2 G a b n p) : Ok G (comp2 a b n p) := by
  have l : RTyped G (rpush b (rpush a (rpush (two a b n) rnil))) (rapply (under (under weak)) p) :=
    rtyped_apply (rmaps_under (rmaps_under (weak_rmaps _ _) a) b) h.ty
  have r : RTyped G (rpush b (rpush a (rpush (two a b n) rnil))) (.atom (app (app (bound 2) (bound 1)) (bound 0))) :=
    ⟨n, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩
  exact ⟨h.wf, h.wf.1.1, h.wf.1.2.1, ⟨l, r⟩, r, l⟩

theorem theory_ok (hG : WFC G) {u b : Bool} {w : RF} (h : Theory G u b w) : Ok G w := by
  rcases h with (⟨⟨h⟩⟩ | ⟨⟨h⟩⟩) | ⟨_, ⟨h⟩⟩ | ⟨_, ⟨h⟩⟩
  · exact comp_ok h
  · exact comp2_ok h
  · exact pm121_typed (hG _ _ h).1.1 h
  · exact pm1211_typed (hG _ _ h).1.1 (hG _ _ h).1.2.1 h

theorem close_maps {y : Nat} {a : RTy} (hy : G y = some a) (B : RCtx) : RMaps (closeA y) G B (rpush a B) where
  names z b e := by
    by_cases h : z = y
    · subst h; rw [hy] at e; cases e; simp only [closeA, ite_true]; exact .idx rfl
    · simp only [closeA, h, ite_false]; exact .var e
  indices _ _ e := .idx e

/-- **Every theorem is typed**, provided the declared types are well formed and
    the added axioms are typed. In particular no rule lowers an order. -/
theorem trace_ok (hG : WFC G) (hAx : ∀ w, Ax w → Ok G w) {w : RF} (d : RTrace G Ax w) : Ok G w := by
  induction d with
  | taut h => exact ⟨⟨h, h⟩, h⟩
  | add h k => exact ⟨k, h, k⟩
  | perm h k => exact ⟨⟨h, k⟩, k, h⟩
  | assoc h k l => exact ⟨⟨h, k, l⟩, k, h, l⟩
  | sum h k l => exact ⟨⟨k, l⟩, ⟨h, k⟩, h, l⟩
  | mp _ _ _ ih => exact ih.2
  | inst e k => exact ⟨⟨hG _ _ e, k⟩, rat_ok e k⟩
  | exI e k => exact ⟨rat_ok e k, hG _ _ e, k⟩
  | dist w k l => exact ⟨⟨w, shift_ok k, l⟩, k, w, l⟩
  | exDef w k => exact ⟨⟨w, k⟩, w, k⟩
  | gen e _ ih => exact ⟨hG _ _ e, rtyped_apply (close_maps e _) ih⟩
  | ax h => exact hAx _ h

/-! ## 5. Substitution and generalization -/

/-- Replacing the function name by another of the same type gives an instance. -/
theorem pm121_rename {s : Action} {a : RTy} {y z : Nat} (h : s.name y = free z) : rapply s (pm121 a y) = pm121 a z := by
  simp [rapply, act, under, h, ren, liftT]
theorem pm1211_rename {s : Action} {a b : RTy} {y z : Nat} (h : s.name y = free z) : rapply s (pm1211 a b y) = pm1211 a b z := by
  simp [pm1211, rapply, act, under, h, ren, liftT]

/-- ∗12·1 generalized on φ, for each source order n separately. -/
theorem pm121_all {a : RTy} {n y : Nat} (h : G y = some (one a n)) : RTrace G (ThB G) (rgen y (one a n) (pm121 a y)) :=
  .gen h (.ax (.inr (.inl ⟨rfl, .mk h⟩)))
theorem pm1211_all {a b : RTy} {n y : Nat} (h : G y = some (two a b n)) : RTrace G (ThC G) (rgen y (two a b n) (pm1211 a b y)) :=
  .gen h (.ax (.inr (.inr ⟨rfl, .mk h⟩)))

/-! ## 6. Coextension -/

/-- (x)(P x ≡ Q x), P and Q names. -/
abbrev coext (a : RTy) (y z : Nat) : RF := .all a (.iff (.atom (app (free y) (bound 0))) (.atom (app (free z) (bound 0))))

theorem coext_ok {a : RTy} {y z n m : Nat} (wa : WF a) (hy : G y = some (one a n)) (hz : G z = some (one a m)) : Ok G (coext a y z) := by
  have l : RTyped G (rpush a rnil) (.atom (app (free y) (bound 0))) := ⟨n, .ap (.var hy) (.idx rfl)⟩
  have r : RTyped G (rpush a rnil) (.atom (app (free z) (bound 0))) := ⟨m, .ap (.var hz) (.idx rfl)⟩
  exact ⟨wa, ⟨l, r⟩, r, l⟩

/-- **Reducibility for expressions.** In theory B every typed matrix p of any
    order has a predicative function coextensive with it: comprehension gives a
    function of p's own order, ∗12·1 a predicative one coextensive with that. -/
theorem expression_reduces {a : RTy} {p : RF} {n : Nat} (hp : Admissible G a n p) (sa : Sup G a)
    (sf : Sup G (one a n)) (sg : Sup G (one a (order a + 1))) : RTrace G (ThB G) (comp a (order a + 1) p) := by
  have wa : WF a := hp.wf.1.1
  have wg : WF (one a (order a + 1)) := ⟨⟨wa, trivial⟩, by show max (order a) 0 < _; omega⟩
  obtain ⟨f, f1, hf⟩ := sf (top p)
  obtain ⟨g, g1, hg⟩ := sg (f + 1)
  obtain ⟨x, x1, hx⟩ := sa (g + 1)
  have fp : ¬ mentions f p := top_fresh f1
  have gp : ¬ mentions g p := top_fresh (by omega)
  have xp : ¬ mentions x p := top_fresh (by omega)
  let A : RF := .all a (.iff p (.atom (app (free f) (bound 0))))
  let B : RF := coext a f g
  let R : RF := .all a (.iff p (.atom (app (free g) (bound 0))))
  let W : RF := comp a (order a + 1) p
  have at1 : ∀ {z m : Nat}, G z = some (one a m) → RTyped G (rpush a rnil) (.atom (app (free z) (bound 0))) := fun h => ⟨_, .ap (.var h) (.idx rfl)⟩
  have tA : RTyped G (rpush a rnil) (.iff p (.atom (app (free f) (bound 0)))) := ⟨⟨hp.ty, at1 hf⟩, at1 hf, hp.ty⟩
  have tR : RTyped G (rpush a rnil) (.iff p (.atom (app (free g) (bound 0)))) := ⟨⟨hp.ty, at1 hg⟩, at1 hg, hp.ty⟩
  have oA : Ok G A := ⟨wa, tA⟩
  have oB : Ok G B := coext_ok wa hf hg
  have oR : Ok G R := ⟨wa, tR⟩
  have oW : Ok G W := comp_typed wg hp.ty
  -- opening the schema's witness gives back p: the lift is undone
  have undo : ∀ z, rapply (under (openA (free z))) (rapply (under weak) p) = p := fun z =>
    away_rf (y := top p) (s := under weak) (d := under (openA (free z)))
      (away_under ⟨fun _ _ => rfl, fun _ => rfl⟩) (top_fresh (Nat.le_refl _))
  have op : ∀ z, rat z (.all a (.iff (rapply (under weak) p) (.atom (app (bound 1) (bound 0))))) =
      .all a (.iff p (.atom (app (free z) (bound 0)))) := fun z => by
    show RF.bind univ a (.iff (rapply (under (openA (free z))) (rapply (under weak) p)) _) = _
    rw [undo z]; rfl
  have oP : Ok G (rat x p) := rat_ok hx hp.ty
  have oF : Ok G (.atom (app (free f) (free x))) := ⟨_, .ap (.var hf) (.var hx)⟩
  have oG : Ok G (.atom (app (free g) (free x))) := ⟨_, .ap (.var hg) (.var hx)⟩
  have i1 : RTrace G (ThB G) (.imp A (.iff (rat x p) (.atom (app (free f) (free x))))) := .inst hx tA
  have i2 : RTrace G (ThB G) (.imp B (.iff (.atom (app (free f) (free x))) (.atom (app (free g) (free x))))) := .inst hx oB.2
  have k1 : RTrace G (ThB G) (.imp (.conj A B) (.iff (rat x p) (.atom (app (free g) (free x))))) :=
    .mp i2 (.mp i1 (tautL [A, B, rat x p, .atom (app (free f) (free x)), .atom (app (free g) (free x))]
      (.i (.i (.v 0) (.e (.v 2) (.v 3))) (.i (.i (.v 1) (.e (.v 3) (.v 4))) (.i (.c (.v 0) (.v 1)) (.e (.v 2) (.v 4)))))
      (by oks) oA (by table)))
  have ne : x ≠ f ∧ x ≠ g := ⟨by omega, by omega⟩
  have k2 : RTrace G (ThB G) (.imp (.conj A B) R) :=
    gen_imp hx wa ⟨oA, oB⟩ tR (by simp [A, B, mentions, FV, xp, ne.1.symm, ne.2.symm]) (by simp [mentions, FV, xp, ne.2.symm]) k1
  have k3 : RTrace G (ThB G) (.imp R W) := by
    have := RTrace.exI (G := G) (Ax := ThB G) hg oW.2
    rwa [op g] at this
  have k4 : RTrace G (ThB G) (.imp B (.imp A W)) :=
    .mp k3 (.mp k2 (tautL [A, B, R, W] (.i (.i (.c (.v 0) (.v 1)) (.v 2)) (.i (.i (.v 2) (.v 3)) (.i (.v 1) (.i (.v 0) (.v 3)))))
      (by oks) oA (by table)))
  have r1 : RTrace G (ThB G) (red a f) := .ax (.inr (.inl ⟨rfl, .mk hf⟩))
  have ng : g ≠ f := by omega
  have k5 : RTrace G (ThB G) (.imp A W) := .mp r1 (ex_elim hg wg ⟨oA, oW⟩ (pm121_typed wa hf).2
    (by
      have : ¬ mentions g (rapply (under weak) p) := by
        intro o; apply gp
        exact (mentions_lift p).mp o
      simp [A, W, mentions, FV, gp, ng.symm, this])
    (by simp [mentions, FV, ng.symm]) k4)
  have c1 : RTrace G (ThB G) (comp a n p) := .ax (.inl (.inl (.mk hp)))
  have k6 : RTrace G (ThB G) (.imp (rat f (.all a (.iff (rapply (under weak) p) (.atom (app (bound 1) (bound 0)))))) W) := by
    rw [op f]; exact k5
  have lf : ¬ mentions f (rapply (under weak) p) := fun o => fp ((mentions_lift p).mp o)
  exact .mp c1 (ex_elim hf hp.wf oW (comp_ok hp).2 (by simp [mentions, FV, lf]) (by simp [mentions, FV, lf]) k6)

/-! ## 7. Unary from binary reducibility

∗12·11 at φ(x, y) := ψx gives f!(x, y) with ψx ≡ f!(x, y); on the diagonal
f!(x, x) is a matrix in x of the predicative order, and comprehension for one
argument gives g! with ψx ≡ g!x. Comprehension for two arguments is used to form
φ, comprehension for one argument to form g. -/

theorem two_wf {a : RTy} {n : Nat} (h : WF (one a n)) : WF (two a a n) :=
  ⟨⟨h.1.1, h.1.1, trivial⟩, by have := h.2; show max (order a) (max (order a) 0) < n; simp [maxOrder] at this ⊢; omega⟩

theorem unary_from_binary {a : RTy} {y n : Nat} (hG : WFC G) (hy : G y = some (one a n)) (sa : Sup G a)
    (s2 : Sup G (two a a n)) (s2' : Sup G (two a a (max (order a) (order a) + 1))) (s1 : Sup G (one a (order a + 1))) :
    RTrace G (ThC G) (pm121 a y) := by
  have wy := hG _ _ hy
  have wa : WF a := wy.1.1
  have lt : order a < n := argument_below a .nil n wy
  obtain ⟨z, z1, hz⟩ := s2 (y + 1)
  obtain ⟨w, w1, hw⟩ := s2' (z + 1)
  obtain ⟨v, v1, hv⟩ := s1 (w + 1)
  obtain ⟨x, x1, hx⟩ := sa (v + 1)
  let P1 : RF := .atom (app (free y) (bound 1))
  let M (z : Nat) : RF := .atom (app (app (free z) (bound 1)) (bound 0))
  let Dg : RF := .atom (app (app (free w) (bound 0)) (bound 0))
  let Vb : RF := .atom (app (free v) (bound 0))
  let Yb : RF := .atom (app (free y) (bound 0))
  let A1 : RF := .all a (.all a (.iff P1 (M z)))
  let A2 : RF := .all a (.all a (.iff (M z) (M w)))
  let A3 : RF := .all a (.iff Dg Vb)
  let R : RF := .all a (.iff Yb Vb)
  let W : RF := pm121 a y
  have tP : RTyped G (rpush a (rpush a rnil)) P1 := ⟨n, .ap (.var hy) (.idx rfl)⟩
  have tM : ∀ {z m}, G z = some (two a a m) → RTyped G (rpush a (rpush a rnil)) (M z) := fun h =>
    ⟨_, .ap (.ap (.var h) (.idx rfl)) (.idx rfl)⟩
  have tD : RTyped G (rpush a rnil) Dg := ⟨_, .ap (.ap (.var hw) (.idx rfl)) (.idx rfl)⟩
  have tV : RTyped G (rpush a rnil) Vb := ⟨_, .ap (.var hv) (.idx rfl)⟩
  have tY : RTyped G (rpush a rnil) Yb := ⟨n, .ap (.var hy) (.idx rfl)⟩
  have o1 : Ok G A1 := ⟨wa, wa, ⟨tP, tM hz⟩, tM hz, tP⟩
  have o2 : Ok G A2 := ⟨wa, wa, ⟨tM hz, tM hw⟩, tM hw, tM hz⟩
  have o3 : Ok G A3 := ⟨wa, ⟨tD, tV⟩, tV, tD⟩
  have oR : Ok G R := ⟨wa, ⟨tY, tV⟩, tV, tY⟩
  have oW : Ok G W := pm121_typed wa hy
  -- the four atoms at the name x
  let p : RF := .atom (app (free y) (free x))
  let q : RF := .atom (app (app (free z) (free x)) (free x))
  let r : RF := .atom (app (app (free w) (free x)) (free x))
  let s : RF := .atom (app (free v) (free x))
  have op : Ok G p := ⟨_, .ap (.var hy) (.var hx)⟩
  have oq : Ok G q := ⟨_, .ap (.ap (.var hz) (.var hx)) (.var hx)⟩
  have or' : Ok G r := ⟨_, .ap (.ap (.var hw) (.var hx)) (.var hx)⟩
  have os : Ok G s := ⟨_, .ap (.var hv) (.var hx)⟩
  have i1 : RTrace G (ThC G) (.imp A1 (.iff p q)) := inst2 hx hx wa wa o1.2.2
  have i2 : RTrace G (ThC G) (.imp A2 (.iff q r)) := inst2 hx hx wa wa o2.2.2
  have i3 : RTrace G (ThC G) (.imp A3 (.iff r s)) := .inst hx o3.2
  have k1 : RTrace G (ThC G) (.imp (.conj A1 (.conj A2 A3)) (.iff p s)) :=
    .mp i3 (.mp i2 (.mp i1 (tautL [A1, A2, A3, p, q, r, s]
      (.i (.i (.v 0) (.e (.v 3) (.v 4))) (.i (.i (.v 1) (.e (.v 4) (.v 5))) (.i (.i (.v 2) (.e (.v 5) (.v 6)))
        (.i (.c (.v 0) (.c (.v 1) (.v 2))) (.e (.v 3) (.v 6)))))) (by oks) op (by table))))
  have ny : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ x ≠ v := ⟨by omega, by omega, by omega, by omega⟩
  have k2 : RTrace G (ThC G) (.imp (.conj A1 (.conj A2 A3)) R) := gen_imp hx wa ⟨o1, o2, o3⟩ oR.2
    (by simp [A1, A2, A3, P1, M, Dg, Vb, mentions, FV, ny.1.symm, ny.2.1.symm, ny.2.2.1.symm, ny.2.2.2.symm])
    (by simp [Yb, Vb, mentions, FV, ny.1.symm, ny.2.2.2.symm]) k1
  have k3 : RTrace G (ThC G) (.imp R W) := RTrace.exI (y := v) hv oW.2
  have k4 : RTrace G (ThC G) (.imp A3 (.imp A2 (.imp A1 W))) :=
    .mp k3 (.mp k2 (tautL [A1, A2, A3, R, W] (.i (.i (.c (.v 0) (.c (.v 1) (.v 2))) (.v 3)) (.i (.i (.v 3) (.v 4))
      (.i (.v 2) (.i (.v 1) (.i (.v 0) (.v 4)))))) (by oks) oW (by table)))
  -- g by comprehension at f!(x, x)
  have ad1 : Admissible G a (order a + 1) Dg := by
    refine ⟨oW.1, tD, ?_⟩
    show max (max (look G w) (order a)) (order a) ≤ _
    simp [look, hw, order]
  have c1 : RTrace G (ThC G) (comp a (order a + 1) Dg) := .ax (.inl (.inl (.mk ad1)))
  have e1 := ex_elim (y := v) (C := .imp A2 (.imp A1 W)) hv oW.1 ⟨o2, o1, oW⟩ (comp_ok ad1).2
    (by have h1 : y ≠ v := by omega
        have h2 : z ≠ v := by omega
        have h3 : w ≠ v := by omega
        simp [A1, A2, W, P1, M, mentions, FV, h1, h2, h3])
    (by have h3 : w ≠ v := by omega
        simp [Dg, mentions, FV, rapply, act, under, weak, ren, h3]) k4
  -- f by ∗12·11
  have b1 : RTrace G (ThC G) (pm1211 a a z) := .ax (.inr (.inr ⟨rfl, .mk hz⟩))
  have e2 := ex_elim (y := w) (C := .imp A1 W) hw (pm1211_typed wa wa hz).1 ⟨o1, oW⟩ (pm1211_typed wa wa hz).2
    (by have h1 : y ≠ w := by omega
        have h2 : z ≠ w := by omega
        simp [A1, W, P1, M, mentions, FV, h1, h2])
    (by have h2 : z ≠ w := by omega
        simp [mentions, FV, h2]) (.mp c1 e1)
  -- φ by comprehension at ψx
  have ad2 : Admissible2 G a a n P1 := by
    refine ⟨two_wf wy, tP, ?_⟩
    show max (look G y) (order a) ≤ n
    simp only [look, hy]
    show max n (order a) ≤ n
    omega
  have c2 : RTrace G (ThC G) (comp2 a a n P1) := .ax (.inl (.inr (.mk ad2)))
  exact .mp c2 (ex_elim (y := z) (C := W) hz (two_wf wy) oW (comp2_ok ad2).2
    (by have h1 : y ≠ z := by omega
        simp [W, mentions, FV, h1])
    (by have h1 : y ≠ z := by omega
        simp [P1, mentions, FV, rapply, act, under, weak, ren, h1]) (.mp b1 e2))

/-! ## 8. A context with names of every type -/

/-- Every type of depth and width at most n, among others. -/
def argsOf (L : List RTy) : Nat → List Args
  | 0 => [.nil]
  | n+1 => .nil :: L.flatMap fun a => (argsOf L n).map (.cons a)
def tys : Nat → List RTy
  | 0 => [.ind]
  | n+1 => .ind :: (argsOf (tys n) n).flatMap fun as => (List.range (n+1)).map (.pred as)

theorem args_mono {L M : List RTy} (h : ∀ a ∈ L, a ∈ M) : ∀ {n m : Nat}, n ≤ m → ∀ as ∈ argsOf L n, as ∈ argsOf M m
  | 0, 0, _, _, h => h
  | 0, _+1, _, _, h => by simp only [argsOf, List.mem_singleton] at h; subst h; exact .head _
  | n+1, m+1, k, as, o => by
    rcases List.mem_cons.mp o with o | o
    · subst o; exact .head _
    · obtain ⟨a, ha, o⟩ := List.mem_flatMap.mp o
      obtain ⟨r, hr, e⟩ := List.mem_map.mp o
      exact .tail _ (List.mem_flatMap.mpr ⟨a, h a ha, List.mem_map.mpr ⟨r, args_mono h (Nat.le_of_succ_le_succ k) r hr, e⟩⟩)
theorem tys_step : ∀ n, ∀ a ∈ tys n, a ∈ tys (n+1)
  | 0, a, h => by simp only [tys, List.mem_singleton] at h; subst h; exact .head _
  | n+1, a, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h; exact .head _
    · obtain ⟨as, h1, h⟩ := List.mem_flatMap.mp h
      obtain ⟨l, h2, e⟩ := List.mem_map.mp h
      refine .tail _ (List.mem_flatMap.mpr ⟨as, args_mono (tys_step n) (Nat.le_succ n) as h1, List.mem_map.mpr ⟨l, ?_, e⟩⟩)
      have := List.mem_range.mp h2; exact List.mem_range.mpr (by omega)
theorem tys_le {n m : Nat} (h : n ≤ m) : ∀ a ∈ tys n, a ∈ tys m := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun a k => tys_step _ a (ih a k)
mutual
theorem tys_all : (a : RTy) → ∃ n, a ∈ tys n
  | .ind => ⟨0, .head _⟩
  | .pred as l => by
    obtain ⟨n, h⟩ := args_all as
    refine ⟨n + l + 1, .tail _ (List.mem_flatMap.mpr ⟨as, ?_, List.mem_map.mpr ⟨l, List.mem_range.mpr (by omega), rfl⟩⟩)⟩
    exact args_mono (tys_le (Nat.le_add_right n l)) (Nat.le_add_right n l) as h
theorem args_all : (as : Args) → ∃ n, as ∈ argsOf (tys n) n
  | .nil => ⟨0, .head _⟩
  | .cons a r => by
    obtain ⟨n, h⟩ := tys_all a
    obtain ⟨m, k⟩ := args_all r
    have e : n + m + 1 = (n + m) + 1 := rfl
    refine ⟨n + m + 1, .tail _ (List.mem_flatMap.mpr ⟨a, tys_le (by omega) a h, List.mem_map.mpr ⟨r, ?_, rfl⟩⟩)⟩
    exact args_mono (tys_le (by omega)) (by omega) r k
end

/-- Read the lists tys n, tys (n+1), … one after the other. -/
def scan : Nat → Nat → Nat → RTy
  | 0, _, _ => .ind
  | k+1, n, y => if h : y < (tys n).length then (tys n)[y] else scan k (n+1) (y - (tys n).length)
theorem tys_pos : ∀ n, 0 < (tys n).length
  | 0 => Nat.zero_lt_one
  | _+1 => Nat.succ_pos _
theorem scan_hits (a : RTy) : ∀ d n, a ∈ tys (n + d) → ∃ y, d ≤ y ∧ ∀ k, y < k → scan k n y = a
  | 0, n, h => by
    obtain ⟨y, hy, e⟩ := List.getElem_of_mem h
    refine ⟨y, Nat.zero_le _, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [scan, Nat.add_zero] at hy e ⊢
    rw [dite_eq_left hy]; exact e
  | d+1, n, h => by
    obtain ⟨y, hy, e⟩ := scan_hits a d (n+1) (by rwa [show n + 1 + d = n + (d + 1) by omega])
    have p := tys_pos n
    refine ⟨y + (tys n).length, by omega, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [scan]
    rw [dite_eq_right (by omega), show y + (tys n).length - (tys n).length = y by omega]
    exact e j (by omega)

/-- The context has names of every well-formed type beyond every bound. -/
def Rich (G : RCtx) : Prop := ∀ a, WF a → Sup G a

open Classical in
/-- A context that is rich and declares well-formed types only. -/
noncomputable def GR : RCtx := fun y => some (if WF (scan (y+1) 0 y) then scan (y+1) 0 y else .ind)
/-- **Certificate**: the hypotheses `WFC G` and `Rich G` can hold together. -/
theorem GR_ok : WFC GR ∧ Rich GR := by
  constructor
  · intro y a h
    simp only [GR, Option.some.injEq] at h
    split at h
    · exact h ▸ ‹_›
    · exact h ▸ trivial
  · intro a w N
    obtain ⟨n, h⟩ := tys_all a
    obtain ⟨y, hy, e⟩ := scan_hits a (n + N) 0 (tys_le (by omega) a h)
    refine ⟨y, by omega, ?_⟩
    simp only [GR]
    rw [e (y+1) (by omega), ite_eq_left w]

/-- **Theories C and D have the same theorems** over a rich context: with
    comprehension for two arguments ∗12·11 gives ∗12·1. -/
theorem D_to_C (hG : WFC G) (rich : Rich G) {w : RF} (d : RTrace G (ThD G) w) : RTrace G (ThC G) w := by
  induction d with
  | taut h => exact .taut h
  | add h k => exact .add h k
  | perm h k => exact .perm h k
  | assoc h k l => exact .assoc h k l
  | sum h k l => exact .sum h k l
  | mp _ _ ih jh => exact .mp ih jh
  | inst e k => exact .inst e k
  | exI e k => exact .exI e k
  | dist w k l => exact .dist w k l
  | exDef w k => exact .exDef w k
  | gen e _ ih => exact .gen e ih
  | ax h =>
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact .ax (.inl h)
    · cases h with
      | @mk a y n hy =>
        have w1 := hG _ _ hy
        have wp : WF (one a (order a + 1)) := ⟨w1.1, by show max (order a) 0 < _; omega⟩
        refine unary_from_binary hG hy (rich _ w1.1.1) (rich _ (two_wf w1)) (rich _ ?_) (rich _ wp)
        rw [Nat.max_self]; exact two_wf wp
    · exact .ax (.inr (.inr ⟨rfl, h⟩))
theorem C_iff_D (hG : WFC G) (rich : Rich G) {w : RF} : RTrace G (ThC G) w ↔ RTrace G (ThD G) w := ⟨C_to_D, D_to_C hG rich⟩

end M3

#print axioms M3.red_family
#print axioms M3.red2_family
#print axioms M3.thA_iff
#print axioms M3.theory_mono
#print axioms M3.A_to_B
#print axioms M3.A_to_C
#print axioms M3.B_to_D
#print axioms M3.C_to_D
#print axioms M3.comp_typed
#print axioms M3.comp_ok
#print axioms M3.comp2_ok
#print axioms M3.theory_ok
#print axioms M3.close_maps
#print axioms M3.trace_ok
#print axioms M3.pm121_rename
#print axioms M3.pm1211_rename
#print axioms M3.pm121_all
#print axioms M3.pm1211_all
#print axioms M3.coext_ok
#print axioms M3.expression_reduces
#print axioms M3.two_wf
#print axioms M3.unary_from_binary
#print axioms M3.args_mono
#print axioms M3.tys_step
#print axioms M3.tys_le
#print axioms M3.tys_all
#print axioms M3.args_all
#print axioms M3.tys_pos
#print axioms M3.scan_hits
#print axioms M3.GR_ok
#print axioms M3.D_to_C
#print axioms M3.C_iff_D
