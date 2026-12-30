import Research.M2.Trace931
import Research.M2.Star9Quantified

/-
CC-123 · ∗9·2 to ∗9·521 in the original calculus `Trace` at quantified matrices.
Experimental, AI-drafted, pending review by Codex. M2 is not changed.

The matrices φ, ψ are arbitrary admissible formulas, with quantifiers at any place. The
letters p, q, r of ∗9·25 and ∗9·32–∗9·521 are elementary, as they are in PM ∗9.
Names follow `Star9Quantified`, where the same entries are proved in `XTrace` (there p, q,
r may be quantified as well).

∗9·21, ∗9·22: in the order that `Trace` forces, (x). φx ⊃ ψx .⊃: (x).φx .⊃. (x).ψx is
(b):(∃x) . ∼(φx ⊃ ψx) ∨ (∃a) . φa ⊃ ψb. At x = b this is ∗9·1 itself, at the matrix
φâ ⊃ ψb. So no quantifier of φ or ψ has to be moved, and the obstruction of
`Obstruction921.lean`, which arises when they are moved, is avoided.

∗9·23–∗9·25, ∗9·32–∗9·521 : one letter, B, is quantified, and it stands once on each side
of one ⊃, or once only (`pair`, `single`). The first quantifier of B comes out as ∀ on one
side and ∃ on the other, and `Trace` puts ∀ first.
-/
namespace M2.SectionB.TRules
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10
open Principia.Formula

variable {G : Ctx} {a b c p q r u v w : F} {x y z : Nat}

/-! ## ∗9·21 and ∗9·22, for all matrices -/

section
variable (sup : GenX.Supply G)
include sup

omit sup in
/-- The common part: (b):(∃x) . ∼(φx ⊃ ψx) ∨ (∃a) . φa ⊃ ψb, from ∗9·1. -/
theorem core (hz : G z = some .ind) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) :
    Tr G (ex (disj (.neg (u ⇒ v)) (shift (ex (disj (.neg u) (shift (at' z v))))))) := by
  have bW : Body G (disj (.neg u) (shift (at' z v))) := hu.neg.disj (Body.shift (hv.at' hz))
  refine exi hz ((hu.neg.disj hv).neg.disj (Body.shift (Fine.bind exist bW (.inl ou)))) ?_
  have e1 : at' z (disj (.neg (u ⇒ v)) (shift (ex (disj (.neg u) (shift (at' z v)))))) =
      (at' z (disj (.neg u) (shift (at' z v))) ⇒ ex (disj (.neg u) (shift (at' z v)))) := by
    show disj (.neg (disj (.neg (at' z u)) (at' z v))) (at' z (shift _)) = disj (.neg (disj (.neg (at' z u)) (at' z (shift (at' z v))))) _
    rw [show at' z (shift (ex (disj (.neg u) (shift (at' z v))))) = _ from open_shift _ _, show at' z (shift (at' z v)) = at' z v from open_shift _ _]
  rw [e1]; exact .pm91 hz bW.body

/-- **∗9·21 in `Trace`, for all admissible matrices.** -/
theorem trace_921 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    Tr G (every (u ⇒ v) ⇒ every u ⇒ every v) := by
  refine .context (.right (.left (.root .d01))) (.context (.right (.root .d08)) (neg_all ?_))
  obtain ⟨z, hz, f⟩ := sup (disj (ex (disj (insertOuter (.neg u)) (shift v))) (u ⇒ v))
  refine ex_all hz (fun o => f (.inl o)) (fun o => f (.inr o)) (.inr (uses_sh ov)) ?_
  have e : at' z (ex (disj (insertOuter (.neg u)) (shift v))) = ex (disj (.neg u) (shift (at' z v))) := by
    show ex (disj (applyF (under (openA (free z))) (insertOuter (.neg u))) (applyF (under (openA (free z))) (shift v))) = _
    rw [open_sh, open_ins]
  rw [e]; exact core hz hu hv ou
omit sup in
/-- The same core with the roles of φ and ψ exchanged: (a):(∃x) . ∼(φx ⊃ ψx) ∨ (∃b) . φa ⊃ ψb. -/
theorem core' (hz : G z = some .ind) (hu : Body G u) (hv : Body G v) (ov : GenX.Uses 0 v) :
    Tr G (ex (disj (.neg (u ⇒ v)) (shift (ex (disj (shift (.neg (at' z u))) v))))) := by
  have bW : Body G (disj (shift (.neg (at' z u))) v) := (Body.shift (hu.at' hz).neg).disj hv
  refine exi hz ((hu.neg.disj hv).neg.disj (Body.shift (Fine.bind exist bW (.inr ov)))) ?_
  have e1 : at' z (disj (.neg (u ⇒ v)) (shift (ex (disj (shift (.neg (at' z u))) v)))) =
      (at' z (disj (shift (.neg (at' z u))) v) ⇒ ex (disj (shift (.neg (at' z u))) v)) := by
    show disj (.neg (disj (.neg (at' z u)) (at' z v))) (at' z (shift _)) = disj (.neg (disj (at' z (shift (.neg (at' z u)))) (at' z v))) _
    rw [show at' z (shift (ex (disj (shift (.neg (at' z u))) v))) = _ from open_shift _ _, show at' z (shift (.neg (at' z u))) = .neg (at' z u) from open_shift _ _]
  rw [e1]; exact .pm91 hz bW.body
/-- **∗9·22 in `Trace`, for all admissible matrices.** -/
theorem trace_922 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    Tr G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := by
  refine .context (.right (.left (.root .d02))) (.context (.right (.root .d07)) (neg_all ?_))
  obtain ⟨z, hz, f⟩ := sup (disj (ex (disj (shift (.neg u)) (insertOuter v))) (u ⇒ v))
  refine ex_all hz (fun o => f (.inl o)) (fun o => f (.inr o)) (.inl (uses_sh (n := 0) (p := .neg u) ou)) ?_
  have e : at' z (ex (disj (shift (.neg u)) (insertOuter v))) = ex (disj (shift (.neg (at' z u))) v) := by
    show ex (disj (applyF (under (openA (free z))) (shift (.neg u))) (applyF (under (openA (free z))) (insertOuter v))) = _
    rw [open_sh, open_ins]; rfl
  rw [e]; exact core' hz hu hv ov
end

/-! ## The first quantifier of a formula, by the steps of `Trace` -/

inductive ASteps : F → F → Prop
  | refl (u : F) : ASteps u u
  | step {u w z : F} : AtStep u w → ASteps w z → ASteps u z
theorem ASteps.trans (s : ASteps u v) (t : ASteps v w) : ASteps u w := by
  induction s with
  | refl => exact t
  | step e _ ih => exact .step e (ih t)
theorem ASteps.map {f : F → F} (h : ∀ {u w}, AtStep u w → AtStep (f u) (f w)) (s : ASteps u v) : ASteps (f u) (f v) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (h e) ih
theorem ASteps.fold (s : ASteps u v) (h : Tr G v) : Tr G u := by
  induction s with
  | refl => exact h
  | step e _ ih => exact .context e (ih h)
theorem ASteps.ready (s : ASteps u v) (h : Ready G u) : Ready G v := by
  induction s with
  | refl => exact h
  | step e _ ih => exact ih (step_ready e h.1 h.2)

/-- Every admissible formula with a quantifier begins with one, after steps that `Trace` has. -/
theorem first (p : F) (g : Good p) (h : 0 < qc p) : ∃ q w, ASteps p (.bind q .ind w) ∧ Good (.bind q .ind w) ∧ qc w + 1 = qc p := by
  induction p with
  | atom => exact absurd h (Nat.lt_irrefl 0)
  | neg p ih =>
    obtain ⟨q, w, s, gw, e⟩ := ih ⟨g.adm, g.nonvac, g.ind⟩ h
    cases q with
    | univ => exact ⟨exist, .neg w, (s.map .negative).trans (.step (.root .d01) (.refl _)), ⟨gw.adm, gw.nonvac, gw.ind⟩, e⟩
    | exist => exact ⟨univ, .neg w, (s.map .negative).trans (.step (.root .d02) (.refl _)), ⟨gw.adm, gw.nonvac, gw.ind⟩, e⟩
  | bind q k w =>
    have hk : k = .ind := g.ind.1
    subst hk; exact ⟨q, w, .refl _, g, rfl⟩
  | disj a b ih jh =>
    have ga : Good a := ⟨g.adm.1, g.nonvac.1, g.ind.1⟩
    have gb : Good b := ⟨g.adm.2, g.nonvac.2, g.ind.2⟩
    have hs : ∀ {c : F}, Good c → Good (shift c) := fun h => ⟨adm_apply h.adm plainAct_weak, nonvac_apply h.nonvac _, ind_apply h.ind _⟩
    have hab : 0 < qc a + qc b := h
    show ∃ q w, ASteps (disj a b) (.bind q .ind w) ∧ _ ∧ qc w + 1 = qc a + qc b
    rcases Nat.eq_zero_or_pos (qc a) with ea | pa
    · obtain ⟨q, w, s, gw, e⟩ := jh gb (by omega)
      have la := plain_of ea ga.adm
      refine ⟨q, disj (shift a) w, (s.map .right).trans (.step ?_ (.refl _)), ⟨⟨(hs ga).adm, gw.adm⟩, ⟨.inr gw.nonvac.1, (hs ga).nonvac, gw.nonvac.2⟩, rfl, (hs ga).ind, gw.ind.2⟩, ?_⟩
      · cases q with
        | univ => exact .root (.d04 la)
        | exist => exact .root (.d06 la)
      · show qc (shift a) + qc w + 1 = _; rw [qc_apply]; omega
    · obtain ⟨q, w, s, gw, e⟩ := ih ga pa
      rcases Nat.eq_zero_or_pos (qc b) with eb | pb
      · have lb := plain_of eb gb.adm
        refine ⟨q, disj w (shift b), (s.map .left).trans (.step ?_ (.refl _)), ⟨⟨gw.adm, (hs gb).adm⟩, ⟨.inl gw.nonvac.1, gw.nonvac.2, (hs gb).nonvac⟩, rfl, gw.ind.2, (hs gb).ind⟩, ?_⟩
        · cases q with
          | univ => exact .root (.d03 lb)
          | exist => exact .root (.d05 lb)
        · show qc w + qc (shift b) + 1 = _; rw [qc_apply]; omega
      · obtain ⟨k, t, s', gt, e'⟩ := jh gb pb
        have s2 : ASteps (disj a b) (disj (.bind q .ind w) (.bind k .ind t)) := (s.map .left).trans (s'.map .right)
        have same : ∀ q', AtStep (disj (.bind q' .ind w) (.bind q' .ind t)) (.bind q' .ind (disj w (shift (.bind q' .ind t)))) := fun q' => by
          cases q' with
          | univ => exact .bothUniv
          | exist => exact .bothExist
        have mixed : ∀ {m n : F}, Good (.bind univ .ind m) → Good (.bind exist .ind n) →
            Good (every (ex (disj (shift m) (insertOuter n)))) ∧ Good (every (ex (disj (insertOuter n) (shift m)))) := fun {m n} hm hn => by
          have am := adm_apply (p := m) hm.adm plainAct_weak; have an := adm_apply (p := n) hn.adm (plainAct_under plainAct_weak)
          have vm := nonvac_apply hm.nonvac.2 weak; have vn := nonvac_apply hn.nonvac.2 (under weak)
          have im := ind_apply hm.ind.2 weak; have jn := ind_apply hn.ind.2 (under weak)
          have um : GenX.Uses 1 (shift m) := uses_sh hm.nonvac.1
          have un : GenX.Uses 0 (insertOuter n) := uses_apply hn.nonvac.1 rfl
          exact ⟨⟨⟨am, an⟩, ⟨.inl um, .inr un, vm, vn⟩, rfl, rfl, im, jn⟩, ⟨⟨an, am⟩, ⟨.inr um, .inl un, vn, vm⟩, rfl, rfl, jn, im⟩⟩
        have qs : ∀ q', Good (.bind q' .ind w) → Good (.bind q' .ind t) → Good (.bind q' .ind (disj w (shift (.bind q' .ind t)))) := fun q' h1 h2 =>
          have g2 := hs h2
          ⟨⟨h1.adm, g2.adm⟩, ⟨.inl h1.nonvac.1, h1.nonvac.2, g2.nonvac⟩, rfl, h1.ind.2, g2.ind⟩
        have cn : ∀ q', qc (disj w (shift (.bind q' .ind t))) + 1 = qc a + qc b := fun q' => by
          show qc w + qc (shift (.bind q' .ind t)) + 1 = _
          rw [qc_apply]; show qc w + (qc t + 1) + 1 = _; omega
        cases q <;> cases k
        · exact ⟨univ, _, s2.trans (.step (same univ) (.refl _)), qs univ gw gt, cn univ⟩
        · refine ⟨univ, _, s2.trans (.step (.root .d07) (.refl _)), (mixed gw gt).1, ?_⟩
          show qc (shift w) + qc (insertOuter t) + 1 + 1 = _; rw [qc_apply, qc_apply]; omega
        · refine ⟨univ, _, s2.trans (.step (.root .d08) (.refl _)), (mixed gt gw).2, ?_⟩
          show qc (insertOuter w) + qc (shift t) + 1 + 1 = _; rw [qc_apply, qc_apply]; omega
        · exact ⟨exist, _, s2.trans (.step (same exist) (.refl _)), qs exist gw gt, cn exist⟩

/-! ## A formula with one place for a quantified letter -/

/-- A place among elementary formulas. -/
inductive Hole
  | here | neg (C : Hole) | left (C : Hole) (p : F) | right (p : F) (C : Hole)
namespace Hole
def put : Hole → F → F
  | here, b => b
  | neg C, b => .neg (C.put b)
  | left C p, b => disj (C.put b) p
  | right p C, b => disj p (C.put b)
/-- The quantifier at the front, when the letter begins with q. -/
def out : Hole → Q → Q
  | here, q => q
  | neg C, q => flipQ (C.out q)
  | left C _, q => C.out q
  | right _ C, q => C.out q
def Ok (G : Ctx) : Hole → Prop
  | here => True
  | neg C => C.Ok G
  | left C p => C.Ok G ∧ PF G p
  | right p C => PF G p ∧ C.Ok G
def up : Hole → Hole
  | here => here
  | neg C => neg C.up
  | left C p => left C.up (shift p)
  | right p C => right (shift p) C.up
theorem step {C : Hole} (h : AtStep u w) : AtStep (C.put u) (C.put w) := by
  induction C with
  | here => exact h
  | neg _ ih => exact .negative ih
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih
theorem pull : ∀ {C : Hole} {q : Q} {w : F}, C.Ok G → ASteps (C.put (.bind q .ind w)) (.bind (C.out q) .ind (C.up.put w))
  | here, _, _, _ => .refl _
  | neg C, q, w, h => ((pull (C := C) h).map .negative).trans <| by
      cases e : C.out q with
      | univ => rw [show (neg C).out q = exist from congrArg flipQ e]; exact .step (.root .d01) (.refl _)
      | exist => rw [show (neg C).out q = univ from congrArg flipQ e]; exact .step (.root .d02) (.refl _)
  | left C p, q, w, h => ((pull (C := C) h.1).map .left).trans <| by
      show ASteps _ (.bind (C.out q) .ind _)
      cases C.out q with
      | univ => exact .step (.root (.d03 h.2.plain)) (.refl _)
      | exist => exact .step (.root (.d05 h.2.plain)) (.refl _)
  | right p C, q, w, h => ((pull (C := C) h.2).map .right).trans <| by
      show ASteps _ (.bind (C.out q) .ind _)
      cases C.out q with
      | univ => exact .step (.root (.d04 h.1.plain)) (.refl _)
      | exist => exact .step (.root (.d06 h.1.plain)) (.refl _)
theorem at_up : ∀ (C : Hole) (w : F), at' z (C.up.put w) = C.put (at' z w)
  | here, _ => rfl
  | neg C, w => congrArg F.neg (at_up C w)
  | left C p, w => by show disj (at' z (C.up.put w)) (at' z (shift p)) = _; rw [at_up C w, show at' z (shift p) = p from open_shift _ _]; rfl
  | right p C, w => by show disj (at' z (shift p)) (at' z (C.up.put w)) = _; rw [at_up C w, show at' z (shift p) = p from open_shift _ _]; rfl
theorem body_up : ∀ {C : Hole}, C.Ok G → Body G w → Body G (C.up.put w)
  | here, _, h => h
  | neg C, k, h => (body_up (C := C) k h).neg
  | left _ _, k, h => (body_up k.1 h).disj (Body.shift k.2.fine)
  | right _ _, k, h => (Body.shift k.1.fine).disj (body_up k.2 h)
theorem uses_up : ∀ {C : Hole}, GenX.Uses 0 w → GenX.Uses 0 (C.up.put w)
  | here, h => h
  | neg C, h => uses_up (C := C) h
  | left _ _, h => .inl (uses_up h)
  | right _ _, h => .inr (uses_up h)
theorem occ_up : ∀ {C : Hole}, Occurs z (C.up.put w) → Occurs z (C.put w)
  | here, h => h
  | neg C, h => occ_up (C := C) h
  | left _ _, h => h.elim (fun o => .inl (occ_up o)) fun o => .inr (occ_sh.mp o)
  | right _ _, h => h.elim (fun o => .inl (occ_sh.mp o)) fun o => .inr (occ_up o)
theorem put_pf : ∀ {C : Hole}, C.Ok G → PF G p → PF G (C.put p)
  | here, _, h => h
  | neg C, k, h => (put_pf (C := C) k h).neg
  | left _ _, k, h => (put_pf k.1 h).disj k.2
  | right _ _, k, h => k.1.disj (put_pf k.2 h)
/-- ∗9·13 at a place where a universal quantifier comes out universal. -/
theorem gen_in {C : Hole} {q : Q} (k : C.Ok G) (e : C.out q = univ) (hz : G z = some .ind) (f : ¬ Occurs z (C.put w)) (o : GenX.Uses 0 w)
    (h : Tr G (C.put (at' z w))) : Tr G (C.put (.bind q .ind w)) := by
  refine (pull k).fold ?_
  rw [e]; exact gen hz (f ∘ occ_up) (uses_up o) (by rw [at_up]; exact h)
/-- ∗9·1 at a place where the quantifier comes out existential. -/
theorem exi_in {C : Hole} {q : Q} (k : C.Ok G) (e : C.out q = exist) (hy : G y = some .ind) (hw : Body G w)
    (h : Tr G (C.put (at' y w))) : Tr G (C.put (.bind q .ind w)) := by
  refine (pull k).fold ?_
  rw [e]; exact exi hy (body_up k hw) (by rw [at_up]; exact h)
end Hole

section
variable (sup : GenX.Supply G)
include sup

omit sup in
theorem fine_first (h : Fine G p) (g : 0 < qc p) : ∃ q w, ASteps p (.bind q .ind w) ∧ Fine G (.bind q .ind w) ∧ qc w + 1 = qc p := by
  obtain ⟨q, w, s, gw, e⟩ := first p h.good g
  exact ⟨q, w, s, ⟨s.ready h.ready, gw⟩, e⟩

/-- **A scheme with one place for B** holds at every admissible B if it holds at elementary B. -/
theorem single {C : Hole} (k : C.Ok G) (t : ∀ p, PF G p → Tr G (C.put p)) : ∀ n p, qc p ≤ n → Fine G p → Tr G (C.put p) := by
  intro n
  induction n with
  | zero => exact fun p h o => t p ⟨o, plain_of (Nat.le_zero.mp h) o.good.adm⟩
  | succ n ih =>
    intro p h o
    rcases Nat.eq_zero_or_pos (qc p) with e | e
    · exact t p ⟨o, plain_of e o.good.adm⟩
    obtain ⟨q, w, s, fw, c⟩ := fine_first o e
    refine (s.map (f := C.put) Hole.step).fold ?_
    have ⟨hw, ow⟩ := body_of fw
    obtain ⟨z, hz, f⟩ := sup (C.put w)
    have r := ih (at' z w) (by rw [qc_apply]; omega) (hw.at' hz)
    cases e : C.out q with
    | univ => exact Hole.gen_in k e hz f ow r
    | exist => exact Hole.exi_in k e hz hw r

/-- **A scheme with two places for B**, C and D, one on each side of a disjunction that
    stands at E, holds at every admissible B if it holds at elementary B; provided that B
    is positive at one place and negative at the other, and E is positive. -/
theorem pair {E C D : Hole} (kE : E.Ok G) (kC : C.Ok G) (kD : D.Ok G) (eE : ∀ q, E.out q = q) (ne : ∀ q, D.out q = flipQ (C.out q))
    (t : ∀ p, PF G p → Tr G (E.put (disj (C.put p) (D.put p)))) : ∀ n p, qc p ≤ n → Fine G p → Tr G (E.put (disj (C.put p) (D.put p))) := by
  intro n
  induction n with
  | zero => exact fun p h o => t p ⟨o, plain_of (Nat.le_zero.mp h) o.good.adm⟩
  | succ n ih =>
    intro p h o
    rcases Nat.eq_zero_or_pos (qc p) with e | e
    · exact t p ⟨o, plain_of e o.good.adm⟩
    obtain ⟨q, w, s, fw, c⟩ := fine_first o e
    have ⟨hw, ow⟩ := body_of fw
    refine (s.map (f := fun b => E.put (disj (C.put b) (D.put p))) fun h => Hole.step (.left (Hole.step h))).fold ?_
    refine (s.map (f := fun b => E.put (disj (C.put (.bind q .ind w)) (D.put b))) fun h => Hole.step (.right (Hole.step h))).fold ?_
    refine ((Hole.pull (q := q) (w := w) kC).map (f := fun b => E.put (disj b (D.put (.bind q .ind w)))) fun h => Hole.step (.left h)).fold ?_
    refine ((Hole.pull (q := q) (w := w) kD).map (f := fun b => E.put (disj (.bind (C.out q) .ind (C.up.put w)) b)) fun h => Hole.step (.right h)).fold ?_
    have bC := Hole.body_up kC hw; have bD := Hole.body_up kD hw
    have oC : GenX.Uses 0 (C.up.put w) := Hole.uses_up ow; have oD : GenX.Uses 0 (D.up.put w) := Hole.uses_up ow
    rw [ne q]
    cases e : C.out q with
    | univ =>
      refine .context (Hole.step (.root .d07)) ?_
      obtain ⟨z, hz, f⟩ := sup (E.put (ex (disj (shift (C.up.put w)) (insertOuter (D.up.put w)))))
      refine Hole.gen_in kE (eE _) hz f (.inl (uses_sh oC)) ?_
      have e1 : at' z (ex (disj (shift (C.up.put w)) (insertOuter (D.up.put w)))) = ex (disj (shift (C.put (at' z w))) (D.up.put w)) := by
        show ex (disj (applyF (under (openA (free z))) (shift _)) (applyF (under (openA (free z))) (insertOuter _))) = _
        rw [open_sh, open_ins, show instantiateF (free z) (C.up.put w) = _ from Hole.at_up C w]
      have fz : Fine G (C.put (at' z w)) := by have := bC.at' hz; rwa [Hole.at_up] at this
      rw [e1]
      refine Hole.exi_in kE (eE _) hz ((Body.shift fz).disj bD) ?_
      have e2 : at' z (disj (shift (C.put (at' z w))) (D.up.put w)) = disj (C.put (at' z w)) (D.put (at' z w)) := by
        show disj (at' z (shift _)) (at' z _) = _
        rw [show at' z (shift (C.put (at' z w))) = _ from open_shift _ _, Hole.at_up]
      rw [e2]; exact ih _ (by rw [qc_apply]; omega) (hw.at' hz)
    | exist =>
      refine .context (Hole.step (.root .d08)) ?_
      obtain ⟨z, hz, f⟩ := sup (E.put (ex (disj (insertOuter (C.up.put w)) (shift (D.up.put w)))))
      refine Hole.gen_in kE (eE _) hz f (.inr (uses_sh oD)) ?_
      have e1 : at' z (ex (disj (insertOuter (C.up.put w)) (shift (D.up.put w)))) = ex (disj (C.up.put w) (shift (D.put (at' z w)))) := by
        show ex (disj (applyF (under (openA (free z))) (insertOuter _)) (applyF (under (openA (free z))) (shift _))) = _
        rw [open_sh, open_ins, show instantiateF (free z) (D.up.put w) = _ from Hole.at_up D w]
      have fz : Fine G (D.put (at' z w)) := by have := bD.at' hz; rwa [Hole.at_up] at this
      rw [e1]
      refine Hole.exi_in kE (eE _) hz (bC.disj (Body.shift fz)) ?_
      have e2 : at' z (disj (C.up.put w) (shift (D.put (at' z w)))) = disj (C.put (at' z w)) (D.put (at' z w)) := by
        show disj (at' z _) (at' z (shift _)) = _
        rw [show at' z (shift (D.put (at' z w))) = _ from open_shift _ _, Hole.at_up]
      rw [e2]; exact ih _ (by rw [qc_apply]; omega) (hw.at' hz)

/-- **∗2·1 (p ⊃ p) in `Trace` at every admissible formula.** -/
theorem trace_id (h : Fine G p) : Tr G (p ⇒ p) :=
  pair sup (E := .here) (C := .neg .here) (D := .here) trivial trivial trivial (fun _ => rfl) (fun q => by cases q <;> rfl)
    (fun _ h => .pm21 h.2 h.1.ready) _ p (Nat.le_refl _) h

/-- **∗9·2 in `Trace`, at every admissible matrix**: (x).φx ⊃ φy. -/
theorem trace_92 (hy : G y = some .ind) (hu : Body G u) (ou : GenX.Uses 0 u) : Tr G (every u ⇒ at' y u) := by
  have key : ∀ n (u : F) (y : Nat), G y = some .ind → Body G u → GenX.Uses 0 u → qc u ≤ n → Tr G (every u ⇒ at' y u) := by
    intro n
    induction n with
    | zero =>
      intro u y hy hu ou h
      exact pm92_derived hy hu.body (inst_plain (plain_of (Nat.le_zero.mp h) hu.good.adm) y)
    | succ n ih =>
      intro u y hy hu ou h
      have fy := hu.at' hy
      rcases Nat.eq_zero_or_pos (qc (at' y u)) with e | e
      · exact pm92_derived hy hu.body (plain_of e fy.good.adm)
      obtain ⟨q, w, s, fw, c⟩ := fine_first fy e
      have ⟨hw, ow⟩ := body_of fw
      refine (s.map (f := fun b => disj (.neg (every u)) b) .right).fold (neg_all ?_)
      have hc : qc w ≤ n := by rw [qc_apply] at c; omega
      cases q with
      | exist =>
        refine ex_ex hy hu.neg fw ?_
        show Tr G (disj (.neg (at' y u)) (ex w))
        exact (s.map (f := fun b => disj (.neg b) (ex w)) fun h => .left (.negative h)).fold (trace_id sup fw)
      | univ =>
        obtain ⟨z, hz, f⟩ := sup (disj w u)
        refine ex_all hz (fun o => f (.inl o)) (fun o => f (.inr o)) ow (exi hy (hu.neg.disj (Body.shift (hw.at' hz))) ?_)
        have e2 : at' y (disj (.neg u) (shift (at' z w))) = disj (.neg (at' y u)) (at' z w) := congrArg (F.disj _) (open_shift _ _)
        rw [e2]
        exact (s.map (f := fun b => disj (.neg b) (at' z w)) fun h => .left (.negative h)).fold (ih w z hz hw ow hc)
  exact key _ u y hy hu ou (Nat.le_refl _)

/-! ## The entries with one quantified letter

First for any admissible B in place of (x).φx or (∃x).φx; P and R are elementary. -/
section
variable (hB : Fine G b) (hP : PF G p) (hR : PF G r)
include hB hP

/-- q ⊃ (B ∨ q), with one quantified letter. -/
theorem t_addB : Tr G (p ⇒ (b ∨' p)) :=
  single sup (C := .right (.neg (p)) (.left (.here) (p))) (⟨(hP).neg, ⟨trivial, hP⟩⟩) (fun q hq => ptaut [p, p, q] hP (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP, hP, hq⟩)
      (.disj (.neg (.var 0)) (.disj (.var 2) (.var 0))) (by table)) _ b (Nat.le_refl _) hB
/-- B ⊃ (p ∨ B), with one quantified letter. -/
theorem t_Badd : Tr G (b ⇒ (p ∨' b)) :=
  pair sup (E := .here) (C := .neg (.here)) (D := .right (p) (.here)) (trivial) (trivial) (⟨hP, trivial⟩) (fun _ => rfl) (fun q => by cases q <;> rfl)
    (fun q hq => ptaut [p, p, q] hP (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP, hP, hq⟩)
      (.disj (.neg (.var 2)) (.disj (.var 0) (.var 2))) (by table)) _ b (Nat.le_refl _) hB
/-- ∗1·4, with one quantified letter. -/
theorem t_perm1 : Tr G ((p ∨' b) ⇒ (b ∨' p)) :=
  pair sup (E := .here) (C := .neg (.right (p) (.here))) (D := .left (.here) (p)) (trivial) (⟨hP, trivial⟩) (⟨trivial, hP⟩) (fun _ => rfl) (fun q => by cases q <;> rfl)
    (fun q hq => ptaut [p, p, q] hP (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP, hP, hq⟩)
      (.disj (.neg (.disj (.var 0) (.var 2))) (.disj (.var 2) (.var 0))) (by table)) _ b (Nat.le_refl _) hB
/-- ∗1·4, with one quantified letter. -/
theorem t_perm2 : Tr G ((b ∨' p) ⇒ (p ∨' b)) :=
  pair sup (E := .here) (C := .neg (.left (.here) (p))) (D := .right (p) (.here)) (trivial) (⟨trivial, hP⟩) (⟨hP, trivial⟩) (fun _ => rfl) (fun q => by cases q <;> rfl)
    (fun q hq => ptaut [p, p, q] hP (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP, hP, hq⟩)
      (.disj (.neg (.disj (.var 2) (.var 0))) (.disj (.var 0) (.var 2))) (by table)) _ b (Nat.le_refl _) hB
include hR in
/-- ∗1·5, with one quantified letter. -/
theorem t_assoc1 : Tr G ((p ∨' (r ∨' b)) ⇒ (r ∨' (p ∨' b))) :=
  pair sup (E := .here) (C := .neg (.right (p) (.right (r) (.here)))) (D := .right (r) (.right (p) (.here))) (trivial) (⟨hP, ⟨hR, trivial⟩⟩) (⟨hR, ⟨hP, trivial⟩⟩) (fun _ => rfl) (fun q => by cases q <;> rfl)
    (fun q hq => ptaut [p, r, q] hP (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP, hR, hq⟩)
      (.disj (.neg (.disj (.var 0) (.disj (.var 1) (.var 2)))) (.disj (.var 1) (.disj (.var 0) (.var 2)))) (by table)) _ b (Nat.le_refl _) hB
include hR in
/-- ∗1·5, with one quantified letter. -/
theorem t_assoc2 : Tr G ((p ∨' (b ∨' r)) ⇒ (b ∨' (p ∨' r))) :=
  pair sup (E := .here) (C := .neg (.right (p) (.left (.here) (r)))) (D := .left (.here) (.disj (p) (r))) (trivial) (⟨hP, ⟨trivial, hR⟩⟩) (⟨trivial, (hP).disj (hR)⟩) (fun _ => rfl) (fun q => by cases q <;> rfl)
    (fun q hq => ptaut [p, r, q] hP (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP, hR, hq⟩)
      (.disj (.neg (.disj (.var 0) (.disj (.var 2) (.var 1)))) (.disj (.var 2) (.disj (.var 0) (.var 1)))) (by table)) _ b (Nat.le_refl _) hB
include hR in
/-- ∗1·5, with one quantified letter. -/
theorem t_assoc3 : Tr G ((b ∨' (p ∨' r)) ⇒ (p ∨' (b ∨' r))) :=
  pair sup (E := .here) (C := .neg (.left (.here) (.disj (p) (r)))) (D := .right (p) (.left (.here) (r))) (trivial) (⟨trivial, (hP).disj (hR)⟩) (⟨hP, ⟨trivial, hR⟩⟩) (fun _ => rfl) (fun q => by cases q <;> rfl)
    (fun q hq => ptaut [p, r, q] hP (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP, hR, hq⟩)
      (.disj (.neg (.disj (.var 2) (.disj (.var 0) (.var 1)))) (.disj (.var 0) (.disj (.var 2) (.var 1)))) (by table)) _ b (Nat.le_refl _) hB
include hR in
/-- ∗1·6, with one quantified letter. -/
theorem t_sum1 : Tr G ((p ⇒ r) ⇒ ((p ∨' b) ⇒ (r ∨' b))) :=
  pair sup (E := .right (.neg (.disj (.neg (p)) (r))) (.here)) (C := .neg (.right (p) (.here))) (D := .right (r) (.here)) (⟨(((hP).neg).disj (hR)).neg, trivial⟩) (⟨hP, trivial⟩) (⟨hR, trivial⟩) (fun _ => rfl) (fun q => by cases q <;> rfl)
    (fun q hq => ptaut [p, r, q] hP (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP, hR, hq⟩)
      (.disj (.neg (.disj (.neg (.var 0)) (.var 1))) (.disj (.neg (.disj (.var 0) (.var 2))) (.disj (.var 1) (.var 2)))) (by table)) _ b (Nat.le_refl _) hB
include hR in
/-- ∗1·6, with one quantified letter. -/
theorem t_sum2 : Tr G ((p ⇒ b) ⇒ ((p ∨' r) ⇒ (b ∨' r))) :=
  pair sup (E := .here) (C := .neg (.right (.neg (p)) (.here))) (D := .right (.neg (.disj (p) (r))) (.left (.here) (r))) (trivial) (⟨(hP).neg, trivial⟩) (⟨((hP).disj (hR)).neg, ⟨trivial, hR⟩⟩) (fun _ => rfl) (fun q => by cases q <;> rfl)
    (fun q hq => ptaut [p, r, q] hP (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP, hR, hq⟩)
      (.disj (.neg (.disj (.neg (.var 0)) (.var 2))) (.disj (.neg (.disj (.var 0) (.var 1))) (.disj (.var 2) (.var 1)))) (by table)) _ b (Nat.le_refl _) hB
include hR in
/-- ∗1·6, with one quantified letter. -/
theorem t_sum3 : Tr G ((b ⇒ p) ⇒ ((b ∨' r) ⇒ (p ∨' r))) :=
  pair sup (E := .here) (C := .neg (.left (.neg (.here)) (p))) (D := .left (.neg (.left (.here) (r))) (.disj (p) (r))) (trivial) (⟨trivial, hP⟩) (⟨⟨trivial, hR⟩, (hP).disj (hR)⟩) (fun _ => rfl) (fun q => by cases q <;> rfl)
    (fun q hq => ptaut [p, r, q] hP (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP, hR, hq⟩)
      (.disj (.neg (.disj (.neg (.var 2)) (.var 0))) (.disj (.neg (.disj (.var 2) (.var 1))) (.disj (.var 0) (.var 1)))) (by table)) _ b (Nat.le_refl _) hB
end

section
variable (hP : PF G p) (hR : PF G r) (hu : Body G u) (ou : GenX.Uses 0 u)
include hu ou
/-- ∗9·23. -/
theorem trace_923 : Tr G (every u ⇒ every u) := trace_id sup (.bind univ hu ou)
/-- ∗9·24. -/
theorem trace_924 : Tr G (ex u ⇒ ex u) := trace_id sup (.bind exist hu ou)
include hP
/-- ∗9·25: (x) . p ∨ φx .⊃: p .∨. (x).φx. -/
theorem trace_925 : Tr G (every (shift p ∨' u) ⇒ p ∨' every u) :=
  .context (.right (.root (.d04 hP.plain))) (trace_id sup (.bind univ ((Body.shift hP.fine).disj hu) (.inr ou)))
/-- ∗9·32. -/
theorem trace_932 : Tr G (p ⇒ ((every u) ∨' p)) := t_addB sup (.bind univ hu ou) hP
/-- ∗9·33. -/
theorem trace_933 : Tr G (p ⇒ ((ex u) ∨' p)) := t_addB sup (.bind exist hu ou) hP
/-- ∗9·34. -/
theorem trace_934 : Tr G ((every u) ⇒ (p ∨' (every u))) := t_Badd sup (.bind univ hu ou) hP
/-- ∗9·35. -/
theorem trace_935 : Tr G ((ex u) ⇒ (p ∨' (ex u))) := t_Badd sup (.bind exist hu ou) hP
/-- ∗9·36. -/
theorem trace_936 : Tr G ((p ∨' (every u)) ⇒ ((every u) ∨' p)) := t_perm1 sup (.bind univ hu ou) hP
/-- ∗9·361. -/
theorem trace_9361 : Tr G (((every u) ∨' p) ⇒ (p ∨' (every u))) := t_perm2 sup (.bind univ hu ou) hP
/-- ∗9·37. -/
theorem trace_937 : Tr G ((p ∨' (ex u)) ⇒ ((ex u) ∨' p)) := t_perm1 sup (.bind exist hu ou) hP
/-- ∗9·371. -/
theorem trace_9371 : Tr G (((ex u) ∨' p) ⇒ (p ∨' (ex u))) := t_perm2 sup (.bind exist hu ou) hP
include hR in
/-- ∗9·4. -/
theorem trace_94 : Tr G ((p ∨' (r ∨' (every u))) ⇒ (r ∨' (p ∨' (every u)))) := t_assoc1 sup (.bind univ hu ou) hP hR
include hR in
/-- ∗9·401. -/
theorem trace_9401 : Tr G ((p ∨' (r ∨' (ex u))) ⇒ (r ∨' (p ∨' (ex u)))) := t_assoc1 sup (.bind exist hu ou) hP hR
include hR in
/-- ∗9·41. -/
theorem trace_941 : Tr G ((p ∨' ((every u) ∨' r)) ⇒ ((every u) ∨' (p ∨' r))) := t_assoc2 sup (.bind univ hu ou) hP hR
include hR in
/-- ∗9·411. -/
theorem trace_9411 : Tr G ((p ∨' ((ex u) ∨' r)) ⇒ ((ex u) ∨' (p ∨' r))) := t_assoc2 sup (.bind exist hu ou) hP hR
include hR in
/-- ∗9·42. -/
theorem trace_942 : Tr G (((every u) ∨' (p ∨' r)) ⇒ (p ∨' ((every u) ∨' r))) := t_assoc3 sup (.bind univ hu ou) hP hR
include hR in
/-- ∗9·421. -/
theorem trace_9421 : Tr G (((ex u) ∨' (p ∨' r)) ⇒ (p ∨' ((ex u) ∨' r))) := t_assoc3 sup (.bind exist hu ou) hP hR
include hR in
/-- ∗9·5. -/
theorem trace_95 : Tr G ((p ⇒ r) ⇒ ((p ∨' (every u)) ⇒ (r ∨' (every u)))) := t_sum1 sup (.bind univ hu ou) hP hR
include hR in
/-- ∗9·501. -/
theorem trace_9501 : Tr G ((p ⇒ r) ⇒ ((p ∨' (ex u)) ⇒ (r ∨' (ex u)))) := t_sum1 sup (.bind exist hu ou) hP hR
include hR in
/-- ∗9·51. -/
theorem trace_951 : Tr G ((p ⇒ (every u)) ⇒ ((p ∨' r) ⇒ ((every u) ∨' r))) := t_sum2 sup (.bind univ hu ou) hP hR
include hR in
/-- ∗9·511. -/
theorem trace_9511 : Tr G ((p ⇒ (ex u)) ⇒ ((p ∨' r) ⇒ ((ex u) ∨' r))) := t_sum2 sup (.bind exist hu ou) hP hR
include hR in
/-- ∗9·52. -/
theorem trace_952 : Tr G (((every u) ⇒ p) ⇒ (((every u) ∨' r) ⇒ (p ∨' r))) := t_sum3 sup (.bind univ hu ou) hP hR
include hR in
/-- ∗9·521. -/
theorem trace_9521 : Tr G (((ex u) ⇒ p) ⇒ (((ex u) ∨' r) ⇒ (p ∨' r))) := t_sum3 sup (.bind exist hu ou) hP hR
end
end
/-- **The instance of ∗9·21 studied in `Obstruction921.lean`** is a theorem of `Trace`. Its
    prenex forms there are not reached by the scope definitions alone; ∗9·1 is needed. -/
theorem mono_traced : Tr Obs.ctxO Obs.mono :=
  trace_921 (u := Obs.u) (v := Obs.v) supplyO ⟨by unfold BodyAt; rd, by exact goodB_ok rfl⟩ ⟨by unfold BodyAt; rd, by exact goodB_ok rfl⟩ (usesB_ok rfl) (usesB_ok rfl)
/-- The statements are not vacuous: φ(x) = (∃z).A(x, z) for ∗9·21, ∗9·22, ∗9·25. -/
theorem trace_example : Tr Obs.ctxO (every (S9Q.Uq ⇒ S9Q.Uq) ⇒ every S9Q.Uq ⇒ every S9Q.Uq) ∧
    Tr Obs.ctxO (every (S9Q.Uq ⇒ S9Q.Uq) ⇒ ex S9Q.Uq ⇒ ex S9Q.Uq) ∧ Tr Obs.ctxO (every S9Q.Uq ⇒ every S9Q.Uq) :=
  have o : GenX.Uses 0 S9Q.Uq := usesB_ok rfl
  ⟨trace_921 supplyO S9Q.Uq_body S9Q.Uq_body o o, trace_922 supplyO S9Q.Uq_body S9Q.Uq_body o o, trace_923 supplyO S9Q.Uq_body o⟩
end M2.SectionB.TRules

#print axioms M2.SectionB.TRules.core
#print axioms M2.SectionB.TRules.trace_921
#print axioms M2.SectionB.TRules.core'
#print axioms M2.SectionB.TRules.trace_922
#print axioms M2.SectionB.TRules.ASteps.trans
#print axioms M2.SectionB.TRules.ASteps.map
#print axioms M2.SectionB.TRules.ASteps.fold
#print axioms M2.SectionB.TRules.ASteps.ready
#print axioms M2.SectionB.TRules.first
#print axioms M2.SectionB.TRules.Hole.step
#print axioms M2.SectionB.TRules.Hole.pull
#print axioms M2.SectionB.TRules.Hole.at_up
#print axioms M2.SectionB.TRules.Hole.body_up
#print axioms M2.SectionB.TRules.Hole.uses_up
#print axioms M2.SectionB.TRules.Hole.occ_up
#print axioms M2.SectionB.TRules.Hole.put_pf
#print axioms M2.SectionB.TRules.Hole.gen_in
#print axioms M2.SectionB.TRules.Hole.exi_in
#print axioms M2.SectionB.TRules.fine_first
#print axioms M2.SectionB.TRules.single
#print axioms M2.SectionB.TRules.pair
#print axioms M2.SectionB.TRules.trace_id
#print axioms M2.SectionB.TRules.trace_92
#print axioms M2.SectionB.TRules.t_addB
#print axioms M2.SectionB.TRules.t_Badd
#print axioms M2.SectionB.TRules.t_perm1
#print axioms M2.SectionB.TRules.t_perm2
#print axioms M2.SectionB.TRules.t_assoc1
#print axioms M2.SectionB.TRules.t_assoc2
#print axioms M2.SectionB.TRules.t_assoc3
#print axioms M2.SectionB.TRules.t_sum1
#print axioms M2.SectionB.TRules.t_sum2
#print axioms M2.SectionB.TRules.t_sum3
#print axioms M2.SectionB.TRules.trace_923
#print axioms M2.SectionB.TRules.trace_924
#print axioms M2.SectionB.TRules.trace_925
#print axioms M2.SectionB.TRules.trace_932
#print axioms M2.SectionB.TRules.trace_933
#print axioms M2.SectionB.TRules.trace_934
#print axioms M2.SectionB.TRules.trace_935
#print axioms M2.SectionB.TRules.trace_936
#print axioms M2.SectionB.TRules.trace_9361
#print axioms M2.SectionB.TRules.trace_937
#print axioms M2.SectionB.TRules.trace_9371
#print axioms M2.SectionB.TRules.trace_94
#print axioms M2.SectionB.TRules.trace_9401
#print axioms M2.SectionB.TRules.trace_941
#print axioms M2.SectionB.TRules.trace_9411
#print axioms M2.SectionB.TRules.trace_942
#print axioms M2.SectionB.TRules.trace_9421
#print axioms M2.SectionB.TRules.trace_95
#print axioms M2.SectionB.TRules.trace_9501
#print axioms M2.SectionB.TRules.trace_951
#print axioms M2.SectionB.TRules.trace_9511
#print axioms M2.SectionB.TRules.trace_952
#print axioms M2.SectionB.TRules.trace_9521
#print axioms M2.SectionB.TRules.mono_traced
#print axioms M2.SectionB.TRules.trace_example
