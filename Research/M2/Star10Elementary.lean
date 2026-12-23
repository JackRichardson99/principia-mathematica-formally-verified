import Research.M2.Star10Full
import Research.M2.FormulaSubst

/-
CC-003, CC-006, CC-008 · The `GTrace` entries of ∗10 at quantifier-free
matrices, in `XTrace`. Experimental, AI-drafted, pending review by Codex.

The entries of `Star10Full` stated in `GTrace` use a hypothesis twice. When
the hypothesis has at most one quantifier, over a quantifier-free matrix, the
duplication follows in `XTrace` from the *printed* ∗9·11 (`con_one`), so
generalized ∗9·11 is not needed. With the entries already in `XTrace`, every
proposition of ∗10 is therefore available in `XTrace` for elementary φ, ψ, χ, θ
and p. `GTrace` is used only when the matrices themselves contain quantifiers.
-/
namespace M2.SectionB.S10E
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs S911 Star10 Quant S10
open M2.TwoBinder
open Principia.NoTaut (DerivesC)
open Principia.NoTaut.Package

variable {G : Ctx} {p a b c u v w t : F} {y : Nat}

/-- ∗1·2 at any admissible formula with at most one quantifier, in `XTrace`. -/
theorem con_one (sup : Supply G) {Z : F} (hz : qc Z ≤ 1) (h : Fine G Z) : Con G Z := by
  cases Nat.eq_zero_or_pos (qc Z) with
  | inl h0 => exact .base (.pm12 (plain_of h0 h.good.adm) h.ready)
  | inr hpos =>
    obtain ⟨q, k, W, s⟩ := extract Z hpos
    obtain ⟨rB, gB, qB⟩ := esteps_all s h.ready h.good
    refine of_steps (ESteps.con s) ?_
    have hk : k = .ind := gB.ind.1
    subst hk
    have hW : BodyAt G .ind W := ⟨rB.1, rB.2⟩
    have q0 : qc W = 0 := by have e : qc W + 1 = qc Z := qB; omega
    have pl : Plain W := plain_of q0 gB.adm
    cases q with
    | univ =>
      obtain ⟨z, hz, fresh⟩ := sup W
      have rz : Ready G (instantiateF (free z) W) := pm915_open hW (Has.var hz) True.intro
      exact con_univ hz fresh gB.nonvac.1 hW (.base (.pm12 (FSubst.plain_open (a := free z) trivial pl) rz))
    | exist =>
      obtain ⟨x, y, hx, hy, ne, fx, fy⟩ := two_fresh sup W
      exact con_exist hx hy ne fx fy gB.nonvac.1 (g911_plain hW pl)

variable (sup : Supply G)
include sup

/-- Comp as a rule, when the hypothesis has at most one quantifier. -/
theorem compX (hq : qc a ≤ 1) (ha : Fine G a) (hb : Fine G b) (hc : Fine G c)
    (h : XTrace G (a ⇒ b)) (k : XTrace G (a ⇒ c)) : XTrace G (a ⇒ b & c) := by
  have n : Con G (.neg a) := con_one sup (Z := .neg a) hq ha.neg
  have d : XTrace G (.neg (.neg a) ⇒ a & a) :=
    kitX.transp sup (p := .neg a ∨' .neg a) (q := .neg a) (by fine) (by fine) n
  have e : XTrace G (a ⇒ a & a) := kitX.syl sup ha (by fine) (by fine)
    (kitX.pc sup ha ha ha ha (free_2_12 v0)) d
  exact kitX.syl sup ha (by fine) (by fine) e (kitX.mono_conj sup ha ha hb hc h k)

/-- ∗3·44 as a rule, when the conclusion has at most one quantifier. -/
theorem caseX (hq : qc a ≤ 1) (ha : Fine G a) (hb : Fine G b) (hc : Fine G c)
    (h : XTrace G (b ⇒ a)) (k : XTrace G (c ⇒ a)) : XTrace G (b ∨' c ⇒ a) :=
  kitX.syl sup (by fine) (by fine) ha (kitX.mono_disj sup hb hc ha ha h k) (con_one sup hq ha)

omit sup in
theorem inst_plain {u : F} (h : Plain u) (z : Nat) : Plain (at' z u) := FSubst.plain_open (a := free z) trivial h

omit sup in
/-- Any Section A theorem at four quantifier-free formulas, in `Trace` itself. -/
theorem pcP {p q r s : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (hs : Fine G s)
    (lp : Plain p) (lq : Plain q) (lr : Plain r) (ls : Plain s) {A : Principia.Formula}
    (d : Principia.Derives A) : Trace G .original (tr (s4 p q r s) A) := by
  have hv : ∀ i, Plain (s4 p q r s i) := fun i => by
    match i with
    | 0 => exact lp
    | 1 => exact lq
    | 2 => exact lr
    | _+3 => exact ls
  have pl : ∀ B, Plain (tr (s4 p q r s) B) := fun B => by
    induction B with
    | var i => exact hv i
    | neg _ ih => exact ih
    | disj _ _ ih jh => exact ⟨ih, jh⟩
  have rdy : ∀ B, Ready G (tr (s4 p q r s) B) := fun B => by
    have hA := adm4 hp hq hr hs
    induction B with
    | var i => exact hA.ready i
    | neg _ ih => exact ih
    | disj _ _ ih jh => exact ⟨⟨ih.1, jh.1⟩, ⟨ih.2, jh.2⟩⟩
  induction d with
  | taut a => exact .pm12 (pl a) (rdy a)
  | add a b => exact .pm13 (pl a) (pl b) (rdy a) (rdy b)
  | perm a b => exact .pm14 (pl a) (pl b) (rdy a) (rdy b)
  | assoc a b c => exact .pm15 (pl a) (pl b) (pl c) (rdy a) (rdy b) (rdy c)
  | sum a b c => exact .pm16 (pl a) (pl b) (pl c) (rdy a) (rdy b) (rdy c)
  | mp _ _ ih jh => exact .detach jh ih

omit sup in
theorem q0 (h : Plain u) : qc u = 0 := by
  induction u with
  | atom => rfl
  | neg _ ih => exact ih h
  | disj _ _ ih jh => show qc _ + qc _ = 0; rw [ih h.1, jh h.2]
  | bind => exact h.elim
macro "q1" : tactic => `(tactic| (simp only [qc, q0 (by assumption : Plain _)]; try omega))
omit sup in
theorem qb {q : Q} (h : Plain u) : qc (.bind q .ind u) ≤ 1 := by
  show qc u + 1 ≤ 1; rw [q0 h]; exact Nat.le_refl 1

/-- (p ≡ r).(q ≡ s) ⊃ ((p ≡ q) ≡ (r ≡ s)), at quantifier-free formulas. -/
theorem eqEq {p q r s : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (hs : Fine G s)
    (lp : Plain p) (lq : Plain q) (lr : Plain r) (ls : Plain s) :
    XTrace G ((p ⇔ r) & (q ⇔ s) ⇒ ((p ⇔ q) ⇔ (r ⇔ s))) := by
  have h : Fine G ((p ⇔ r) & (q ⇔ s)) := by fine
  have hq0 : qc ((p ⇔ r) & (q ⇔ s)) ≤ 1 := by
    simp only [qc, q0 lp, q0 lq, q0 lr, q0 ls]; omega
  have imp1 {p q r s : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (hs : Fine G s) :
      XTrace G ((p ⇔ r) & (q ⇔ s) ⇒ ((p ⇒ q) ⇔ (r ⇒ s))) :=
    kitX.syl sup (q := (.neg p ⇔ .neg r) & (q ⇔ s)) (by fine) (by fine) (by fine)
      (kitX.mono_conj sup (by fine) (by fine) (by fine) (by fine)
        (kitX.fwd sup (by fine) (by fine) (kitX.pc sup hp hr hp hp (free_4_11 v0 v1)))
        (kitX.id' sup (by fine)))
      (kitX.pc sup hp.neg hq hr.neg hs (free_4_39 v0 v1 v2 v3))
  have k2 : XTrace G ((p ⇔ r) & (q ⇔ s) ⇒ ((q ⇒ p) ⇔ (s ⇒ r))) :=
    kitX.syl sup h (by fine) (by fine)
      (kitX.pc sup (p := p ⇔ r) (q := q ⇔ s) (r := p) (s := p) (by fine) (by fine) hp hp (free_3_22 v0 v1))
      (imp1 hq hp hs hr)
  exact kitX.syl sup h (by fine) (by fine) (compX sup hq0 h (by fine) (by fine) (imp1 hp hq hr hs) k2)
    (kitX.pc sup (p := p ⇒ q) (q := q ⇒ p) (r := r ⇒ s) (s := s ⇒ r)
      (by fine) (by fine) (by fine) (by fine) (free_4_38 v0 v1 v2 v3))

/-- (p ⊃ q ∨ r) ⊃ (p ⊃ q) ∨ p.r. Only ∼p is contracted. -/
theorem splitX {p q r : F} (hq1 : qc p ≤ 1) (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) :
    XTrace G ((p ⇒ q ∨' r) ⇒ (p ⇒ q) ∨' (p & r)) := by
  have hE : Fine G (p & r) := by fine
  have np := hp.neg
  have i {a : F} (h : Fine G a) := kitX.id' sup h
  have s1 : XTrace G (q ∨' r ⇒ q ∨' (.neg p ∨' (p & r))) :=
    kitX.mono_disj sup hq hr hq (by fine) (i hq) (kitX.pc sup hp hr hr hr (free_3_21 v0 v1))
  have s2 : XTrace G (q ∨' (.neg p ∨' (p & r)) ⇒ .neg p ∨' (q ∨' (p & r))) :=
    kitX.pc sup hq np hE hE (.assoc v0 v1 v2)
  have s3 : XTrace G ((p ⇒ q ∨' r) ⇒ .neg p ∨' (.neg p ∨' (q ∨' (p & r)))) :=
    kitX.mono_disj sup np (by fine) np (by fine) (i np)
      (kitX.syl sup (by fine) (by fine) (by fine) s1 s2)
  have s4 : XTrace G (.neg p ∨' (.neg p ∨' (q ∨' (p & r))) ⇒ (.neg p ∨' .neg p) ∨' (q ∨' (p & r))) :=
    kitX.pc sup (p := .neg p) (q := .neg p) (r := q ∨' (p & r)) (s := q) np np (by fine) hq
      (free_2_31 v0 v1 v2)
  have s5 : XTrace G ((.neg p ∨' .neg p) ∨' (q ∨' (p & r)) ⇒ .neg p ∨' (q ∨' (p & r))) :=
    kitX.mono_disj sup (by fine) (by fine) np (by fine) (con_one sup (Z := .neg p) hq1 np) (i (by fine))
  have s6 : XTrace G (.neg p ∨' (q ∨' (p & r)) ⇒ (.neg p ∨' q) ∨' (p & r)) :=
    kitX.pc sup np hq hE hE (free_2_31 v0 v1 v2)
  exact kitX.syl sup (by fine) (by fine) (by fine) s3 (kitX.syl sup (by fine) (by fine) (by fine) s4
    (kitX.syl sup (by fine) (by fine) (by fine) s5 s6))

/-- ∗10·22, by the printed proof. -/
theorem pm1022 (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) (hv : Body G v) (ov : GenX.Uses 0 v) (lv : Plain v)
    : XTrace G (every (u & v) ⇔ every u & every v) :=
  kitX.iff sup (by fine) (by fine)
    (compX sup (qb (u := u & v) ⟨lu, lv⟩) (by fine) (by fine) (by fine)
      (allL sup hu hv ou ov) (allR sup hu hv ou ov))
    (pm1022_conv sup hu hv ou ov)

/-- **Universal congruence**, ∗10·271. -/
theorem pm10271 (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) (hv : Body G v) (ov : GenX.Uses 0 v) (lv : Plain v)
    : XTrace G (every (u ⇔ v) ⇒ (every u ⇔ every v)) :=
  have hp : Fine G (every (u ⇔ v)) := by fine
  compX sup (qb (u := u ⇔ v) ⟨⟨lu, lv⟩, ⟨lv, lu⟩⟩) hp (by fine) (by fine)
    (kitX.syl sup hp (by fine) (by fine)
      (allL sup (u := u ⇒ v) (v := v ⇒ u) (by fine) (by fine) (by uses) (by uses)) (pm1027 sup hu hv ou ov))
    (kitX.syl sup hp (by fine) (by fine)
      (allR sup (u := u ⇒ v) (v := v ⇒ u) (by fine) (by fine) (by uses) (by uses)) (pm1027 sup hv hu ov ou))

/-- **Existential congruence**, ∗10·281. -/
theorem pm10281 (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) (hv : Body G v) (ov : GenX.Uses 0 v) (lv : Plain v)
    : XTrace G (every (u ⇔ v) ⇒ (ex u ⇔ ex v)) :=
  have hp : Fine G (every (u ⇔ v)) := by fine
  compX sup (qb (u := u ⇔ v) ⟨⟨lu, lv⟩, ⟨lv, lu⟩⟩) hp (by fine) (by fine)
    (kitX.syl sup hp (by fine) (by fine)
      (allL sup (u := u ⇒ v) (v := v ⇒ u) (by fine) (by fine) (by uses) (by uses)) (pm1028 sup hu hv ou ov))
    (kitX.syl sup hp (by fine) (by fine)
      (allR sup (u := u ⇒ v) (v := v ⇒ u) (by fine) (by fine) (by uses) (by uses)) (pm1028 sup hv hu ov ou))

/-- ∗10·29. -/
theorem pm1029 (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) (hv : Body G v) (lv : Plain v) (hw : Body G w) (lw : Plain w)
    : XTrace G (every (u ⇒ v) & every (u ⇒ w) ⇔ every (u ⇒ v & w)) := by
  refine kitX.iff_trans sup (q := every ((u ⇒ v) & (u ⇒ w))) (by fine) (by fine) (by fine)
    (kitX.iff_symm sup (by fine) (by fine)
      (pm1022 sup (u := u ⇒ v) (v := u ⇒ w) (by fine) (by uses) ⟨lu, lv⟩ (by fine) (by uses) ⟨lu, lw⟩)) ?_
  refine congB kitX sup univ (by fine) (by fine) (by uses) (by uses) fun z hz => ?_
  exact .base (pcP (hu.at' hz) (hv.at' hz) (hw.at' hz) (hw.at' hz) (inst_plain lu z) (inst_plain lv z)
    (inst_plain lw z) (inst_plain lw z) (Principia.PM_4_76 v0 v1 v2))

/-- ∗10·33. -/
theorem pm1033 (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u)
    (hp : Fine G p) (ls : Plain (shift p)) :
    XTrace G (every (u & shift p) ⇔ every u & p) := by
  have hA : Fine G (every (u & shift p)) := by fine
  obtain ⟨z, hz, _⟩ := sup u
  have s : XTrace G (every (u & shift p) ⇒ at' z u & p) := by
    have := pm101 sup (u := u & shift p) hz (by fine) (by uses)
    simpa only [at_neg, at_disj, at_shift] using this
  have r : XTrace G (every (u & shift p) ⇒ p) := kitX.syl sup hA (by fine) hp s
    (kitX.pc sup (p := at' z u) (q := p) (r := p) (s := p) (by fine) hp hp hp (free_3_27 v0 v1))
  have l : XTrace G (every (u & shift p) ⇒ every u) :=
    monoAll kitX sup (by fine) hu (by uses) ou fun x hx => by
      have a := hu.at' hx
      inst
      exact kitX.pc sup a hp hp hp (free_3_26 v0 v1)
  exact kitX.iff sup hA (by fine) (compX sup (qb (u := u & shift p) ⟨lu, ls⟩) hA (by fine) hp l r)
    (pm1033_conv sup hp hu ou)

/-- ∗10·414, by ∗10·22 and a tautology under the quantifier. -/
theorem pm10414 (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) (hv : Body G v) (ov : GenX.Uses 0 v) (lv : Plain v) (hw : Body G w) (lw : Plain w) (ht : Body G t) (lt : Plain t)
    : XTrace G (every (u ⇔ w) & every (v ⇔ t) ⇒ every ((u ⇔ v) ⇔ (w ⇔ t))) := by
  refine kitX.syl sup (q := every ((u ⇔ w) & (v ⇔ t))) (by fine) (by fine) (by fine)
    (pm1022_conv sup (u := u ⇔ w) (v := v ⇔ t) (by fine) (by fine) (by uses) (by uses)) ?_
  refine monoAll kitX sup (by fine) (by fine) (by uses) (by uses) fun z hz => ?_
  exact eqEq sup (hu.at' hz) (hv.at' hz) (hw.at' hz) (ht.at' hz)
    (inst_plain lu z) (inst_plain lv z) (inst_plain lw z) (inst_plain lt z)

/-- ∗10·42. -/
theorem pm1042 (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) (hv : Body G v) (ov : GenX.Uses 0 v) (lv : Plain v)
    : XTrace G (ex u ∨' ex v ⇔ ex (u ∨' v)) := by
  refine kitX.iff sup (by fine) (by fine) (caseX sup (qb (u := u ∨' v) ⟨lu, lv⟩) (by fine) (by fine) (by fine)
    (monoEx kitX sup hu (by fine) ou (by uses) fun z hz => ?_)
    (monoEx kitX sup hv (by fine) ov (by uses) fun z hz => ?_)) (pm1042_conv sup hu hv ou ov)
  · have a := hu.at' hz; have b := hv.at' hz
    exact kitX.pc sup a b a a (free_2_2 v0 v1)
  · have a := hu.at' hz; have b := hv.at' hz
    exact kitX.pc sup a b a a (.add v0 v1)

/-- One duplicated hypothesis: from H ⊃ (b ⊃ c), H.b ⊃ H.c. -/
theorem carry (hq : qc a ≤ 1) (ha : Fine G a) (hb : Fine G b) (hc : Fine G c)
    (h : XTrace G (a ⇒ b ⇒ c)) : XTrace G (a & b ⇒ a & c) := by
  have e : XTrace G (a ⇒ a & a) := compX sup hq ha ha ha (kitX.id' sup ha) (kitX.id' sup ha)
  have e2 : XTrace G (a & b ⇒ (a & a) & b) :=
    kitX.mono_conj sup ha hb (by fine) hb e (kitX.id' sup hb)
  have e3 : XTrace G ((a & a) & b ⇒ a & (a & b)) := kitX.fwd sup (by fine) (by fine)
    (kitX.pc sup ha ha hb hb (free_4_32 v0 v1 v2))
  have e4 : XTrace G (a & (a & b) ⇒ a & c) :=
    kitX.mono_conj sup ha (by fine) ha hc (kitX.id' sup ha) (kitX.imp sup ha hb hc h)
  exact kitX.syl sup (by fine) (by fine) (by fine) e2 (kitX.syl sup (by fine) (by fine) (by fine) e3 e4)

/-- ∗10·43. -/
theorem pm1043 (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) (hv : Body G v) (lv : Plain v)
    (hy : G y = some .ind) :
    XTrace G (every (u ⇔ v) & at' y u ⇔ every (u ⇔ v) & at' y v) := by
  have a := hu.at' hy; have b := hv.at' hy
  have hA : Fine G (every (u ⇔ v)) := by fine
  have q := qb (u := u ⇔ v) (q := univ) ⟨⟨lu, lv⟩, ⟨lv, lu⟩⟩
  have s : XTrace G (every (u ⇔ v) ⇒ (at' y u ⇔ at' y v)) := pm101 sup (u := u ⇔ v) hy (by fine) (by uses)
  exact kitX.iff sup (by fine) (by fine)
    (carry sup q hA a b (kitX.syl sup hA (by fine) (by fine) s
      (kitX.pc sup (p := at' y u ⇒ at' y v) (q := at' y v ⇒ at' y u) (r := at' y u) (s := at' y u)
        (by fine) (by fine) a a (free_3_26 v0 v1))))
    (carry sup q hA b a (kitX.syl sup hA (by fine) (by fine) s
      (kitX.pc sup (p := at' y u ⇒ at' y v) (q := at' y v ⇒ at' y u) (r := at' y u) (s := at' y u)
        (by fine) (by fine) a a (free_3_27 v0 v1))))

/-- ∗10·55. -/
theorem pm1055 (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) (hv : Body G v) (ov : GenX.Uses 0 v) (lv : Plain v)
    : XTrace G (ex (u & v) & every (u ⇒ v) ⇔ ex u & every (u ⇒ v)) := by
  have hH : Fine G (every (u ⇒ v)) := by fine
  have hA : Fine G (ex (u & v)) := by fine
  have hB : Fine G (ex u) := by fine
  have k : XTrace G (every (u ⇒ v) ⇒ ex u ⇒ ex (u & v)) := by
    refine kitX.syl sup (q := every (u ⇒ u & v)) hH (by fine) (by fine)
      (monoAll kitX sup (by fine) (by fine) (by uses) (by uses) fun z hz => ?_)
      (pm1028 sup hu (by fine) ou (by uses))
    exact .detach (.base (pcP (hu.at' hz) (hv.at' hz) (hv.at' hz) (hv.at' hz) (inst_plain lu z)
      (inst_plain lv z) (inst_plain lv z) (inst_plain lv z) (Principia.PM_4_7 v0 v1)))
      (kitX.pc sup (p := at' z (u ⇒ v) ⇒ at' z (u ⇒ u & v)) (q := at' z (u ⇒ u & v) ⇒ at' z (u ⇒ v))
        (r := at' z u) (s := at' z u) (by inst; have a := hu.at' hz; have b := hv.at' hz; fine)
        (by inst; have a := hu.at' hz; have b := hv.at' hz; fine) (hu.at' hz) (hu.at' hz) (free_3_26 v0 v1))
  have sw {a b : F} (ha : Fine G a) (hb : Fine G b) : XTrace G (a & b ⇒ b & a) :=
    kitX.pc sup ha hb hb hb (free_3_22 v0 v1)
  refine kitX.iff sup (by fine) (by fine)
    (kitX.mono_conj sup hA hH hB hH (pm105_line1 sup hu hv ou ov) (kitX.id' sup hH)) ?_
  exact kitX.syl sup (by fine) (by fine) (by fine) (sw hB hH) (kitX.syl sup (by fine) (by fine) (by fine)
    (carry sup (qb (u := u ⇒ v) ⟨lu, lv⟩) hH hB hA k) (sw hH hA))

/-- ∗10·57. No quantified hypothesis is used twice: the tautology
    (φz ⊃ ψz ∨ χz) ⊃ (φz ⊃ ψz) ∨ φz.χz is applied at one name. -/
theorem pm1057 (hu : Body G u) (ou : GenX.Uses 0 u) (lu : Plain u) (hv : Body G v) (hw : Body G w)
    : XTrace G (every (u ⇒ v ∨' w) ⇒ every (u ⇒ v) ∨' ex (u & w)) := by
  have hA : Fine G (every (u ⇒ v ∨' w)) := by fine
  have hE : Fine G (ex (u & w)) := by fine
  have g : XTrace G (every (u ⇒ v ∨' w) ⇒ every ((u ⇒ v) ∨' shift (ex (u & w)))) := by
    refine allI kitX sup (by uses) fun z hz => ?_
    have a := hu.at' hz; have b := hv.at' hz; have c := hw.at' hz
    have s : XTrace G (every (u ⇒ v ∨' w) ⇒ at' z u ⇒ at' z v ∨' at' z w) :=
      pm101 sup (u := u ⇒ v ∨' w) hz (by fine) (by uses)
    have m : XTrace G ((at' z u ⇒ at' z v) ∨' (at' z u & at' z w) ⇒ (at' z u ⇒ at' z v) ∨' ex (u & w)) :=
      kitX.mono_disj sup (by fine) (by fine) (by fine) hE (kitX.id' sup (by fine))
        (.base (pm1024 sup (u := u & w) hz (by fine)))
    have k : XTrace G ((at' z u ⇒ at' z v ∨' at' z w) ⇒ (at' z u ⇒ at' z v) ∨' (at' z u & at' z w)) :=
      splitX sup (by have := inst_plain lu z; rw [q0 this]; omega) a b c
    have r := kitX.syl sup hA (by fine) (by fine) s (kitX.syl sup (by fine) (by fine) (by fine) k m)
    rw [at_disj, at_shift]; exact r
  exact .context (.right .ext03) g

omit sup in
/-- **∗10·13 in the original calculus**, at quantifier-free φ and ψ: the printed
    line (2), φx ⊃ (ψx ⊃ φx.ψx), and ∗9·12 twice. -/
theorem pm1013_trace {y : Nat} (hy : G y = some .ind) (hu : Body G u) (hv : Body G v) (lu : Plain u) (lv : Plain v)
    (h : Trace G .original (at' y u)) (k : Trace G .original (at' y v)) :
    Trace G .original (at' y (u & v)) :=
  .detach k (.detach h (pcP (hu.at' hy) (hv.at' hy) (hu.at' hy) (hu.at' hy) (inst_plain lu y) (inst_plain lv y)
    (inst_plain lu y) (inst_plain lu y) (free_3_2 v0 v1).toDerives))

/-- **∗10·25 in the original calculus**, at quantifier-free φ. -/
theorem pm1025_trace (hu : Body G u) (lu : Plain u) : Trace G .original (every u ⇒ ex u) := by
  obtain ⟨z, hz, _⟩ := sup u
  have hz' := hu.at' hz
  have l0 : Trace G .original (.neg (at' z u) ∨' at' z u) := .pm21 (inst_plain lu z) hz'.ready
  have l1 : Trace G .original (ex (shift (.neg (at' z u)) ∨' u)) := by
    refine .detach (u := at' z (shift (.neg (at' z u)) ∨' u)) ?_
      (.pm91 hz ((Body.shift hz'.neg).disj hu).body)
    rw [at_disj, at_shift]; exact l0
  have l2 : Trace G .original (ex (.neg u ∨' shift (ex u))) := by
    refine .detach (u := at' z (.neg u ∨' shift (ex u))) ?_ (.pm91 hz
      ⟨⟨hu.body.1, apply_ty (weak_maps G emptyB .ind) (p := ex u) hu.body.1⟩, ⟨hu.body.2, apply_scope (weak_fits 0) (p := ex u) hu.body.2⟩⟩)
    rw [at_disj, at_shift]
    exact .context (.root (.d06 (inst_plain (u := .neg u) lu z))) l1
  exact .context (.left (.root .d01)) (.context .bothExist l2)

end M2.SectionB.S10E

#print axioms M2.SectionB.S10E.con_one
#print axioms M2.SectionB.S10E.compX
#print axioms M2.SectionB.S10E.caseX
#print axioms M2.SectionB.S10E.inst_plain
#print axioms M2.SectionB.S10E.pcP
#print axioms M2.SectionB.S10E.q0
#print axioms M2.SectionB.S10E.qb
#print axioms M2.SectionB.S10E.eqEq
#print axioms M2.SectionB.S10E.splitX
#print axioms M2.SectionB.S10E.pm1022
#print axioms M2.SectionB.S10E.pm10271
#print axioms M2.SectionB.S10E.pm10281
#print axioms M2.SectionB.S10E.pm1029
#print axioms M2.SectionB.S10E.pm1033
#print axioms M2.SectionB.S10E.pm10414
#print axioms M2.SectionB.S10E.pm1042
#print axioms M2.SectionB.S10E.carry
#print axioms M2.SectionB.S10E.pm1043
#print axioms M2.SectionB.S10E.pm1055
#print axioms M2.SectionB.S10E.pm1057
#print axioms M2.SectionB.S10E.pm1013_trace
#print axioms M2.SectionB.S10E.pm1025_trace
