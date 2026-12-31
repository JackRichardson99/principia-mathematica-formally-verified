import Research.M2.SectionATransport
import Research.M2.ContractionFree

/-
CL-086 · ∗9·11 at non-elementary bodies: the exact remaining obligation.
Experimental (extended calculus), AI-drafted, pending review.

Result: given the rest of the extended calculus and the linear primitives of
#141, ∗9·11 at a body `W` and ∗1·2 at `(∃x)W` are interderivable. So the open
obligation of #140–#142 is one statement, in either form, and neither form can
be used to obtain the other at the same body without circularity.
-/
namespace M2.SectionB.S911
open T F Q Scope921 XScope GenX GenC GenP

variable {G : Ctx}

theorem ready_disj {p q : F} (hp : Ready G p) (hq : Ready G q) : Ready G (disj p q) :=
  ⟨⟨hp.1, hq.1⟩, hp.2, hq.2⟩

theorem good_disj {p q : F} (hp : Good p) (hq : Good q) : Good (disj p q) :=
  ⟨⟨hp.adm, hq.adm⟩, ⟨hp.nonvac, hq.nonvac⟩, ⟨hp.ind, hq.ind⟩⟩

theorem good_neg {p : F} (hp : Good p) : Good (.neg p) := ⟨hp.adm, hp.nonvac, hp.ind⟩

/-- ∗2·05 (Syll) used as a rule at admissible formulas: from p ⊃ q and q ⊃ r, p ⊃ r. -/
theorem syll (sup : Supply G) {p q r : F} (rp : Ready G p) (gp : Good p) (rq : Ready G q) (gq : Good q)
    (rr : Ready G r) (gr : Good r) (h1 : XTrace G (impliesF p q)) (h2 : XTrace G (impliesF q r)) :
    XTrace G (impliesF p r) :=
  .detach h1 (.detach h2 (pm16_general sup (u := .neg p) rp (good_neg gp) rq gq rr gr))

/-- **∗9·11 at `W` from contraction at `(∃x)W`.** The other ingredients are
    ∗9·1 twice and the linear primitives Sum and Perm at quantified formulas. -/
theorem g911_of_con (sup : Supply G) {W : F} (hW : BodyAt G .ind W) (gE : Good (ex W))
    (con : Con G (ex W)) {a b : Nat} (ha : G a = some .ind) (hb : G b = some .ind) :
    XTrace G (impliesF (disj (instantiateF (free a) W) (instantiateF (free b) W)) (ex W)) := by
  let E := ex W
  let Wa := instantiateF (free a) W
  let Wb := instantiateF (free b) W
  have rE : Ready G E := ⟨hW.1, hW.2⟩
  have ra : Ready G Wa := pm915_open hW (Has.var ha) True.intro
  have rb : Ready G Wb := pm915_open hW (Has.var hb) True.intro
  have ga : Good Wa := good_open gE a
  have gb : Good Wb := good_open gE b
  have e1 : XTrace G (impliesF Wa E) := .base (.pm91 ha hW)
  have e2 : XTrace G (impliesF Wb E) := .base (.pm91 hb hW)
  -- Wa ∨ Wb ⊃ Wa ∨ E
  have s1 := XTrace.detach e2 (pm16_general sup ra ga rb gb rE gE)
  -- E ∨ Wa ⊃ E ∨ E
  have s2 := XTrace.detach e1 (pm16_general sup rE gE ra ga rE gE)
  -- Wa ∨ E ⊃ E ∨ Wa
  have p1 := pm14_general sup ra ga rE gE
  have rP := ready_disj ra rb
  have gP := good_disj ga gb
  have t1 := syll sup rP gP (ready_disj ra rE) (good_disj ga gE) (ready_disj rE ra) (good_disj gE ga) s1 p1
  have t2 := syll sup rP gP (ready_disj rE ra) (good_disj gE ga) (ready_disj rE rE) (good_disj gE gE) t1 s2
  exact syll sup rP gP (ready_disj rE rE) (good_disj gE gE) rE gE t2 con

/-- **The obligation in either form.** Under the rest of the extended calculus,
    ∗9·11 at `W` (for distinct fresh names) and ∗1·2 at `(∃x)W` are
    interderivable. -/
theorem g911_iff_con (sup : Supply G) {W : F} (hW : BodyAt G .ind W) (gE : Good (ex W)) :
    G911 G W ↔ Con G (ex W) := by
  constructor
  · intro g
    obtain ⟨a, b, ha, hb, ne, fa, fb⟩ := two_fresh sup W
    exact con_exist ha hb ne fa fb gE.nonvac.1 g
  · intro c a b ha hb _ _ _
    exact g911_of_con sup hW gE c ha hb

/-! ## CL-087 · Unconditional transport of the contraction-free fragment -/

theorem toDerives0 {A : Principia.Formula} (d : Principia.NoTaut.DerivesC A) :
    Transport.Derives0 A := by
  induction d with
  | add p q => exact .add p q
  | perm p q => exact .perm p q
  | assoc p q r => exact .assoc p q r
  | sum p q r => exact .sum p q r
  | mp _ _ ih jh => exact .mp ih jh

/-- Every Section A proposition derivable without ∗1·2 holds in the extended
    calculus at every admissible quantified instance, with no assumption about
    contraction or ∗9·11. This covers the 14 re-derivations in
    `ContractionFree.lean`. -/
theorem transportC (sup : Supply G) {σ : Nat → F} (hr : ∀ i, Ready G (σ i)) (hg : ∀ i, Good (σ i))
    {A : Principia.Formula} (d : Principia.NoTaut.DerivesC A) : XTrace G (Transport.instA σ A) :=
  Transport.transport0 sup hr hg (toDerives0 d)

end M2.SectionB.S911

#print axioms M2.SectionB.S911.syll
#print axioms M2.SectionB.S911.g911_of_con
#print axioms M2.SectionB.S911.g911_iff_con
#print axioms M2.SectionB.S911.toDerives0
#print axioms M2.SectionB.S911.transportC
