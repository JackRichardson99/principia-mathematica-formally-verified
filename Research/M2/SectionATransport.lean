import Solution
import Research.M2.GeneralizedPrimitives

/-
CL-075 · Transport of the Section A derivations (∗1–∗5) to quantified
formulas, on the experimental branch. Experimental, AI-drafted, pending review.

This is a modern metatheorem about the formalized Section A calculus
(`Principia.Derives`, Solution.lean). It does not claim that Whitehead and
Russell argued by structural induction.
-/
namespace M2.SectionB.Transport
open T F Q Scope921 XScope GenX GenC GenP

variable {G : Ctx}

/-- Replace each Section A letter by an M2 formula. -/
def instA (σ : Nat → F) : Principia.Formula → F
  | .var i => σ i
  | .neg p => .neg (instA σ p)
  | .disj p q => .disj (instA σ p) (instA σ q)

theorem instA_imp (σ : Nat → F) (p q : Principia.Formula) :
    instA σ (Principia.imp p q) = impliesF (instA σ p) (instA σ q) := rfl

theorem ready_instA {σ : Nat → F} (h : ∀ i, Ready G (σ i)) : ∀ p, Ready G (instA σ p)
  | .var i => h i
  | .neg p => ready_instA h p
  | .disj p q => ⟨⟨(ready_instA h p).1, (ready_instA h q).1⟩, (ready_instA h p).2, (ready_instA h q).2⟩

theorem good_instA {σ : Nat → F} (h : ∀ i, Good (σ i)) : ∀ p, Good (instA σ p)
  | .var i => h i
  | .neg p => by
    have k := good_instA h p
    exact ⟨k.adm, k.nonvac, k.ind⟩
  | .disj p q => by
    have l := good_instA h p
    have r := good_instA h q
    exact ⟨⟨l.adm, r.adm⟩, ⟨l.nonvac, r.nonvac⟩, ⟨l.ind, r.ind⟩⟩

/-- **Transport.** Every Section A derivation holds at every assignment of
    admissible formulas to its letters, given contraction at admissible
    formulas. The other four primitives and detachment need no hypothesis. -/
theorem transport (sup : Supply G) (hcon : ∀ P, Ready G P → Good P → Con G P)
    {σ : Nat → F} (hr : ∀ i, Ready G (σ i)) (hg : ∀ i, Good (σ i)) {A : Principia.Formula}
    (d : Principia.Derives A) : XTrace G (instA σ A) := by
  have R := ready_instA hr
  have Gd := good_instA hg
  induction d with
  | taut p => exact hcon _ (R p) (Gd p)
  | add p q => exact pm13_general sup (R p) (Gd p) (R q) (Gd q)
  | perm p q => exact pm14_general sup (R p) (Gd p) (R q) (Gd q)
  | assoc p q r => exact pm15_general sup (R p) (Gd p) (R q) (Gd q) (R r) (Gd r)
  | sum p q r => exact pm16_general sup (R p) (Gd p) (R q) (Gd q) (R r) (Gd r)
  | mp _ _ ih jh => exact .detach jh ih

/-- Transport relative to the one open statement: ∗9·11 at existential bodies. -/
theorem transport_911 (sup : Supply G) (h911 : ∀ W, BodyAt G .ind W → Good (ex W) → G911 G W)
    {σ : Nat → F} (hr : ∀ i, Ready G (σ i)) (hg : ∀ i, Good (σ i)) {A : Principia.Formula}
    (d : Principia.Derives A) : XTrace G (instA σ A) :=
  transport sup (fun P r g => con_general sup h911 _ P (Nat.le_refl _) r g) hr hg d

/-! ## The calculus without ∗1·2 transports with no hypothesis -/

/-- Section A's calculus without ∗1·2. -/
inductive Derives0 : Principia.Formula → Prop where
  | add (p q) : Derives0 (Principia.imp q (.disj p q))
  | perm (p q) : Derives0 (Principia.imp (.disj p q) (.disj q p))
  | assoc (p q r) : Derives0 (Principia.imp (.disj p (.disj q r)) (.disj q (.disj p r)))
  | sum (p q r) : Derives0 (Principia.imp (Principia.imp q r)
      (Principia.imp (.disj p q) (.disj p r)))
  | mp {p q} : Derives0 (Principia.imp p q) → Derives0 p → Derives0 q

theorem Derives0.toDerives {A : Principia.Formula} (d : Derives0 A) : Principia.Derives A := by
  induction d with
  | add p q => exact .add p q
  | perm p q => exact .perm p q
  | assoc p q r => exact .assoc p q r
  | sum p q r => exact .sum p q r
  | mp _ _ ih jh => exact .mp ih jh

theorem transport0 (sup : Supply G) {σ : Nat → F} (hr : ∀ i, Ready G (σ i)) (hg : ∀ i, Good (σ i))
    {A : Principia.Formula} (d : Derives0 A) : XTrace G (instA σ A) := by
  have R := ready_instA hr
  have Gd := good_instA hg
  induction d with
  | add p q => exact pm13_general sup (R p) (Gd p) (R q) (Gd q)
  | perm p q => exact pm14_general sup (R p) (Gd p) (R q) (Gd q)
  | assoc p q r => exact pm15_general sup (R p) (Gd p) (R q) (Gd q) (R r) (Gd r)
  | sum p q r => exact pm16_general sup (R p) (Gd p) (R q) (Gd q) (R r) (Gd r)
  | mp _ _ ih jh => exact .detach jh ih

/-! ## Examples: Section A theorems at quantified formulas -/

section Examples
open Obs

abbrev σx : Nat → F :=
  v3 (every (A (bound 0) (free 10))) (ex (B (bound 0) (free 11))) (every (ex (A (bound 1) (bound 0))))

theorem σx_ready : ∀ i, Ready ctxO (σx i) := v3_ok (P := Ready ctxO) (by rd) (by rd) (by rd)
theorem σx_good : ∀ i, Good (σx i) := v3_ok (P := Good) (goodB_ok rfl) (goodB_ok rfl) (goodB_ok rfl)

/-- ∗2·05 (Syll), which Section A obtains from ∗1·6 with ∼p for p, at three
    quantified formulas, with no hypothesis. -/
theorem syll_quantified :
    XTrace ctxO (instA σx (Principia.imp (Principia.imp (.var 1) (.var 2))
      (Principia.imp (Principia.imp (.var 0) (.var 1)) (Principia.imp (.var 0) (.var 2))))) :=
  transport0 supplyO σx_ready σx_good (.sum (.neg (.var 0)) (.var 1) (.var 2))

/-- Any theorem of Solution.lean, here ∗2·08 and ∗2·05 as stated there, transports
    relative to ∗9·11 at existential bodies. -/
theorem pm208_quantified (h911 : ∀ W, BodyAt ctxO .ind W → Good (ex W) → G911 ctxO W) :
    XTrace ctxO (instA σx (Principia.imp (.var 0) (.var 0))) :=
  transport_911 supplyO h911 σx_ready σx_good (Principia.PM_2_08 (.var 0))

theorem pm205_quantified (h911 : ∀ W, BodyAt ctxO .ind W → Good (ex W) → G911 ctxO W) :
    XTrace ctxO (instA σx (Principia.imp (Principia.imp (.var 1) (.var 2))
      (Principia.imp (Principia.imp (.var 0) (.var 1)) (Principia.imp (.var 0) (.var 2))))) :=
  transport_911 supplyO h911 σx_ready σx_good (Principia.PM_2_05 (.var 0) (.var 1) (.var 2))

end Examples

end M2.SectionB.Transport
#print axioms M2.SectionB.Transport.ready_instA
#print axioms M2.SectionB.Transport.good_instA
#print axioms M2.SectionB.Transport.transport
#print axioms M2.SectionB.Transport.transport_911
#print axioms M2.SectionB.Transport.Derives0.toDerives
#print axioms M2.SectionB.Transport.transport0
#print axioms M2.SectionB.Transport.syll_quantified
#print axioms M2.SectionB.Transport.pm208_quantified
#print axioms M2.SectionB.Transport.pm205_quantified
