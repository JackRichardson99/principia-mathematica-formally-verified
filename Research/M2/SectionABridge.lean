import Calculus
import Research.M2.SectionB
/-
CL-014 · Compatibility of the M2 formula language with the Section A calculus.

`embed` sends a Section A formula to the quantifier-free part of `M2.SectionB.F`, with
the schematic variable i read as the free propositional name i. `DerivesF` is the
elementary calculus of Calculus.lean (∗1·2–∗1·6 and ∗1·11) stated over every formula
of `F`, quantified ones included. This is a modern bridge, not a reconstruction of
∗9; whether ∗9's extension of the elementary primitives matches it is left to review.

Results: `embed` is injective and commutes with ∗1·01 and with substitution; every
Section A derivation transfers (`derives_embed`); and the transfer is conservative
(`conservative`): a derivation in `DerivesF`, possibly through quantified formulas,
of an embedded formula yields a Section A derivation. AI-drafted, pending review.
-/
namespace M2.SectionABridge
open M2 M2.SectionB T

/-- Section A variable i becomes the free propositional name i. -/
def embed : Principia.Formula → F
  | .var i => .atom (free i)
  | .neg p => .neg (embed p)
  | .disj p q => .disj (embed p) (embed q)

theorem embed_imp (p q : Principia.Formula) :
    embed (Principia.imp p q) = impliesF (embed p) (embed q) := rfl

/-- Replace every free propositional atom by a formula. Under a binder the image is
    shifted, so its own indices still point outside. Only `atom (free i)` is replaced;
    atoms that are applications or bound references are kept. -/
def atomSub (σ : Nat → F) : T → F
  | free i => σ i
  | bound i => .atom (bound i)
  | app f a => .atom (app f a)
  | all a b => .atom (all a b)

def substAtoms (σ : Nat → F) : F → F
  | .atom t => atomSub σ t
  | .neg p => .neg (substAtoms σ p)
  | .disj p r => .disj (substAtoms σ p) (substAtoms σ r)
  | .bind q a p => .bind q a (substAtoms (fun i => shift (σ i)) p)

theorem embed_subst (σ : Nat → Principia.Formula) (p : Principia.Formula) :
    embed (Principia.substF σ p) = substAtoms (fun i => embed (σ i)) (embed p) := by
  induction p with
  | var i => rfl
  | neg p ih => exact congrArg F.neg ih
  | disj p q ih jh => exact (congrArg (fun x => F.disj x _) ih).trans (congrArg (F.disj _) jh)

/-- Embedded formulas are well typed and closed when their names are propositional. -/
theorem embed_ready {G : Ctx} (hG : ∀ i, G i = some .prop) (p : Principia.Formula) :
    Ready G (embed p) := by
  induction p with
  | var i => exact ⟨Has.var (hG i), trivial⟩
  | neg p ih => exact ih
  | disj p q ih jh => exact ⟨⟨ih.1, jh.1⟩, ⟨ih.2, jh.2⟩⟩

/-- The elementary schemata of Calculus.lean, over all of `F`. -/
inductive DerivesF : F → Prop where
  | taut (p) : DerivesF (impliesF (.disj p p) p)
  | add (p q) : DerivesF (impliesF q (.disj p q))
  | perm (p q) : DerivesF (impliesF (.disj p q) (.disj q p))
  | assoc (p q r) : DerivesF (impliesF (.disj p (.disj q r)) (.disj q (.disj p r)))
  | sum (p q r) : DerivesF (impliesF (impliesF q r) (impliesF (.disj p q) (.disj p r)))
  | mp {p q} : DerivesF (impliesF p q) → DerivesF p → DerivesF q

theorem derives_embed {p : Principia.Formula} (d : Principia.Derives p) : DerivesF (embed p) := by
  induction d with
  | taut p => exact DerivesF.taut (embed p)
  | add p q => exact DerivesF.add (embed p) (embed q)
  | perm p q => exact DerivesF.perm (embed p) (embed q)
  | assoc p q r => exact DerivesF.assoc (embed p) (embed q) (embed r)
  | sum p q r => exact DerivesF.sum (embed p) (embed q) (embed r)
  | mp _ _ ih₁ ih₂ => exact DerivesF.mp ih₁ ih₂

/-- A retraction onto Section A syntax: quantified formulas and non-name atoms become
    variable 0. It commutes with negation and disjunction, which is all the schemata use. -/
def retractAtom : T → Principia.Formula
  | free i => .var i
  | bound _ => .var 0
  | app _ _ => .var 0
  | all _ _ => .var 0

def retract : F → Principia.Formula
  | .atom t => retractAtom t
  | .neg p => .neg (retract p)
  | .disj p r => .disj (retract p) (retract r)
  | .bind _ _ _ => .var 0

theorem retract_embed (p : Principia.Formula) : retract (embed p) = p := by
  induction p with
  | var i => rfl
  | neg p ih => exact congrArg Principia.Formula.neg ih
  | disj p q ih jh =>
    exact (congrArg (fun x => Principia.Formula.disj x _) ih).trans
      (congrArg (Principia.Formula.disj _) jh)

theorem embed_injective : Function.Injective embed := fun p q h => by
  rw [← retract_embed p, ← retract_embed q, h]

theorem derives_retract {u : F} (d : DerivesF u) : Principia.Derives (retract u) := by
  induction d with
  | taut p => exact Principia.Derives.taut (retract p)
  | add p q => exact Principia.Derives.add (retract p) (retract q)
  | perm p q => exact Principia.Derives.perm (retract p) (retract q)
  | assoc p q r => exact Principia.Derives.assoc (retract p) (retract q) (retract r)
  | sum p q r => exact Principia.Derives.sum (retract p) (retract q) (retract r)
  | mp _ _ ih₁ ih₂ => exact Principia.Derives.mp ih₁ ih₂

/-- Conservativity: the elementary calculus over `F`, even through quantified
    intermediate formulas, proves no new Section A formula. -/
theorem conservative (p : Principia.Formula) :
    DerivesF (embed p) ↔ Principia.Derives p :=
  ⟨fun d => retract_embed p ▸ derives_retract d, derives_embed⟩

/-- Control: `DerivesF` reaches quantified formulas, so the transfer is not vacuous. -/
theorem reaches_quantified (a : Ty) (u : F) :
    DerivesF (impliesF (.disj (.bind .univ a u) (.bind .univ a u)) (.bind .univ a u)) :=
  DerivesF.taut _

end M2.SectionABridge

#print axioms M2.SectionABridge.embed_imp
#print axioms M2.SectionABridge.embed_injective
#print axioms M2.SectionABridge.embed_subst
#print axioms M2.SectionABridge.embed_ready
#print axioms M2.SectionABridge.derives_embed
#print axioms M2.SectionABridge.retract_embed
#print axioms M2.SectionABridge.derives_retract
#print axioms M2.SectionABridge.conservative
#print axioms M2.SectionABridge.reaches_quantified
