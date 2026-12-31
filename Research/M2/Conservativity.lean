import Calculus
import Research.M2.TraceSoundness

/-
CL-041 · Section A inside the ∗9 calculus.

CORRECTED 30 December 2026. `semantic_conservativity` and `derives_tautology` are VACUOUS.
Both assume `StepsHold ctxA Unit`, which is false, because `valuation_models` gives a
model of `ctxA`. So this file shows no "absence of new propositional consequences",
not even in the semantic sense. The syntactic embedding (`embed_derives`) and
`emb_eval` stand.

* `emb`: Section A formulas into M2, each schematic letter p_i as the
  proposition name i. `ctxA` declares every name as a proposition.
* `emb_plain`, `emb_ready`: embedded formulas are elementary and well formed.
* `embed_derives`: every Section A derivation becomes a `Trace` derivation, rule
  for rule: ∗1·2–∗1·6 go to the elementary constructors, and ∗1·11 to `detach`.
  The first-edition ∗1·5 matches `Trace.pm15`.
* `emb_eval`: the embedding preserves the propositional interpretation.
* `semantic_conservativity` (vacuous, see above): if the extended calculus derives an embedded
  formula, and its definitional steps are equivalences over `Unit`, then the
  formula is a classical tautology.

This was meant as an embedding plus a soundness argument, not proof-theoretic
conservativity. That would need Section A's completeness for tautologies,
which is not proved here. AI-drafted, pending review.
-/
namespace M2.Conservativity
open Principia M2 M2.SectionB M2.TwoBinder M2.Soundness M2.TraceSoundness T

def emb : Principia.Formula → SectionB.F
  | .var i => .atom (free i)
  | .neg p => .neg (emb p)
  | .disj p q => .disj (emb p) (emb q)

def ctxA : Ctx := fun _ => some .prop

theorem emb_plain (p : Principia.Formula) : Plain (emb p) := by
  induction p with
  | var _ => exact True.intro
  | neg _ ih => exact ih
  | disj _ _ ih jh => exact ⟨ih, jh⟩

theorem emb_ready (p : Principia.Formula) : Ready ctxA (emb p) := by
  induction p with
  | var _ => exact ⟨Has.var rfl, True.intro⟩
  | neg _ ih => exact ih
  | disj _ _ ih jh => exact ⟨⟨ih.1, jh.1⟩, ih.2, jh.2⟩

theorem emb_imp (p q : Principia.Formula) : emb (imp p q) = impliesF (emb p) (emb q) := rfl

/-- Every Section A derivation is a Trace derivation. -/
theorem embed_derives {a : Principia.Formula} (d : Derives a) : Trace ctxA .original (emb a) := by
  induction d with
  | taut p => exact Trace.pm12 (emb_plain p) (emb_ready p)
  | add p q => exact Trace.pm13 (emb_plain p) (emb_plain q) (emb_ready p) (emb_ready q)
  | perm p q => exact Trace.pm14 (emb_plain p) (emb_plain q) (emb_ready p) (emb_ready q)
  | assoc p q r =>
    exact Trace.pm15 (emb_plain p) (emb_plain q) (emb_plain r) (emb_ready p) (emb_ready q) (emb_ready r)
  | sum p q r =>
    exact Trace.pm16 (emb_plain p) (emb_plain q) (emb_plain r) (emb_ready p) (emb_ready q) (emb_ready r)
  | mp _ _ ih jh => exact Trace.detach jh ih

variable {α : Type}

def valuation (v : Nat → Prop) : Nat → Val α := fun i => .truth (v i)

theorem valuation_models (v : Nat → Prop) : Models ctxA (valuation (α := α) v) :=
  fun i a e => by cases e; exact .truth (v i)

/-- The embedding preserves the propositional interpretation. -/
theorem emb_eval (v : Nat → Prop) (ρ : Nat → Val α) (p : Principia.Formula) :
    evalF (valuation v) (emb p) ρ ↔ holds v p := by
  induction p with
  | var _ => exact Iff.rfl
  | neg _ ih => exact not_congr ih
  | disj _ _ ih jh => exact or_congr ih jh

/-- **Vacuous.** Semantic conservativity, given the step provision over `Unit`. The provision
    is false: `ctxA` has a model (`valuation_models`), see `QDefect.stepsHold_iff`. -/
theorem semantic_conservativity {a : Principia.Formula} {m : Method}
    (d : Trace ctxA m (emb a)) (hs : StepsHold ctxA Unit) : ∀ v, holds v a := fun v =>
  (emb_eval (α := Unit) v (fun _ => .invalid) a).mp
    (sound_given_steps d hs (valuation v) (valuation_models v) _)

/-- **Vacuous**, for the same reason. Round trip: a Section A theorem is a tautology by way of
    the embedding. -/
theorem derives_tautology {a : Principia.Formula} (d : Derives a) (hs : StepsHold ctxA Unit) :
    ∀ v, holds v a := semantic_conservativity (embed_derives d) hs

end M2.Conservativity

#print axioms M2.Conservativity.emb_plain
#print axioms M2.Conservativity.emb_ready
#print axioms M2.Conservativity.embed_derives
#print axioms M2.Conservativity.valuation_models
#print axioms M2.Conservativity.emb_eval
#print axioms M2.Conservativity.semantic_conservativity
#print axioms M2.Conservativity.derives_tautology
