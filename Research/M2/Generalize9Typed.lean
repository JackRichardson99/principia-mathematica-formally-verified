import Research.M2.Generalize9
import Research.M2.TypedSemantics

/-
CL-118 · Corollaries of the name-generalized ∗9 entries in the experimental
calculi and in the typed semantics. Experimental, AI-drafted, pending review by
Codex. Each holds because XTrace and GTrace contain Trace (`.base`) and because
Trace is sound in every typed model over an inhabited domain (`tsound`, CL-102).
No result here is native to XTrace or GTrace: entries proved only in those
calculi would need their own renaming theorem, which is not proved.
-/
namespace M2.SectionB.Generalize9T
open T F Q Rename9 Generalize9 XScope G911X

/-- A trace in the unchanged calculus gives the same formula in XTrace and GTrace,
    and its validity in every typed model over an inhabited domain. -/
theorem lift {G : Ctx} {u : F} (d : Trace G .original u) :
    XTrace G u ∧ GTrace G u ∧
      ∀ (α : Type) (_ : α) (σ : Nat → Typed.TV α), Typed.TModels G σ → ∀ ρ, Typed.tF σ u ρ :=
  ⟨.base d, .base d, fun _ x σ m ρ => Typed.tsound x d σ m ρ⟩

#print axioms M2.SectionB.Generalize9T.lift

-- One instance written out: ∗9·4 for any distinct names, in all three calculi
-- and in the typed semantics.
abbrev f94 (x p f r : Nat) : F :=
  applyF (ρ4 x p f r) (Scope94.assocF Scope934.fixed Scope94.other (Scope94.boundP univ))

theorem pm94_all {G : Ctx} {x p f r : Nat} (n : Names4 x p f r)
    (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop))
    (hr : G r = some .prop) :
    XTrace G (f94 x p f r) ∧ GTrace G (f94 x p f r) ∧
      ∀ (α : Type) (_ : α) (σ : Nat → Typed.TV α), Typed.TModels G σ → ∀ ρ, Typed.tF σ (f94 x p f r) ρ :=
  lift (pm94_general n hx hp hf hr)

end M2.SectionB.Generalize9T

#print axioms M2.SectionB.Generalize9T.pm94_all
