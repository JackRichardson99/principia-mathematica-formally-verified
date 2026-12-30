import Research.M2.Restricted921
import Research.M2.SupportedSoundness

/-
CL-085 · Recovery of #137's two conditional non-derivability results, which
assumed the refutable `StepsHold ctxO Nat` (see #143). Experimental,
AI-drafted, pending review.

What is recovered holds for the supported calculus `SupS.TraceS` only. It does not show
that the instances are underivable in the unrestricted `Trace`.

CL-132 (integrated rehearsal): #145 repeated #144's `TraceS` and `soundS`
verbatim, because its branch was stacked on #137. Codex decided on 23 December
that #144's `SupS.TraceS` and `SupS.soundS` are the canonical supported
calculus. #160 (`Recover137Unified.same_calculus`, at 76a046d) proved that the
two copies are the same calculus and that #145's results follow from #144's.
So in the integrated branch the copy is retired, and the two recovered results
are stated over `SupS.TraceS`, with #145's names and #145's hypotheses. The
quantified chain (#145, #168) keeps its own copy, because it cannot import #144.
-/
namespace M2.SectionB.Recover137
open T F Q Scope921 Obs Restricted
open M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport M2.TraceSoundness

/-- #137's (∀,∀) matrix instances: not derivable in the supported sub-calculus. -/
theorem uu_instance_not_derivableS {s₁ s₂ s₃ s₄ : Nat} {m : Method}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₃ : 3 ≤ s₃) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 12) :
    ¬ SupS.TraceS ctxO m (MUI s₁ s₂ s₃ s₄) := fun d =>
  uu_instance_invalid h₁ h₂ h₃ h₄ hy (SupS.soundS (0 : Nat) d _ (σO_models _ _) _)

/-- #137's (∃,∀) matrix instances: not derivable in the supported sub-calculus. -/
theorem eu_instance_not_derivableS {s₁ s₂ s₃ s₄ : Nat} {m : Method}
    (h₁ : 3 ≤ s₁) (h₂ : 3 ≤ s₂) (h₄ : 3 ≤ s₄) (hy : s₂ ≠ 11) :
    ¬ SupS.TraceS ctxO m (MEI s₁ s₂ s₃ s₄) := fun d =>
  eu_instance_invalid h₁ h₂ h₄ hy (SupS.soundS (0 : Nat) d _ (σO_models _ _) _)

end M2.SectionB.Recover137

#print axioms M2.SectionB.Recover137.uu_instance_not_derivableS
#print axioms M2.SectionB.Recover137.eu_instance_not_derivableS
