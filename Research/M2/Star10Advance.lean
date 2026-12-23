import Research.M2.Star10Readiness

/-
CL-122 · A controlled advance into ∗10, isolated from the baseline.
Experimental, AI-drafted, pending review by Codex. `Trace` and `Solution.lean`
are unchanged. The readings of ∗10·24 and ∗10·25 are the standard ones and
have not been checked against the 1910 page images.

Dependencies on ∗9, recorded per result:
* ∗10·24 uses only ∗9·1 (`Trace.pm91`), at any body. It holds in `Trace`.
* ∗10·25 uses ∗10·1 (`pm101_general`: `XTrace`, the extended ∗9·05 step and
  ∗2·1 at a quantified formula), ∗9·1, and Syll at quantified formulas
  (`S911.syll`: ∗1·6 in `XTrace`). It needs one individual name in the context,
  as PM's ∗10·25 does, and nothing from generalized ∗9·11 (`GTrace`).
-/
namespace M2.SectionB.Star10A
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs S911 Star10
open M2.TwoBinder

variable {G : Ctx}

/-- ∗10·24, `φy . ⊃ . (∃x).φx`, at every body, in the unchanged calculus. -/
theorem pm1024 {p : F} {y : Nat} (hy : G y = some .ind) (hp : BodyAt G .ind p) :
    Trace G .original (impliesF (instantiateF (free y) p) (ex p)) :=
  Trace.pm91 hy hp

/-- ∗10·25, `(x).φx . ⊃ . (∃x).φx`, at every admissible body, in `XTrace`. -/
theorem pm1025 (sup : Supply G) {p : F} {y : Nat} (hy : G y = some .ind)
    (hp : BodyAt G .ind p) (gU : Good (every p)) (gE : Good (ex p)) :
    XTrace G (impliesF (every p) (ex p)) := by
  have rz : Ready G (instantiateF (free y) p) := pm915_open hp (Has.var hy) True.intro
  exact syll sup hp gU rz (good_open gU y) hp gE
    (pm101_general sup hy hp gU) (.base (pm1024 hy hp))

/-- The result is not vacuous: in `GTrace`, which contains `XTrace`, it gives
    a theorem valid in every typed model (`tgsound` applies to any `GTrace`
    derivation; see CL-120). -/
theorem pm1025_in_G (sup : Supply G) {p : F} {y : Nat} (hy : G y = some .ind)
    (hp : BodyAt G .ind p) (gU : Good (every p)) (gE : Good (ex p)) :
    GTrace G (impliesF (every p) (ex p)) :=
  .ofX (pm1025 sup hy hp gU gE)

end M2.SectionB.Star10A

#print axioms M2.SectionB.Star10A.pm1024
#print axioms M2.SectionB.Star10A.pm1025
#print axioms M2.SectionB.Star10A.pm1025_in_G
