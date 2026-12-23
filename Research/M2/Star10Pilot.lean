import Research.M2.Star10Advance

/-
CL-172 · ∗10 pilot: ∗10·14, the first proposition of ∗10 proved from the
primitives. Experimental, AI-drafted, pending review by Codex. `Trace` and
`Solution.lean` are unchanged. The reading of ∗10·14 is the standard one:

  ∗10·14. ⊢ :. (x).φx : (x).ψx : ⊃ : φy . ψy
  Dem. [∗10·1] ⊢ : (x).φx ⊃ φy and ⊢ : (x).ψx ⊃ ψy. [∗3·47] ⊢ . Prop

It has not been re-checked against the 1910 page image in this session.

The route (`pm1014`): ∗10·1 at φ and at ψ (`Star10.pm101_general`), the two
asserted lines joined by ∗3·2 (the implicit ∗3·03 of the printed proof), and
∗3·47 at the four quantified and instantiated formulas. ∗3·2 and ∗3·47 are both
derivable without ∗1·2 (`Search.free_3_2`, `Affine.free_3_47`, CL-104), so the
result is in `XTrace` through `Star10.liftC`; generalized ∗9·11 (`GTrace`) is
not used. `pm1014_in_G` records it in `GTrace`, the approved working calculus
(Decision 7), where the typed semantics applies.

Dependencies on ∗9, recorded: ∗9·1 (`Trace.pm91`) and the extended ∗9·05 step
(`XAtStep.ext05`) inside ∗10·1, and ∗2·1 at a quantified formula
(`pm21_general`). φ and ψ range over bodies at the individual type that are
`Good` (every existential binder at an individual); no order or ramified type
is involved, so no decision about orders is needed at this point.
-/
namespace M2.SectionB.Star10P
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs S911 Star10
open M2.TwoBinder

variable {G : Ctx}

/-- The four formulas of ∗10·14: (x).φx, (x).ψx, φy, ψy. -/
def σ14 (p q : F) (y : Nat) : Nat → F
  | 0 => every p
  | 1 => every q
  | 2 => instantiateF (free y) p
  | 3 => instantiateF (free y) q
  | _ => every p

theorem adm14 {p q : F} {y : Nat} (hy : G y = some .ind) (hp : BodyAt G .ind p) (hq : BodyAt G .ind q)
    (gp : Good (every p)) (gq : Good (every q)) : Adm G (σ14 p q y) where
  ready i := by
    match i with
    | 0 => exact ⟨hp.1, hp.2⟩
    | 1 => exact ⟨hq.1, hq.2⟩
    | 2 => exact pm915_open hp (Has.var hy) True.intro
    | 3 => exact pm915_open hq (Has.var hy) True.intro
    | _+4 => exact ⟨hp.1, hp.2⟩
  good i := by
    match i with
    | 0 => exact gp
    | 1 => exact gq
    | 2 => exact good_open gp y
    | 3 => exact good_open gq y
    | _+4 => exact gp

/-- ∗10·14 as the Section A schema (p ⊃ r).(q ⊃ s) ⊃ (p.q ⊃ r.s) reads it at σ14. -/
abbrev goal1014 (p q : F) (y : Nat) : F :=
  tr (σ14 p q y) (Principia.imp (Principia.PM_3_01 (.var 0) (.var 1)) (Principia.PM_3_01 (.var 2) (.var 3)))

/-- **∗10·14**, at every pair of admissible bodies, in `XTrace`. -/
theorem pm1014 (sup : Supply G) {p q : F} {y : Nat} (hy : G y = some .ind)
    (hp : BodyAt G .ind p) (hq : BodyAt G .ind q) (gp : Good (every p)) (gq : Good (every q)) :
    XTrace G (goal1014 p q y) := by
  have A := adm14 hy hp hq gp gq
  have h1 : XTrace G (impliesF (every p) (instantiateF (free y) p)) := pm101_general sup hy hp gp
  have h2 : XTrace G (impliesF (every q) (instantiateF (free y) q)) := pm101_general sup hy hq gq
  have comp := liftC sup A (Principia.NoTaut.Search.free_3_2
    (Principia.imp (.var 0) (.var 2)) (Principia.imp (.var 1) (.var 3)))
  have h12 := XTrace.detach h2 (XTrace.detach h1 comp)
  have h347 := liftC sup A Principia.NoTaut.Affine.free_3_47
  exact XTrace.detach h12 h347

/-- The same in `GTrace`. -/
theorem pm1014_in_G (sup : Supply G) {p q : F} {y : Nat} (hy : G y = some .ind)
    (hp : BodyAt G .ind p) (hq : BodyAt G .ind q) (gp : Good (every p)) (gq : Good (every q)) :
    GTrace G (goal1014 p q y) :=
  .ofX (pm1014 sup hy hp hq gp gq)

/-- The goal written out: (x).φx . (x).ψx ⊃ φy . ψy, with the product of ∗3·01. -/
theorem goal1014_eq (p q : F) (y : Nat) :
    goal1014 p q y = impliesF (.neg (disj (.neg (every p)) (.neg (every q))))
      (.neg (disj (.neg (instantiateF (free y) p)) (.neg (instantiateF (free y) q)))) := rfl

end M2.SectionB.Star10P

#print axioms M2.SectionB.Star10P.adm14
#print axioms M2.SectionB.Star10P.pm1014
#print axioms M2.SectionB.Star10P.pm1014_in_G
#print axioms M2.SectionB.Star10P.goal1014_eq
