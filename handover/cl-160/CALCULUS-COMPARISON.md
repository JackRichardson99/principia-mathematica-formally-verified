# GTrace and XTrace after CL-148 to CL-154 (CL-155)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
No new separation or equivalence result. Equivalence is not inferred from the
absence of a separating formula.

## What stands

- `GTrace` derives exactly `XTrace` plus existential contraction at admissible
  bodies (`Cons911.gtrace_iff_xc`, CL-096), and adds nothing at elementary
  bodies (`plain_conservative`).
- Both keep their derivations under context extension (`ContextMetaX.weakenX`,
  `weakenG`, #176).

## Does the new substitution theory give a route to generalized ∗9·11?

Not through substitution of elementary terms. The images contain no quantifier,
so a quantifier-free body stays quantifier-free (`PredSubst.plain_sb`): no
admissible substitution instance of ∗9·11 at an elementary body is ∗9·11 at a
quantified body. Generalized ∗9·11 would follow from substituting *quantified
formulas* into the elementary ∗9·11 instances, but admitting that substitution
at ∗9·11 is the same strength as generalized ∗9·11 itself, so using it would be
circular. Neither renaming (CL-138) nor context results (CL-149) change the set
of bodies at which ∗9·11 applies.

## Approaches examined, none carried to a result

| Approach | Status |
| --- | --- |
| Rule elimination (derive g911 in `XTrace`) | blocked at the step that needs Wa ∨ Wb ⊃ (∃x)Wx at a quantified W |
| Derivation normalization | no normal-form theorem for `XTrace` exists to work from |
| Restricted admissibility | elementary bodies only (`plain_conservative`) |
| Separating interpretation | none found; contraction is valid in every standard interpretation, and `Trace` is unsound for `evalF` (#143) |
| Structural invariants | none found that `XTrace` keeps and `GTrace` breaks |
| Fragment conservativity | as above |

The question stays open (`OPEN-MATHEMATICAL-QUESTIONS.md`).
