# Results by kind of claim (CL-070 to CL-089)

Four kinds of claim are kept apart. **Syntactic derivability** means a
derivation exists in a named calculus. **Semantic soundness** means every
derivable formula is true in every model of its context. **Non-vacuity**
means a soundness hypothesis is met by a real model. **Non-derivability**
needs a soundness theorem whose hypotheses are met, together with a
countermodel. A formula's being invalid never shows it is non-derivable by
itself.

## Syntactic derivability (no semantic assumption)

- **General ∗9·21 in the extended calculus**, under four side conditions:
  `GenX.pm921_general` (#138), axiom-free.
- **∗2·1 for formulas of every type**, given names of every type:
  `ISound.id_generalT` (#143).
- **Restricted extension** (#139):
  - ∗2·1 holds in general.
  - ∗9·21 holds at the #135 bodies, and whenever ψ is elementary and φ has no
    top-level ∀.
  - The general case is open.
- **∗1·3–∗1·6 at any admissible formulas** (#141, linear schemas). ∗1·2 is not
  linear.
- **Conditional results.** Contraction (#140) and Section A transport (#142)
  hold relative to ∗9·11 at non-elementary bodies.
- **∗9·11 at a body is interderivable with contraction at its existential**:
  `S911.g911_iff_con` (#146), axiom-free.
- **Without ∗1·2.** Fourteen Section A propositions are derivable without ∗1·2,
  and are rechecked in `DerivesC`. `transportC` carries every such derivation
  to quantified instances with no assumption (#146).

## Semantic soundness

- **Full `Trace` is unsound** under `evalF`: `SupS.trace_unsound` (#144).
- **The supported sub-calculi `TraceS` and `XTraceS` are sound**, given one
  individual: `soundS` and `xsoundS` (#144).
- **The old soundness theorems are vacuous.** Their hypotheses hold exactly
  when the context has no model: `Defect.stepsHold_iff` (#143).

## Non-vacuity

- **Models.** The shared context `ctxO` has models over one, two and infinitely
  many individuals (#144).
- **Applications.** `soundS` and `xsoundS` are each applied to a real
  derivation in a real model: `RegressionGuards` (#147).

## Non-derivability

- **#135 and #137.** The four instance results are recovered for `TraceS` only
  (#144, #145). Non-derivability in full `Trace` is not established.
- **∗9·21 with no names.** It is not derivable in the empty context:
  `ISound.pm921_needs_names` (#143), axiom-free.
- **∗1·2 is independent** of ∗1·3–∗1·6 and ∗1·11. Sixty-five Section A
  propositions are not derivable without ∗1·2, by three finite matrices
  checked in Lean (#146). Another 109 are undetermined.

## Semantic validity (separate from derivability)

- **∗9·21 is valid**, proved directly: `ISound.pm921_valid` (#143).
