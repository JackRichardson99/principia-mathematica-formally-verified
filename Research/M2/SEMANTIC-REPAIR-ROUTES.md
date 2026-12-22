# Repairing the semantic interpretation (CL-083, CL-085)

Status: experimental, AI-drafted, pending independent review by Codex. The
original interpretation (`evalF`, `Realizes`), its empty-domain experiments
and the original calculi are unchanged.

Files: `Research/M2/SupportedSoundness.lean` (namespace `M2.SectionB.SupS`)
and `Research/M2/NonvacuityCertificates.lean` (namespace `M2.SectionB.Cert`).

## The starting point

- `trace_unsound`: the original `Trace` derives, without axioms, a formula
  that is false in a model of `ctxO`. The derivation is one ∗9·1 instance with
  a body containing `(∃f : ind → ind)φ`, then `unfoldDef` with ∗9·05 inside
  it.
- So no theorem of the form "every `Trace` derivation is true in every model"
  holds under the current interpretation, whatever its hypothesis on the
  steps. The repair has to change either the interpretation or the class of
  derivations covered.

## Route A: a complete typed interpretation

- **Idea.** Give every type values: `ind` the domain, `prop` the
  propositions, `a → b` the functions. Then every type is inhabited when the
  domain is, and every definitional step is an equivalence. That includes
  ∗9·05 at `ind → ind`, and with it `badF`'s step.
- **Justification.** This is the standard semantics of simple type theory.
  It makes the existential range over the intended values, and it does not
  redefine the existential.
- **Required assumptions.** A non-empty domain. The current interpretation's
  treatment of empty domains stays as a separate experiment.
- **Expressive limits and obstacles.**
  - Lean will not accept a value type with a constructor `Val → Val`.
  - A typed denotation, with the meaning of `a → b` as Lean functions, needs
    evaluation guided by typing. `Has` is a `Prop`, so it cannot be recursed
    on to produce data. Evaluation would have to infer types from the
    context and the binder stack.
  - The term-level quantifier `all` needs care.
- **Compatibility.** A second interpretation, not a replacement. Countermodels
  built in the current interpretation (for example `instance_invalid`) would
  have to be rebuilt in the new one.
- **Status.** Not implemented. Only this route could recover soundness of the
  whole original calculus, and with it non-derivability in `Trace` itself.

## Route B: restricting to the supported fragment

- **Idea.** Restrict soundness to formulas whose binder types have values:
  `ind`, `prop`, `ind → prop`, `ind → ind → prop`, `prop → prop` and
  `prop → prop → prop`.
- **Why it cannot stand alone.** `Trace` derivations do not stay in that
  fragment. ∗9·1 accepts any typed body, including one with an
  `ind → ind` binder. `badF` is the counterexample to closure. So route B on
  its own would need a change to `Ready` in the original calculus, which is
  not allowed. Its useful form is route C.

## Route C: local step obligations (implemented)

- **Idea.** `TraceS` and `XTraceS` are the original and the extended
  calculus, with one condition added. The source of each definitional step
  used by `context` and `unfoldDef` must have its existential binders at
  supported types (`exS u = true`).
  - The axioms, detachment, ∗9·13 and `fold` are unchanged. `fold` needs no
    condition, because a definiendum always follows from its definiens
    (`definiens_implies`).
  - `TraceS.toTrace` and `XTraceS.toX` embed the sub-calculi in the
    originals.
- **Soundness.** `soundS` and `xsoundS`. The only hypothesis is an inhabitant
  of the domain. In every model of the context, every conclusion is true.
- **Non-vacuity (CL-084).** `ctxO_models` gives models of `ctxO` over
  `Unit`, `Bool` and `Nat`. `mono_in_singleton` evaluates ∗9·21 at the #135
  bodies in the singleton model.
- **Coverage.**
  - `PX_tracedS`: #136's derivation of the #135 prenex form is a `TraceS`
    derivation.
  - `chainXS`: every source in #136's 18-step chain passes the check.
  - `pm921_exampleS`: so ∗9·21 at the #135 bodies is derived in `XTraceS`,
    and `pm921_example_true` makes it true in every model.
  - Whether `pm921_general` (#138) is an `XTraceS` derivation in general is
    not proved. Its sources are all built from admissible formulas, whose
    existentials are over individuals, so the check should pass. Re-deriving
    it is mechanical but has not been done.
- **Limits.** Non-derivability is recovered only for the sub-calculus.
- **Historical implications.** None. The condition is a modern restriction
  forced by the interpretation, not a reading of ∗9.

## CL-085: the four conditional results

| Original (vacuous) | Formula | Countermodel | Recovered |
|---|---|---|---|
| `instance_not_derivable` (#135) | `MI s₁ s₂ s₃ s₄`, the matrix instance of the forced prenex form, with `s₂ ≠ 12` | `instance_invalid`: `σO` with `RA = (a, b) ≠ (s₁, s₂)`, `RB` false; a model of `ctxO` (`σO_models`) | `instance_not_derivableS`: not derivable in `TraceS` |
| `contraction_instance_not_derivable` (#135) | `MCI s₁ s₂ s₃` with `s₃ ≠ 12` | `contraction_instance_invalid`, a model of `ctxO` | `contraction_instance_not_derivableS`: not derivable in `TraceS` |
| `uu_instance_not_derivable` (#137) | `MUI s₁ s₂ s₃ s₄` | `uu_instance_invalid` | on the branch stacked on #137 (separate PR) |
| `eu_instance_not_derivable` (#137) | `MEI s₁ s₂ s₃ s₄` | `eu_instance_invalid` | on the branch stacked on #137 (separate PR) |

In each case:

- the countermodel is a model of the context;
- the domain is inhabited, which is all `soundS` needs;
- so the recovered theorem has no other hypothesis.

Non-derivability in the full `Trace` is **not** recovered, and cannot be
under the current interpretation, because `Trace` is unsound there.

The semantic corollary of #138 is recovered independently, without any
soundness theorem, as `ISound.pm921_valid` (#143). The invalid intermediate
instances and ∗9·21 itself stay apart: the instances are false in models of
`ctxO`, and ∗9·21 is true in every model.
