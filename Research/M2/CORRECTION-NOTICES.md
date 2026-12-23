# Correction notices for the soundness defect (CL-082)

**Applied 22 Dec 2026** on Jack's and Codex's decision: each affected PR
description and document now carries a dated correction, extended to name
#144 and #145 and to separate vacuous theorems, unaffected syntactic results,
the semantic counterexample, recovered results and open questions. The
wording below is the version prepared before review, kept as the record.

These were prepared, not applied, when first written. The original PR descriptions and documents
are left as they were, as the record of the defect. Each notice is meant to
be added beneath the original text, not to replace it, once Jack and Codex
decide. See `SOUNDNESS-DEFECT-REPORT.md` and `SOUNDNESS-DEPENDENCY-AUDIT.csv`.

## PR #131 (CL-040) description and handover programme-ii/MATHEMATICAL-RESULTS.md item 5

> **Correction (22 Dec 2026).** `StepsHold G α` holds exactly when `G` has no
> model over `α` (`Defect.stepsHold_iff`, #143). So `sound_given_steps` is
> vacuous as stated. `steps_can_fail` is true, but it does not show that the
> provision is non-vacuous: the provision fails in every context that has a
> model. `atstep_iff`, with its local hypothesis, is unaffected.

## PR #134 (CL-041), M1-M2-CONSERVATIVITY.md, OPEN-FOUNDATIONAL-QUESTIONS.md item 6, CLAUDE-HANDOVER.md (CL-041)

> **Correction.** `semantic_conservativity` and `derives_tautology` assume
> `StepsHold ctxA Unit`. `valuation_models` gives a model of `ctxA`, so that
> hypothesis is false and both results are vacuous. `embed_derives` is
> unaffected.

## PR #135 (CL-053), STAR-9-21-OBSTRUCTION.md (lines 20, 29 and 53), CLAUDE-HANDOVER.md (CL-053)

> **Correction.** `instance_not_derivable` and
> `contraction_instance_not_derivable` assume `StepsHold ctxO Nat`, which is
> false (`ISound.stepsHold_ctxO_false`, #143). So both are vacuous. The
> countermodels (`instance_invalid`, `contraction_instance_invalid`) and the
> validity results stand. Non-derivability of the instances is not
> established. The statement that the #129 strategy fails therefore rests on
> the invalidity of its instances, not on a non-derivability proof.

## PR #136 (CL-062 to CL-064), EXTENDED-DEFINITIONS-SOUNDNESS.md line 10, EXTENSION-CONSERVATIVITY.md line 12

> **Correction.** `xsound` assumes `XStepsHold G α`, which holds exactly when
> `G` has no model (`Defect.xstepsHold_iff`). So "sound given that every
> extended step is an equivalence" is vacuous. The step equivalences
> `ext03_iff` to `ext06_iff` and `xatstep_iff` stand.

## PR #137 (CL-065), RESTRICTED-STAR-9-21.md

> **Correction.** `uu_instance_not_derivable` and `eu_instance_not_derivable`
> assume `StepsHold ctxO Nat`, which is false. "Blocked" should read: every
> allowed instance has a countermodel. Non-derivability is not established.

## PR #138 (CL-070, CL-071), GENERAL-EXTRACTION.md

> **Correction.** `pm921_general_valid` is vacuous for the same reason. Its
> conclusion is recovered unconditionally, and directly, as
> `ISound.pm921_valid` (#143). The axiom-free derivation `pm921_general` is
> unaffected.

## PR #139 (CL-072), RESTRICTED-EXTENSION-COMPARISON.md last section

> **Correction.** "Semantic soundness of B follows from that of C
> (`RTrace.toX` and `xsound`)" is vacuous. No soundness theorem for B with
> satisfiable hypotheses is available yet (CL-083).

## handover/programme-iii/DUAL-CALCULUS-COMPARISON.md line 10 (#108)

> **Correction.** "Sound under #131's provision" for either calculus is
> vacuous. Both rows await CL-083.
