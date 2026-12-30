# Soundness corrections (CL-081 to CL-089; applied 22 Dec 2026)

- **The defect.** `StepsHold G α` and `XStepsHold G α` each hold exactly when
  `G` has no model (`stepsHold_iff`, `xstepsHold_iff`, #143).
- **Unsoundness.** Separately, `Trace` is unsound under `evalF`
  (`trace_unsound`, #144), over every inhabited domain
  (`trace_unsound_every_domain`, #149). The cause is that only six types have
  values (`witnessed_iff_sup`).
- **Corrections applied.** Each correction is dated and sits beneath the
  original text, which is kept.
  - **PR descriptions:** #131, #134, #135, #136, #137, #138, #139.
  - **Research documents:** M1-M2-CONSERVATIVITY.md, STAR-9-21-OBSTRUCTION.md,
    EXTENDED-DEFINITIONS-SOUNDNESS.md, EXTENSION-CONSERVATIVITY.md,
    RESTRICTED-STAR-9-21.md, GENERAL-EXTRACTION.md and
    RESTRICTED-EXTENSION-COMPARISON.md.
  - **Handover documents on #108:** MATHEMATICAL-RESULTS.md,
    OPEN-FOUNDATIONAL-QUESTIONS.md, DUAL-CALCULUS-COMPARISON.md and
    CLAUDE-HANDOVER.md.
  - **Propagation:** the corrections were carried up each stack by merging each
    base into the branch above it. Each one was checked as visible on GitHub
    after it was pushed.
- **What each correction separates:** the vacuous original theorems, the
  unaffected syntactic results, the semantic counterexample, the results
  recovered in the restricted sound calculi, and the results still open in the
  original calculi.
- **The audit.** It is in `SOUNDNESS-DEPENDENCY-AUDIT.csv` (32 rows, #143). The
  notices as prepared before review are in `CORRECTION-NOTICES.md` (#143),
  marked applied.


## Qualification added 23 Dec (CL-102), not a correction

The soundness defect is a mismatch between the calculus and the original
interpretation `evalF`. Under the typed interpretation of CL-102, the same
calculus is sound, and `badF` holds in every typed model (`badF_typed_valid`).
The earlier statements about `evalF` stand unchanged.
