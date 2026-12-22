# The soundness defect and its consequences (CL-081, CL-082)

- **The defect.** `StepsHold G α` and `XStepsHold G α` each hold exactly when
  `G` has no model (#143, `stepsHold_iff`, `xstepsHold_iff`). So every theorem
  that assumed one of them is vacuous.
- **The audit.** `Research/M2/SOUNDNESS-DEPENDENCY-AUDIT.csv` on #143 lists 32
  rows. Each is classified as vacuous, conditional with satisfiable hypotheses,
  independently valid, unaffected syntactic derivation, or needing further
  examination.
- **Correction notices.** Notices for #131, #134, #135, #136, #137, #138, #139
  and DUAL-CALCULUS-COMPARISON are prepared in `CORRECTION-NOTICES.md` on
  #143. None has been applied. The original files, failing hypotheses and
  counterexamples are kept as they were.
- **Recovery.**
  - #135's and #137's four results are recovered for the supported sub-calculus
    (#144, #145).
  - #138's semantic corollary is replaced by the direct validity proof
    `pm921_valid` (#143).
  - The semantic conservativity on #134 is not recovered.
- **Guards.** #147 makes CI fail if a theorem taking either impossible
  hypothesis is added without being registered as vacuous.
