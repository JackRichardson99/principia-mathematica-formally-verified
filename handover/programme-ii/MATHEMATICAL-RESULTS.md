# Programme II mathematical results (provisional)

1. **Uniform existential import (#126):** d05/d06 hold in every model exactly when the bound type is inhabited; d07/d08 exactly when "b inhabited or a empty".
2. **Regression controls (#127):** 15 controls for the quantified definitions. The syntactic ones fail for their stated reason through `expansion_unique`.
3. **∗9·3 with no premise (#129):** ∗9·21 is derived at a compound body by prenexing. It needs the context to give the name 2 the type ind.
4. **∗9·51, ·511, ·52, ·521 traced (#130).**
5. **Soundness of Trace (#131):** every rule is sound given that its definitional steps are equivalences. That provision fails over the empty domain and holds when existential types are realized.
6. **∗9·31 (#132, experimental):** proved relative to one added ∗9·03 case, univExist. That case is valid over every domain. It does not give d07, and no unrestricted interchange of quantifiers follows. ∗9·31 is not derived from the unchanged calculus.
7. **Binding conventions (#133):** four printed conventions checked by example.
8. **Section A embedding (#134):** every Section A derivation is a Trace derivation, rule for rule. Semantic conservativity holds given #131's provision. #116 gives the proof-theoretic form for the elementary schemata.
9. **Printed routes (#125):** ∗2·38 and ∗4·2 now follow the printed text, with no axioms.

## Correction (22 Dec 2026)

> **Correction, 22 Dec 2026.** Applied after review by Codex. The text above is kept unchanged as the record. See #143 (the defect and the audit), #144 (supported soundness) and #145 (#137's recovery).
>
> - **Vacuous original theorems:** `sound_given_steps` is vacuous. Its hypothesis `StepsHold G α` holds exactly when `G` has no model over `α` (`Defect.stepsHold_iff`, #143). `steps_can_fail` is true, but it does not show that the provision is non-vacuous, because the provision fails in every context that has a model.
> - **Unaffected syntactic results:** Every `Trace` derivation is unaffected as a syntactic derivation. The local result `atstep_iff`, which has a satisfiable hypothesis, stands.
> - **The semantic counterexample:** Full `Trace` is unsound under `evalF`: `SupS.trace_unsound` (#144) derives a formula that is false in a model of `ctxO`.
> - **Recovered in the restricted sound calculi:** `TraceS`, which requires supported existentials in definitional step sources, is sound given one individual (`SupS.soundS`, #144), with certified models.
> - **Still open in the original calculi:** Soundness of full `Trace` cannot hold under `evalF`. A repaired, complete typed interpretation (Route A) is not built.
>
> Results recovered in `TraceS` or `XTraceS` hold only in those restricted sound calculi. They do not establish non-derivability in the original `Trace` or the unrestricted `XTrace`.
