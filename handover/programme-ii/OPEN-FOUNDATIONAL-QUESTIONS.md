# Open foundational questions (for Codex and Jack)

1. **∗9·31:** should `AtStep.univExist` be adopted (#132), or should ∗9·31 stay unproved under the unchanged calculus?
2. **Empty domain:** should M2 build in "any type has at least one member" (1910 p. 68), keep it as a hypothesis as now, or follow the narrower "there is something" (pp. 20–21)?
3. **Typical ambiguity:** real variables have one simple type in M2. Should they become order-polymorphic before ∗10's quantification over φ? (CL-042)
4. **Ramified indexing:** should `F` be indexed by #121's `RTy`, and at which number (∗10·5 or ∗12)?

   **Correction, 23 December 2026 (CC-001).** The claim above that ∗10·5 needs
   quantification over functions, or orders, is wrong. The printed ∗10·5
   (1910, p. 155) is `(∃x).φx.ψx .⊃: (∃x).φx : (∃x).ψx`: its only apparent
   variable is x. No numbered proposition of ∗10 or ∗11 binds a function; the
   first to do so is ∗12·1 (p. 174). The earlier wording is kept as the
   record. See `handover/cc-012/HISTORICAL-PREMISE-CORRECTIONS.md`. Item 3's
   phrase “∗10's quantification over φ” rests on the same error.

5. **Trace conservativity:** a proof-theoretic form needs a Section A completeness proof, or a cut-style argument for Trace.
6. **The StepsHold provision over `Unit`** is assumed in #134. A proof would need step soundness when an existential type is not realized, which is false in general (#131 `steps_can_fail`).
7. **Substitution for Trace:** a substitution theorem is needed to lift Section A theorems to quantified instances (∗10 roadmap step 2).
8. **∗2·33 fixture:** #81 or #50 (#111).
9. **∗9·6:** is the "same type" assertion a theorem, a type rule or a remark?
10. **General ∗9·21:** the #129 method (forced prenex order, one instantiation) does not extend to all compound bodies. With φx = (∃y).A(x,y) and ψx = (∃y).B(x,y), the forced order puts an existential before the universal it would have to be matched with. This is a pen-and-paper analysis, not machine-checked. The candidate routes are multiple instances with contraction, an induction-based extension of ∗1–∗5 to quantified propositions, or a restricted lemma.

## Correction (22 Dec 2026)

> **Correction, 22 Dec 2026.** Applied after review by Codex. The text above is kept unchanged as the record. See #143 (the defect and the audit), #144 (supported soundness) and #145 (#137's recovery).
>
> - **Vacuous original theorems:** `semantic_conservativity` and `derives_tautology` are vacuous. They assume `StepsHold ctxA Unit`, and `valuation_models` gives a model of `ctxA`, so that hypothesis is false.
> - **Unaffected syntactic results:** `embed_derives` (the embedding of Section A into `Trace`) is unaffected.
> - **The semantic counterexample:** Full `Trace` is unsound under `evalF`: `SupS.trace_unsound` (#144) derives a formula that is false in a model of `ctxO`.
> - **Recovered in the restricted sound calculi:** None yet. Semantic conservativity is not recovered.
> - **Still open in the original calculi:** Conservativity of the extension over the original calculus is open. It needs a sound semantics for the full calculus or a syntactic translation.
>
> Results recovered in `TraceS` or `XTraceS` hold only in those restricted sound calculi. They do not establish non-derivability in the original `Trace` or the unrestricted `XTrace`.
