# Open foundational questions (for Codex and Jack)

1. **∗9·31:** should `AtStep.univExist` be adopted (#132), or should ∗9·31 stay unproved under the unchanged calculus?
2. **Empty domain:** should M2 build in "any type has at least one member" (1910 p. 68), keep it as a hypothesis as now, or follow the narrower "there is something" (pp. 20–21)?
3. **Typical ambiguity:** real variables have one simple type in M2. Should they become order-polymorphic before ∗10's quantification over φ? (CL-042)
4. **Ramified indexing:** should `F` be indexed by #121's `RTy`, and at which number (∗10·5 or ∗12)?
5. **Trace conservativity:** a proof-theoretic form needs a Section A completeness proof, or a cut-style argument for Trace.
6. **The StepsHold provision over `Unit`** is assumed in #134. A proof would need step soundness when an existential type is not realized, which is false in general (#131 `steps_can_fail`).
7. **Substitution for Trace:** a substitution theorem is needed to lift Section A theorems to quantified instances (∗10 roadmap step 2).
8. **∗2·33 fixture:** #81 or #50 (#111).
9. **∗9·6:** is the "same type" assertion a theorem, a type rule or a remark?
10. **General ∗9·21:** the #129 method (forced prenex order, one instantiation) does not extend to all compound bodies. With φx = (∃y).A(x,y) and ψx = (∃y).B(x,y), the forced order puts an existential before the universal it would have to be matched with. This is a pen-and-paper analysis, not machine-checked. The candidate routes are multiple instances with contraction, an induction-based extension of ∗1–∗5 to quantified propositions, or a restricted lemma.
