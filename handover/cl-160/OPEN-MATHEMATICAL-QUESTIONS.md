# Open mathematical questions after CL-160

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Earlier lists: `handover/cl-145/OPEN-MATHEMATICAL-PROBLEMS.md`,
`handover/complete/OPEN-RESEARCH-PROBLEMS.md`.

1. **Strengthening of `Trace` with finitely many names.** If a formula over the
   names of G' is derivable in an extension of G', is it derivable in G'? This
   is exactly what removing the supply assumption of `rename_any` needs
   (`rename_via_extension`). Proved only when G' has a supply.
2. **The candidate counterexample.** Is (y). ∼R(0, y) ∨ R(0, y) derivable in
   `Trace` over the context with one individual name 0 and a relation name?
   A negative answer would show the supply necessary. A proof needs a
   non-semantic invariant, because the formula is valid.
3. **Term witnesses.** Is φt ⊃ (∃x).φx derivable in `Trace` for an elementary
   term t that is not a name? If so, the witness condition of `TraceW.subst`
   could be dropped.
4. **Recording the ∗9 traces.** Rebuilding the 25 name-general traces through
   `TraceW` (or a generic reading of the witness and generalized names of a
   derivation) would let `TraceW.subst` apply to them. Not done.
5. **Formula substitution.** A compound formula for a proposition name keeps
   the propositional rules only if it is quantifier-free; a substitution theorem
   for quantifier-free formulas needs formula-level substitution for atoms and
   its side-condition lemmas. Quantified formulas leave the calculus.
6. **Substitution in `TraceS` and the experimental calculi.** Expected to go
   through with the same conditions (and the witness condition at `g911`), not
   proved.
7. **Is `GTrace` strictly stronger than `XTrace`?** Equivalent to existential
   contraction at quantified bodies in `XTrace` (`gtrace_iff_xc`).
8. **The five assertions without fixed-name verification.** ∗9·31 has only a
   conditional proof in the unchanged calculus (its success in the extended
   calculi is experimental, not historical). ∗9·6, ∗9·61, ∗9·62 and ∗9·63 are
   typing metatheory, only partly formalized; their obstruction is
   representation (the ramified type distinctions), not derivability.
9. **∗3·22's printed citation** needs a page reading before any ledger change.
10. **∗5·54**: whether the printed Transp is ∗2·03 (possible, because ≡ is a
    negation in this encoding) or ∗2·16 is a question about PM's intended step.
