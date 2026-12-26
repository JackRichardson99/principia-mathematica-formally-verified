# Open mathematical questions after CC-065

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Continues `handover/cc-044/OPEN-MATHEMATICAL-QUESTIONS.md`. No entry infers
non-derivability from a failed attempt.

## Open

**M2**
1. Is `GTrace` stronger than `XTrace`? Equivalent to the medial law for one matrix
   in `XTrace` (`xtrace_forms`, `medial_needed_once`).
2. ∗9·31 in `Trace`.
3. ∗9·21 to ∗9·521 in `Trace` at quantified matrices.
4. Is `TTrace` conservative when there are functions into individuals?

**M3**
5. Is A conservative over its fragment with predicative binders?
6. Is A0 conservative over `GTrace` for formulas that bind function variables?
   (For first-order ones, yes: `four_agree`.)
7. Is f ≡ g ⊃ (F f ≡ F g) derivable in A? All our models validate it.
8. Which form of ∗13·101 does ∗14 need?
9. PM p. 61: any fixed order in place of the lowest. What survives?
10. C = D for a context with few names. The proof needs four fresh ones.
11. Reducibility for functions whose arguments are built from propositions alone:
    not covered by `A_not_redN`.
12. Typical ambiguity for one group of individuals at a time.
13. Which results of ∗13 can be proved *inside* the fragment `HTrace`? The
    underivability results carry over; the derivations were not re-checked.
14. Has every M2 theorem in the flat fragment a derivation inside it?

## Questions of interpretation

15. ∗12·11: only for function letters, or for any expression in two variables? C = D
    under p. 173 depends on it.
16. "Predicative when it is a matrix": strict or literal? The literal reading
    contains reducibility at every number of arguments.
17. "Same type" in ∗10·121: with or without order?

## Closed since CC-044 (numbers of that list)

| No. | Answer | Lean |
|---|---|---|
| 5 | A does not give ∗12·1 for functions of functions either | `A_not_unary_high` |
| 6 | comprehension adds no first-order theorem; it does add others | `fo_conservative`, `not_conservative` |
| 8, first half | yes: ∗13·101 is strictly weaker, and is exactly the collapse of the degrees of identity | `subst_iff_degree`, `substitution_strictly_between` |
| 11 | predicative binders do lose generality in M3 | `unrestricted_proves_more` |
| 12 | A is not conservative over M2; for first-order formulas it is | `not_conservative_M2`, `four_agree` |
| 14 | no | `not_conservative_M2` |
