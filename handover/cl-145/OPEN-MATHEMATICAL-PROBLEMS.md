# Open mathematical problems after CL-135 to CL-145

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Each item says what is proved, what is not, and where the evidence is.

1. **Is the supply hypothesis of `Trace.rename_any` necessary?** Proved: with an
   unbounded supply of names of each declared type in the target context, every
   type-preserving renaming preserves traces (`RenameGen.Trace.rename_any`).
   Without supply, renaming is proved only when it is safe at every recorded
   generalization (`TraceR.rename`). No counterexample is known or claimed.
2. **Recording the existing ∗9 traces.** The supply-free route needs the
   derivations in `TraceR`. The ∗9 traces were built in `Trace`; rebuilding
   them through `TraceR`, or a generic way to read the generalized names of a
   given derivation, is not done.
3. **Substitution of terms for names (levels 2 and 3).** First obstacle: the
   witness of ∗9·1 and ∗10·1 must be a name (`SubstLevels.witness_obstruction`).
   Open whether a term-witness form of ∗9·1 is derivable in `Trace`.
4. **Substitution of formulas for proposition names (levels 4 and 5).**
   Quantifier-free formulas need a formula-level substitution and its side
   condition lemmas; quantified formulas leave the propositional rules
   (`SubstLevels.plain_obstruction`), so the calculus as it stands cannot take
   them. Changing that is a decision, not a proof task.
5. **Is `GTrace` strictly stronger than `XTrace`?** Equivalent to whether
   `XTrace` derives existential contraction at every admissible quantified
   body (`Cons911.gtrace_iff_xc`). See `CALCULUS-STRENGTH.md`.
6. **Renaming in the experimental calculi.** `rename_any` is proved for
   `Trace` only; the analogue for `XTrace` and `GTrace` is expected but not proved.
7. **∗9 completion.** 25 of the 32 ∗9 assertions hold for any type-correct
   names; none holds for arbitrary values of its real variables
   (`STAR-9-COMPLETION-MATRIX.csv`). ∗9·31 has no unconditional proof in the
   unchanged calculus; ∗9·6 to ∗9·63 are partially formalized.
8. **Dependency proposals.** Nine ledger dependency changes are proposed and
   not applied (`DEPENDENCY-CORRECTIONS.csv`); two are applied on #159,
   provisionally. Each needs review against the page.
9. Earlier open problems are in `handover/complete/OPEN-RESEARCH-PROBLEMS.md`
   and `handover/cl-134/` and are not repeated here.
