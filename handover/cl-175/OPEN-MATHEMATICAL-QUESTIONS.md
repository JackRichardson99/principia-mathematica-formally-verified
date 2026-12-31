# Open mathematical questions after CL-175

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Updates `handover/cl-160/OPEN-MATHEMATICAL-QUESTIONS.md`. Items closed since
then are listed at the end.

1. **Strengthening of `Trace` with finitely many names** (secondary, Decision 6).
   Unchanged: needed to remove the supply assumption of `rename_any`; the
   candidate (y). ∼R(0, y) ∨ R(0, y) over one individual is undecided.
2. **Term witnesses.** Is φt ⊃ (∃x).φx derivable for an elementary term t that
   is not a name? This is now the only side condition of predicate substitution
   that freshening does not discharge (`wsubst_fresh`), and the reason
   substitution must keep individual names.
3. **Formula substitution.** Compound and quantified images for predicate names
   need substitution of formulas for atoms. For quantifier-free images the
   propositional rules should survive; the lemmas are not written. Quantified
   images at ∗9·11 are as strong as generalized ∗9·11 (item 5).
4. **Non-vacuous soundness of the ∗9 derivations on the quantified branch.**
   The `TraceI` copies show every witness step is at the individual type, but
   copying them into a calculus that is also the supported `TraceS` fails at 50
   context steps whose formulas are schematic in a part. A version of those
   lemmas with supported-type hypotheses on their parts would settle it.
5. **Is `GTrace` strictly stronger than `XTrace`?** Unchanged; equivalent to
   existential contraction at quantified bodies in `XTrace`.
6. **∗9·31 in the unchanged calculus.** Still only conditional; the extended
   route is experimental, not historical.
7. **Orders.** ∗10·5 onwards and the order content of ∗9·6 to ∗9·63 need a
   representation of ramified orders; a foundational decision for Codex and
   Jack (`STAR-10-PROGRESS.md`).

   **Correction, 23 December 2026 (CC-001).** The claim above that ∗10·5 needs
   quantification over functions, or orders, is wrong. The printed ∗10·5
   (1910, p. 155) is `(∃x).φx.ψx .⊃: (∃x).φx : (∃x).ψx`: its only apparent
   variable is x. No numbered proposition of ∗10 or ∗11 binds a function; the
   first to do so is ∗12·1 (p. 174). The earlier wording is kept as the
   record. See `handover/cc-012/HISTORICAL-PREMISE-CORRECTIONS.md`. The order
   content of ∗9·6 to ∗9·63 stays open.

8. **∗5·54.** Expansion of ≡ makes ∗2·03 exactly applicable at the first
   contraposition, and a complete ∗2·03 route exists that ends without ∗2·54.
   Both routes still need ∗2·16 once and use uncited propositions. Which route
   PM meant is a historical question the bracket does not settle.

## Closed since CL-160

- *Recording the ∗9 traces* (old item 4): done for all 26 derived entries and
  ∗9·2, by the `TraceI` copy (CL-163 to CL-165).
- *∗3·22's printed citation* (old item 9): settled as ∗2·17 on Spook's reading
  (CL-161, Decision 3).
- *Substitution in the recorded ∗9 results* (part of old item 6): elementary
  predicate substitution holds for 27 of 32 assertions (CL-166, CL-168).
