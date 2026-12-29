# Open mathematical questions after CC-090 (CC-087)

24 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Continues `handover/cc-065/OPEN-MATHEMATICAL-QUESTIONS.md`; its numbers are kept. No
entry infers non-derivability from a failed attempt.

## M2

1. **Is `GTrace` stronger than `XTrace`? Open.** Known: it is, exactly if one scheme, the
   medial law at one matrix, is not derivable in `XTrace` (`xtrace_forms`,
   `medial_needed_once`, `medial_of_full`, `taut_of_medial`).

   *New: one kind of model is excluded* (`MedialModels.lean`, `contract_all`). Suppose
   values form an algebra with ∨, ∼ and quantifiers defined for **every** family of
   values, in which `XTrace`'s primitive propositions and rules hold, ∗1·2 for elementary
   values only, with two individuals at least. Then ∗1·2 holds at every value built
   by quantifiers. So no such algebra separates the two systems. The hypotheses are
   satisfiable (`classicalValues`).

   *What remains to be done:* either a model whose quantifiers are defined for some
   families only, or a derivation of the scheme. In the algebraic argument the join of
   two families is taken by a quantifier over a family that no single formula need
   express; that is the gap between it and a derivation.

   *Idea tried and not completed.* With a letter ψ, and ψ true of one thing and false of
   another, ψ can select between two instances, and contraction seems to follow
   conditionally. Removing the condition appeared to ask for contraction again. No
   theorem is claimed either way.
2. ∗9·31 in `Trace`. No progress.
3. ∗9·21 to ∗9·521 in `Trace` at quantified matrices. No progress.
4. Is `TTrace` conservative when there are functions into individuals? No progress.

## M3 and the historical calculus

5. *Partly closed.* Order comprehension with non-predicative apparent variables is
   conservative when their arguments are predicative (`order_conservative`). Strict
   comprehension is not (`strict_not_conservative`). **Open:** the order reading with
   variables whose arguments are not predicative; see `THEORY-HIERARCHY.md` §6.
6. Is A0 conservative over `GTrace` for formulas that bind function variables? Open.
9. PM p. 61: any fixed order in place of the lowest. Open.
10. C = D for a context with few names. Open.
11. Reducibility for functions whose arguments are built from propositions alone. Open.
12. Typical ambiguity for one group of individuals at a time. Open.
14. Has every M2 theorem in the flat fragment a derivation inside it? Open.

**New**

18. Are ∗14·123, ·124, ·26 (whole) and ·3 as strong as ∗13·101? Only sufficiency is shown.
19. With function letters and the *order* reading, does ∗13·101 hold at f(x̂, c)? The
    countermodel is for the strict reading only.
20. With function letters, does C or D give ∗13·101 for f(x̂, c, d), a relation of three?
21. ∗14·17 and ∗14·171: a derivation, in place of the present argument by completeness.
22. Does PM use comprehension or reducibility at three arguments anywhere? A historical
    question; the two readings of "predicative" differ only from there on.

## Interpretation

15. ∗12·11 for letters or expressions: evidence in `REDUCIBILITY-EVIDENCE.md`. Provisional
    preference: expressions.
16. Strict or literal matrices: provisional choice strict. The literal reading contains
    reducibility at every number of arguments (`red_is_literal`, well-formed context).
17. "Same type" in ∗10·121: with or without order? Open.

## Closed since CC-065

| No. | Answer | Lean |
|---|---|---|
| 7 | no: extensionality of functions of functions is not derivable | `ext_not_derivable_M3` |
| 8 | at most ∗13·101; 25 propositions need nothing, 8 only ∗13·16 | `STAR-14.md` §4 |
| 13 | all twenty-five, with the same classification | `six`, `seven`, `twelve`, `twelve_two` |
