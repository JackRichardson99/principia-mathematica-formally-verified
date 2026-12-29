# Open mathematical questions after CC-120 (CC-117)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Continues `handover/cc-090/OPEN-MATHEMATICAL-QUESTIONS.md`; its numbers are kept. No
entry infers non-derivability from a failed attempt.

## M2

1. **Is `GTrace` stronger than `XTrace`? Open, and narrower.** The question is whether
   `XTrace` has ∗1·2, p ∨ p .⊃. p, at every formula (`gtrace_eq_xtrace_iff`; for one
   scheme, `xtrace_forms`).

   *New, by a transformation of proofs* (`ContractExists.lean`):

   | In `XTrace` | Lean |
   |---|---|
   | ∗1·2 at every p that the scope definitions bring to (x₁)…(xₘ)(∃y₁)…(∃yₙ) . elementary | `xtrace_taut` |
   | the general ∗9·11 at every matrix (∃y₁)…(∃yₙ) . elementary | `xtrace_911` |
   | φa ∨ ψb .⊃. (∃x) . φx ∨ ψx at such φ, ψ | `two_exs` |

   This settles (∃x)(∃w)A(x, w), named as open in `CONSERVATIVITY-STAR-9-11.md`.

   *Remaining obligation:* a universal quantifier under an existential one. The smallest case:
   (∃x)(y)φ(x, y) .∨. (∃x)(y)φ(x, y) :⊃: (∃x)(y)φ(x, y).

   *Why the method stops.* From φ(a, y) ∨ φ(b, z), with y and z arbitrary, one wants an x
   with φ(x, y) for all y. In the proof above both values of the inner variable are kept in
   one elementary matrix until x is found. Here the inner values are chosen after x.

   *Models.* Algebras with full quantifiers are excluded (`contract_all`, CC-087). Two
   further ideas were tried on paper: values as games in which an atom is settled
   only by what has been played, and algebras in which a disjunction is a least upper bound.
   The second kind contracts everywhere and so separates nothing. In the first the
   scope definitions were not found to hold in both directions. No theorem is claimed.
2. ∗9·31 in `Trace`. No progress.
3. ∗9·21 to ∗9·521 in `Trace` at quantified matrices. No progress.
4. **Closed for the language of PM ∗9–∗11.** Is `TTrace`, with ∗9·1 at compound terms f(x),
   conservative when there are functions into individuals? **Yes**, for formulas over
   individuals (`Fine`) whose names are individuals, propositions or functions of these
   (`term_conservative`, `TermConservative.lean`). The proof is by completeness and gives no
   way of removing the terms from a derivation. Not covered: formulas that name a function
   of functions, or a function into the individuals; for the last it is false (`strict`,
   `TermExtension.lean`).

## M3 and the historical calculus

5. **Closed**: order comprehension with apparent variables of every type is conservative
   (`order_conservative_all`), as is comprehension for matrices (`matrix_conservative_all`).
6. Is A0 conservative over `GTrace` for formulas that bind function variables? Open.
9. PM p. 61: any fixed order in place of the lowest. Open.
10. C = D for a context with few names. Open.
11. Reducibility for functions whose arguments are built from propositions alone. Open.
12. Typical ambiguity for one group of individuals at a time. Open.
14. Has every M2 theorem in the flat fragment a derivation inside it? Open.
18. **Closed**: all four are necessary conditions, and for ·3, ·32, ·331, ·332 the premiss is weaker
    than was thought (`STAR-14.md` §3).
19. With function letters and the *order* reading, does ∗13·101 hold at f(x̂, c)? Open.
20. With function letters, does C or D give ∗13·101 for f(x̂, c, d)? Open.
21. **Closed**: `printed_14_17` and its companion are derivations.
22. Does PM use comprehension or reducibility at three arguments anywhere? Open.

**New**

23. Is the top-only reading of the restriction on apparent variables conservative over the
    hereditary one with ∗12·1 and ∗12·11 *only*? (Yes with comprehension alone, and with
    reducibility at all arities.)
24. For function letters and the top-only reading: does C fail to give B?
25. Is there a syntactic proof of `order_conservative_all`, or a bound on the length of
    derivations?
26. Which premisses of ∗20 and ∗21 marked "not shown" in `MINIMAL-DEPENDENCIES.csv` are necessary?
27. ∗20·08: do ∗20·1 to ·43 hold for classes of classes "by merely repeating the proofs" (PM
    p. 199)?
28. With a class symbol in place of a function that need not be extensional, which choice of
    scope does PM need after ∗21? Only the rule of smallest scope is printed.

## Interpretation

15. ∗12·11 for letters or expressions: expressions, by decision for ∗20 and ∗21, provisional.
16. Strict or literal matrices: strict, by decision, provisional.
17. "Same type" in ∗10·121: with or without order? Open.
29. How does PM read f{[(ιx)(φx)] . χ(ιx)(φx)} for a *variable* f in ∗14·3? (`STAR-14.md` §6.)
