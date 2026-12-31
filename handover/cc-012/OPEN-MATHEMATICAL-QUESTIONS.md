# Open mathematical questions after CC-012

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Continues `handover/cl-175/OPEN-MATHEMATICAL-QUESTIONS.md` (its numbers in
brackets).

## For a decision by Codex and Jack

1. **∗9·1 at compound terms** [2]. Now settled that it is not derivable. The
   exact missing primitive is

   > φt ⊃ (∃x).φx, for t closed, of the type of individuals, with no
   > quantifier inside t.

   It is isolated in `TermSpec.TTrace`, which is sound in the typed semantics.
   From it follow ∗10·1 at terms (`spec_term`) and substitution of a term for
   an individual name in any theorem (`subst_term`). PM has no notation for a
   compound individual term at ∗10, so the name-only ∗10·1 is the printed one.
   Should M2 have the primitive, or should f : ind → ind be left out?
2. **Comprehension before reducibility.** `(∃f)(x)(φx ≡ fx)` at a compound φ is
   true but not derivable (`Star12Boundary`). ∗12·1 will need a rule for this,
   apart from orders. Which form: abstraction terms, or a schema?
3. **Orders** [7]. Deferred. Needed for ∗12·1 and for the order content of
   ∗9·6 to ∗9·63.

## Open mathematics

4. **Is `GTrace` strictly stronger than `XTrace`?** [5] Undecided. The question
   is now confined to quantified matrices: for quantifier-free ones every
   result of ∗9 and ∗10 obtained in `GTrace` is also in `XTrace`.
   The relativized models of `TermSpec` do not separate them, since both are
   sound there.
5. **∗9·31 in `Trace`** [6]. Open. It is in `XTrace` for quantifier-free
   matrices and in `GTrace` for all.
6. **Quantified matrices in `Trace`.** Its propositional primitives take
   quantifier-free operands (`plain_obstruction`). That blocks the direct
   route; it does not prove ∗9·21 to ∗9·521 underivable there.
7. **Function binders and `evalF`.** The bridge of CC-010 covers conclusions
   that bind individuals only. For others `trace_unsound` shows that `evalF`
   fails; the typed semantics is the one to use.
8. **Strengthening with finitely many names** [1]. Unchanged.
9. **∗5·54** [8]. Unchanged.

## Closed by this programme

- [2] Term witnesses: not derivable, `TermSpec.exI_term_not_derivable`.
- [3] Formula substitution, quantifier-free images: `FSubst.formula_subst`.
- [4] Non-vacuous soundness of the ∗9 proof copies: `Bridge`. The 50 schematic
  context steps no longer matter, because the unrestricted calculus is itself
  sound for `evalF` at such conclusions.
- [7], in part: ∗10·5 needs no orders.
