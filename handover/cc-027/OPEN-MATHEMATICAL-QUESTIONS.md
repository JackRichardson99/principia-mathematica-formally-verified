# Open mathematical questions after CC-027

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Continues `handover/cc-012/OPEN-MATHEMATICAL-QUESTIONS.md`.

No entry claims non-derivability because a proof attempt failed.

## The three questions of CC-025

**1. Is `GTrace` stronger than `XTrace` at quantified matrices?** Undecided.

- *Strongest result.* ∗1·2 is derivable in `XTrace` at every formula
  ∀…∀∃…∃ over a quantifier-free matrix, with any number of quantifiers
  (`Multi.con_pi2`; before, at most one). So ∗11's twelve entries that use a
  hypothesis twice hold in `XTrace` at quantifier-free matrices.
- *Obstruction.* The proof turns ∃…∃ into instances and works on the matrix. At
  ∃x∀y the two copies of the hypothesis have different witnesses x and x′, and
  each asks for its own y. Joining them needs contraction under a universal
  quantifier inside an existential one, which is what generalized ∗9·11 gives.
- *Not separated.* Every semantics proved sound so far is sound for both
  calculi, so none can tell them apart.

**2. ∗9·31 in `Trace`.** Undecided.

- *Strongest result.* In `XTrace` for quantifier-free matrices and in `GTrace`
  for all.
- *Obstruction.* The known proof folds a scope rule with a quantified side
  formula. ∗9·03–∗9·06 as `Trace` has them take a quantifier-free one.

**3. ∗9·21 to ∗9·521 in `Trace` at quantified matrices.** Undecided.

- *Strongest result.* All in `Trace` at compound quantifier-free matrices except
  ∗9·31; at quantified ones ∗9·1 only. In `XTrace` 27 of the 29 object-language
  entries hold at quantified matrices; ∗9·3 and ∗9·31 are open there.
- *Obstruction.* `Trace` has ∗1·2–∗1·6 at quantifier-free operands only
  (`plain_obstruction`). That blocks substitution into the proofs. It does not
  show the conclusions underivable.

## Terms

4. **Is `TTrace` conservative over term-free formulas in contexts with functions
   into the individuals?** Open; exact obstruction in `TERM-EXTENSION-REPORT.md`.
5. **Which non-atomic matrices have derivable term instances in `GTrace`?** The
   atomic case is settled. Some non-atomic ones are derivable.

## Orders and comprehension

6. **Can reducibility fail at a closed matrix of order 2?** The model K settles
   order 3 and function variables of level 2. An informal argument, not checked
   in Lean, suggests that no *finite* model can do it for order 2: individuals
   that no level-1 function separates can be exchanged. An infinite model would
   then be needed.
7. **Is restricted comprehension conservative over `RTrace` without it?** Not
   studied. It does prove new theorems that mention function quantifiers.
8. **Does every theorem of `RTrace` erase to a theorem of M2?** Not proved.
9. **Exact or cumulative levels.** A decision, not a theorem.

## Unchanged

10. Function binders and `evalF` (CC-012, no. 7).
11. Strengthening with finitely many names; ∗5·54.

## Closed since CC-012

- No. 1, extent of the term result: settled at atomic matrices, in every
  context.
- No. 2, comprehension before reducibility: a restricted schema is specified and
  separated from reducibility.
- No. 3, orders: a prototype exists; its adoption is open.
