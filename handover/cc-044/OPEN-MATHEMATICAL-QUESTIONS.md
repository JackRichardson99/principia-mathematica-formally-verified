# Open mathematical questions after CC-044

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Continues `handover/cc-027/OPEN-MATHEMATICAL-QUESTIONS.md`. No entry claims
non-derivability because a proof attempt failed.

## M2 (CC-041)

**1. Is `GTrace` stronger than `XTrace`?** Undecided.
- *New.* ∗1·2 is derivable in `XTrace` at (∃x)(y).φx ∨ ψy
  (`con_split`, `split_example`), the first prefix ∃∀ reached. It passes along
  provable equivalence (`con_equiv`), so it holds wherever a formula can be
  rearranged into parts already covered.
- *Obstruction.* At ∃x∀y with x and y in one atom the quantifiers cannot be
  separated. The two copies of the hypothesis have different witnesses, and each
  asks for its own y.
- *Not separated.* Every semantics proved sound is sound for both calculi.

**2. ∗9·31 in `Trace`.** Undecided; no progress. The known proof folds a scope
rule with a quantified side formula, which `Trace` lacks.

**3. ∗9·21 to ∗9·521 in `Trace` at quantified matrices.** Undecided; no progress.
`Trace` has ∗1·2–∗1·6 at quantifier-free operands only.

**4. Is `TTrace` conservative when functions into individuals exist?** Undecided;
no progress.

## M3

**5. Does theory A give ∗12·1 for arguments of order ≥ 1?** For individuals the
answer is exact: only at source order 1. Our models restrict functions of order 1
only, so they decide nothing higher.

**6. Is comprehension conservative over the baseline?** Unlikely as it stands: it
proves ∗13·16. The question is for which formulas it is.

**7. Is coextensive replacement in a function of functions derivable in A?**
f ≡ g ⊃ (F f ≡ F g). In all our models functions are sets of values, so they
validate it and cannot refute it. `argument_raising` needs it as a premise.

**8. Can ∗12·1 be weakened to what ∗13 needs?** ∗13·101 is strictly weaker
(`star13_101_not_reducibility`). Is A with ∗13·101 enough for ∗14 as well?

**9. PM's weaker form (p. 61)**, a fixed order in place of the lowest: which of
the results of ∗12 and ∗13 survive?

**10. Does C = D hold with exactly the names a finite context has?** The proof uses
a context with enough names of each type.

**11. Are PM's predicative apparent variables enough** (p. 173, "without loss of
generality")? Not proved. The calculus allows more.

## M2 and M3

**12. Is M3 conservative over the flat fragment of M2?** One direction is proved
(`embed`). The converse must deal with vacuous generalization.

**13. Has every M2 theorem in the fragment a derivation inside it?** Open.

**14. Does every theorem of `RTrace` erase to a theorem of M2?** Open.

## Closed since CC-027

- No. 6 (can reducibility fail at a matrix of order 2): **yes**,
  `order_two_not_reduced`, in an infinite model. For finite models with separated
  individuals it cannot (`finite_automatic`).
- No. 7, first half: comprehension does prove new theorems, ∗13·16 among them.
- No. 9 (exact or cumulative): decided; exact is the baseline.

## Unchanged

No. 5 of CC-027 (terms at non-atomic matrices), nos. 10 and 11.
