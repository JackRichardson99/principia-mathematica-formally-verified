# M2 and M3 (CC-061, CC-062)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `FirstOrder.lean`, `FirstOrderM2.lean`, `XTraceQuestion.lean`.

## 1. Three relations

| Relation | Meaning | Status |
|---|---|---|
| Embedding | derivations of M2's flat fragment become derivations of M3 | `embed` (CC-032) |
| Soundness | theorems are true in the models | `r_sound`, `r_gtrace` |
| Conservativity | a theorem of M3 *in the language of M2* is a theorem of M2 | true for first-order formulas; false in general |

## 2. First-order formulas

*First-order*: every bound variable is an individual; every name is an individual
or a function of individuals, of any order.

- **`fo_complete`.** A0 proves every first-order formula that is true in all full
  models. Henkin's construction, with the names of the context as witnesses.
- **`fo_conservative`.** So comprehension and reducibility, at every arity, type
  and order, prove no first-order formula that A0 does not already prove.
- **`gtrace_complete`.** `GTrace` is complete for the first-order formulas of M2
  in which every quantifier binds an occurrence.
- **`four_agree`.** For those formulas these coincide: provable in `GTrace`;
  provable, translated, in A0; the same with every axiom of comprehension and
  reducibility; true in all typed models.

Assumptions: infinitely many names of individuals; for `GTrace` a flat context and
no vacuous quantifier, because ∗9·13 generalizes only a name that occurs.

*Reading.* Reducibility makes no difference to what can be proved with quantifiers
over individuals alone. Its whole effect is on statements that quantify over
functions; identity, by ∗13·01, is one of them.

## 3. Where conservativity fails

- **A over A0:** ∗13·16 (`not_conservative`).
- **A over M2:** comprehension at ∼Px is in the embedded language, A proves it, and
  `GTrace` does not (`not_conservative_M2`). The symmetry of identity is a second
  example (`symmetry_not_in_M2`, `symmetry_lift`).

So A is **not** conservative over M2. This also answers question 14 of CC-044: not
every theorem of M3 erases to a theorem of M2. Open: whether *A0* is conservative
over `GTrace` for formulas that bind function variables.

## 4. The four M2 questions (CC-062)

**`XTrace` and `GTrace`.** Not decided. The question is now equivalent to either of
two single schemes, over any context with a supply of names (`xtrace_forms`):

- `XTrace` has ∗1·2 at every admissible formula;
- `XTrace` has the medial law, half of ∗10·42:
  (∃x).φx .∨. (∃x).ψx :⊃: (∃x). φx ∨ ψx.
  One matrix is enough, ψ = φ (`medial_needed_once`).

For flat contexts it is also equivalent to the completeness of `XTrace` for
first-order formulas (`gtrace_eq_xtrace_iff`). **Remaining obligation:** derive the
medial law for one matrix in `XTrace`, or give an invariant of `XTrace` that it
violates.

Failed approaches, kept as such:

1. *Derive the medial law directly.* The step from φy ∨ φz to (∃x). φx ∨ φx, with
   two witnesses, is generalized ∗9·11 again. Circular.
2. *A semantics that counts uses of a hypothesis* (game or affine semantics). The
   scope rules act as equivalences in `XTrace`, and the interpretations tried do
   not validate them in both directions. This is a report of attempts, not a
   theorem.
3. *Truth-value semantics.* Every such semantics proved sound is sound for both
   systems.

**∗9·31 in `Trace`.** No progress. Obligation: a derivation that avoids folding a
scope rule with a quantified side formula, or an invariant.

**∗9·21 to ∗9·521 in `Trace` at quantified matrices.** No progress. Obligation: the
propositional schemata at quantified operands, or an invariant showing that some
instance is missing.

**`TTrace` with functions into individuals.** No progress. Obligation: a
conservativity proof, or a formula of the old language that needs a compound term.

No failure listed here is evidence of non-derivability.
