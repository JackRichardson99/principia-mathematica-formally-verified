# Replacement of equivalents under quantifiers (CC-003, CC-004)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `Research/M2/QuantKit.lean`, `QuantReplace.lean`, `Star10Full.lean`,
`Star10Elementary.lean`. No primitive rule was added.

## Result

Replacement under quantifiers is **derivable**. What it costs depends on how the
equivalence is given:

| Form | Statement | Weakest calculus found | Lean |
| --- | --- | --- | --- |
| Rule: the equivalence is a theorem | from ⊢ φz ≡ ψz, z fresh: ⊢ (x)φx ≡ (x)ψx and ⊢ (∃x)φx ≡ (∃x)ψx | `XTrace` | `Kit.cong_bind` |
| Replacement at any depth | from ⊢ p ≡ q at each leaf: ⊢ C[p] ≡ C[q] | `XTrace` | `Repl.sound`, `Repl.transport` |
| Implication, quantifier-free φ, ψ | ⊢ (x)(φx ≡ ψx) ⊃ ((x)φx ≡ (x)ψx), and for ∃ (∗10·271, ∗10·281) | `XTrace` | `S10E.pm10271`, `pm10281` |
| Implication, any φ, ψ | the same | `GTrace` | `S10.pm10271`, `pm10281` |
| Under a hypothesis H, any depth | from ⊢ H ⊃ (p ≡ q) at each leaf: ⊢ H ⊃ (C[p] ≡ C[q]) | `GTrace` | `ReplH.sound` |
| Under H, one occurrence, one direction | from ⊢ H ⊃ (p ⊃ q): ⊢ H ⊃ (C[p] ⊃ C[q]) (reversed under ∼) | `XTrace` | `Mono1.sound` |
| Truth | from p, q equal in truth value under every assignment: so are C[p], C[q] | semantics | `SRepl.sound` |

**Why `GTrace` appears.** An equivalence is a conjunction of two implications.
Proving both from one quantified hypothesis uses it twice, and that is ∗1·2 at
the hypothesis. When the hypothesis has one quantifier over a quantifier-free
matrix, the printed ∗9·11 supplies the contraction (`S10E.con_one`). For
quantified matrices it is generalized ∗9·11, the rule that separates `GTrace`
from `XTrace`. Whether `XTrace` can do without it there is **open**.

## Congruence for each connective

In both calculi, for equivalences that are theorems: `cong_neg`, `cong_disj`,
`cong_imp`, `cong_conj`, `cong_iff`, `cong_bind` (both quantifiers). For
implications: `mono_disj`, `mono_conj`, `mono_all`, `mono_ex`, `transp`.

## Conditions

- **Typing and scope.** Both formulas must be `Fine`: well typed, no loose
  bound variable, no unused quantifier, quantifiers at the individual type.
- **Binder lifting.** A binder is crossed by opening both matrices at one name z.
- **Free variables and capture.** z must not occur in φ or ψ (it would be
  captured), and in the forms with a hypothesis it must not occur in H.
- **Witness preservation.** For ∃ the witness of φ is the witness of ψ: the
  proof eliminates it at z and reintroduces it at the same z.

## Truth is not derivability

`SRepl.sound` needs only agreement in truth value. It gives no derivation, and
none need exist: `TermSpec.valid_not_derivable` gives a formula true in every
typed model of its context that is not derivable, so it is equivalent in truth
to any theorem but not derivably equivalent to it.

## Invalid replacements, each refuted by a two-element model

| Attempt | Lean |
| --- | --- |
| φ ≡ ψ at one name only, then quantify | `pointwise_at_one_name_fails`, `pointwise_at_one_name_fails_ex` |
| generalize a variable that occurs in the hypothesis | `generalize_hypothesis_variable_fails` |
| capture: a replaced part mentions the variable the binder catches | `capture_premise`, `capture_fails` |
| exchange (x)(∃y) for (∃y)(x) | `quantifier_exchange_fails` |
| one-directional replacement without reversing under ∼ | `wrong_polarity_fails` |
| converse of ∗10·5 | `pm105_converse_not_derivable`, `pm105_countermodel` |

The converse of ∗10·5 fails with two individuals, φ true of one only and ψ of
the other only. With one individual it holds (`pm105_converse_one_individual`),
so two is the least size.

Non-vacuity witnesses for the four replacement theorems (`nested_example`,
`replH_example`, `mono1_example`, `srepl_example`) are in
`NONVACUITY-REGISTRY.csv`, which the CL-088 guard checks.
