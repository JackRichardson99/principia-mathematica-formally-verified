# Compound individual terms (CC-014, CC-015)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `Research/M2/TermSpec.lean`, `Research/M2/TermExtension.lean`.

**Result.** In every context, for a predicate name P and a closed individual
term t without term quantifiers, `P(t) ⊃ (∃x).P(x)` is derivable in `GTrace`
exactly when t is a name. Adding the term primitive is therefore a strict
extension wherever a compound term and a predicate name exist, and no extension
at all where no name is a function into the individuals.

## Terms

Terms are free names, bound indices and applications `f a`, typed over `ind`,
`prop` and `a → b`. A name is a term, whatever its type. A *compound individual
term* is an application of type `ind`; it needs a name such as f : ind → ind.
`Tm G t` says: t has type `ind` in G, has no loose index, and contains no
quantifier inside the term.

PM has no such terms at ∗10: its individual variables take names. That is why
the name-only ∗10·1 is the printed one.

## The two interpretations

- **Intended (`tF`)**: a domain α of individuals; `a → b` is all functions;
  quantifiers range over everything. Under it term instantiation is true
  (`exI_term_valid`).
- **Separating (`rF R`)**: names denote as before, but quantifiers see only the
  values in a part R of each domain, and names must denote values in R. A
  compound term may then denote a value outside R.

`r_gtrace`: if R is nonempty at every type, every theorem of `GTrace` is true
under `rF R` at every admissible assignment. The proof covers each rule: ∗9·1
because names stay inside R; the scope rules because R is nonempty; generalized
∗9·11 because both witnesses are names.

## The non-derivability results

| Theorem | Formula | Context | Calculi |
|---|---|---|---|
| `exI_term_not_derivable` | P(f a) ⊃ (∃x).P(x) | P, f, individuals (`ctxT`) | `GTrace`, so also `XTrace` and `Trace` |
| `spec_term_not_derivable` | (x).P(x) ⊃ P(f a) | the same | the same; `_trace` also covers the alternative method |
| `term_substitution_not_admissible` | term for a name in a theorem | the same | `GTrace` |
| `exI_compound_not_derivable` | P(t) ⊃ (∃x).P(x), any compound t | **any** context with P | `GTrace` |
| `spec_compound_not_derivable` | (x).P(x) ⊃ P(t), any compound t | **any** | `GTrace` |

**The model for the general case**, over the two truth values: individual names
denote `true`; quantifiers see only `true`; every function into the individuals
is constantly `false`. Then every compound t denotes `false`
(`compound_value`), whatever its arguments. With P = "is false", P(t) holds and
(∃x).P(x) fails. With P = "is true", (x).P(x) holds and P(t) fails.

**Assumptions.** P has type ind → prop, and t satisfies `Tm`. Nothing else: no
supply of names and no quantifier-free condition.

**How far it goes.** The classification is of *atomic* matrices P(x). It does
not say that no matrix has a derivable term instance. That would be false:
`trivial_matrix_derivable` derives the instance at φx ⊃ φx for every t. Which
other matrices are derivable is not classified.

## `TTrace` against `GTrace`

`TTrace` is `GTrace` with one more axiom, φt ⊃ (∃x).φx for `Tm G t`.

| Question | Answer | Evidence |
|---|---|---|
| Embedding | every theorem of `GTrace` is one of `TTrace` | `embed` |
| New theorems | P(t) ⊃ (∃x).P(x) for every compound t; hence ∗10·1 at terms (`spec_term`) and substitution of terms (`subst_term`) | `strict` |
| Conservative without functions into individuals | yes, for every formula; derivations are converted rule by rule | `term_is_name`, `eliminate`, `conservative` |
| The ∗9 to ∗11 controls | their context is of that kind | `ctxO_noFun` |
| Soundness | true in the full typed semantics over every nonempty domain | `tt_sound` |
| Explicit witness | individuals {true, false}, f = negation, P = "is false" | `σF_models`, `model_separates` |
| Non-triviality | P(f a) ⊃ P(a) is not a theorem | `tt_not_collapsed` |

## Open

**Is `TTrace` conservative over formulas without compound terms, in a context
that does have functions into the individuals?** Not decided. The obstruction is
exact. The natural proof replaces compound terms throughout a derivation:

- *By a fixed name c.* This commutes with instantiation, but generalization
  requires the generalized name to occur. From φ(f y) it gives φ(c), y is gone,
  and the step (y).φ(f y) has no image.
- *By their argument* (f t becomes t). This keeps occurrences for one-place
  functions, but not for g(a, b), and it fails when the derivation generalizes
  over f itself.

So one would need vacuous generalization, or derivations whose generalized
function names are fresh. Failure of these two proofs shows nothing about the
answer.

## Decision applied

As decided, the primitive stays in `TTrace`. `Trace`, `XTrace` and `GTrace` are
unchanged and keep ∗10·1 at names only.
