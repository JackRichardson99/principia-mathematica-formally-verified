# Comprehension and reducibility (CC-033 to CC-036)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `Reducibility.lean`, `PartitionModels.lean`, `Audit.lean` in `Research/M3`.
Everything below is about the calculus `RTrace`, not about PM's own system.

## The two axioms, kept apart

- **∗12·1**, `Red`: one axiom (∃f)(x)(φx ≡ f!x) for each argument type a, each
  order n and each name φ of type (a)/n. f has order (order of a) + 1.
- **∗12·11**, `Red2`: the same for two arguments of types a and b.

Both are inductive families in the metatheory. Neither is a Lean axiom, neither is
part of `RTrace`, and nothing is said about three or more arguments.
`pm121_rename`, `pm121_all` and `theory_ok` (and their binary forms) give renaming,
generalization and typing.

## Four theories

| Theory | Axioms | |
|---|---|---|
| A | restricted comprehension, one and two arguments | no reducibility |
| B | A and ∗12·1 | |
| C | A and ∗12·11 | |
| D | A and both | |

Comprehension for **two** arguments is the extra machinery ∗12·11 needs before it
says anything about expressions.

| Claim | Status | Lean |
|---|---|---|
| A ⊆ B ⊆ D, A ⊆ C ⊆ D | proved | `theory_mono` |
| A does not give ∗12·1 (individuals, order ≥ 2) | proved, in every context | `A_not_unary` |
| A does not give ∗12·11 (the same) | proved | `A_not_binary` |
| **B does not give ∗12·11** | proved | `B_not_binary` |
| **C gives ∗12·1, so C = D** | proved, in a context with enough names | `unary_from_binary`, `C_iff_D` |
| … and this uses binary comprehension | proved: without it ∗12·11 does not give ∗12·1 | `binary_needs_comp2` |
| All together, in one context; all four consistent | proved | `four_theories` |

So A ⊊ B ⊊ C = D.

**Why C gives ∗12·1.** Read φx as a relation of x and y that ignores y, take its
predicative equivalent f!(x, y), and put a fixed name for y.

**Exactly where ∗12·1 has content, for individuals.** At source order n it is a
theorem of A just when n = 1 (`reducibility_boundary`; `binary_boundary` for two
arguments). For arguments that are functions, the question above the predicative
order is **open**.

**In B every one-place expression is reduced.** For any typed matrix of any order
there is a coextensive predicative function (`expression_reduces`): comprehension
gives a function of the matrix's own order, ∗12·1 a predicative one.

## The two-individual model again (CC-033)

| | Satisfied | Refuted |
|---|---|---|
| Comprehension, one and two arguments, every type, every parameter | yes, all instances of the schema | |
| Order raising | yes | |
| ∗12·1 at φ of order 1 | yes | |
| ∗12·1 for individuals at φ of order ≥ 2 | | yes |
| ∗12·11 for individuals at φ of order ≥ 2 | | yes |

Restrictions on its domains: a function *of order 1* of individuals must not
separate the two individuals. Nothing else is restricted. The refutation survives
the stronger closure conditions tried: binary comprehension, all parameters, all
higher types, raising. It does **not** survive one condition with historical
weight: that distinct individuals differ in some predicate. In a *finite* model
that condition makes ∗12·1 automatic, once the context names two predicates
(`finite_automatic`).

**Ramsey's world** meets the condition and needs infinitely many individuals.
Over 0, 1, 2, … let a function of order 1 depend on finitely many of the predicates
"being 1", "being 2", …. Then

- all individuals are separated by predicates (`ram_separates`);
- comprehension holds;
- "having every predicate that 0 has", of order 2 and with no function
  parameter, has no predicative equivalent (`order_two_not_reduced`).

This answers question 6 of `cc-027`. The idea is Ramsey's (1925), as quoted by
R. Wahl, *Russell* n.s. 31 (2011), p. 58. The model here is our reading of it.

## Raising an order (CC-031)

| Sense of "of order n, so also of order m ≥ n" | Verdict | Lean |
|---|---|---|
| the same term has both types | false | `no_reclassification` |
| some function of order m has the same values | theorem of A | `represent_up`, `represent_up2` |
| the domains are included | true in the partition models | `mon_inclusion` |
| … in any model of comprehension | up to agreement on the arguments | `model_up` |
| an explicit embedding of arguments, F'(g) := (∃f)(f ≡ g . F f) | defined in A | `argument_raising` |
| implicit cumulative typing | a separate relation, not used by the calculus | `CHas`, `cumulative_is_wider` |

Nothing goes down (`no_lowering`, `A_not_unary`). F'(g) agrees with F(f) when F
respects coextension; that premise is not a theorem here.

**PM's "identities of different degrees" (pp. 60, 177).** Agreement in all
functions of a higher order gives agreement in all of a lower one, in A
(`degree_down`). The converse is a theorem of B (`degree_collapse`) and not of A
(`degree_not_up`). PM says that it cannot be had "without the help of an axiom".
