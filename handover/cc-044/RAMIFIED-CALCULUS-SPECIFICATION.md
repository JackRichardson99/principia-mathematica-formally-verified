# The ramified calculus M3

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Adopted by Codex and Jack on 23 December 2026 as the **experimental** foundation
from ∗12 on. M1 and M2 are unchanged and do not import it. It is a modern
calculus built to study PM; a theorem about it is not a theorem about PM.

## 1. Language

| Notion | Definition | Lean |
|---|---|---|
| Type | individuals, or a list of argument types with an **order** n | `RTy` |
| Well formed | every argument has order < n | `WF` |
| Predicative | n = greatest argument order + 1 | `pred_wf`, `witness_level` |
| Typing | exact: a function of order 1 is not one of order 2 | `RHas`, `rhas_unique` |
| Order of a matrix | greatest of: orders of free names; orders of bound variables + 1 | `ordF` |
| Quantifiers | ∀ and ∃ at any declared type | `RF.bind` |

There is no variable for a type or an order (`TYPICAL-AMBIGUITY.md`), and no
variable for propositions except as a function type with no places.

## 2. Rules of the baseline, `RTrace G Ax`

∗1·2–∗1·6 and detachment; (x).φx ⊃ φy and φy ⊃ (∃x).φx for a *name* y of the
type (principle A); ∗10·12; ∗10·01 from left to right; generalization. `Ax` is the
set of added axioms. Every added axiom is visible in the statement of a theorem;
none is a Lean axiom.

## 3. The order convention checked (CC-028)

The number stored in a type was called its *level*. It is what Church (1976)
calls the *order*, as reported by B. Linsky (*Russell* n.s. 10, 1990, p. 126
n. 2): a type (β₁, …, βₘ)/n has level n ≥ 1 and order N + n, N being the greatest
order of the βs. **No rule had to change; the word did.** `church_bijection`,
`church_wf` and `church_order` translate one into the other, and `church_bounds`
shows that `ordF p ≤ n` is Church's condition on comprehension: bound variables of
order below n, free ones of order at most n.

Church's paper itself could not be read here. This is a check against a
secondary source.

**Differences that remain**

| Point | Church (as reported) | M3 | PM |
|---|---|---|---|
| Arguments | cumulative: type β "or directly lower" | exact | p. 172: "of the same order" |
| Filling one place of two | not in the notation | allowed; keeps the order | φ(x̂, y) is used throughout |
| Propositional variables | yes, ()/n | only as a type with no places | p. 172: no longer used, except in a few cases |
| `Predicative` | level 1 at the top | also inside the arguments | ∗12: a function is predicative when it is a *matrix* |
| Bound function variables | all orders | all orders | p. 173: only predicative ones |

In the last two rows PM is narrower. ∗12 (p. 172) says "matrix"; the Introduction,
ch. II, explains the word by order. The calculus follows order, so a function
such as (φ).F(φ!x̂) counts by order and not by the absence of quantifiers.

## 4. Audit (CC-029)

| Question | Answer | Lean |
|---|---|---|
| Can a rule lower an order? | No. Every theorem of theories A–D is a typed formula | `trace_ok`, `theorems_typed` |
| Can a term have two orders? | No | `rhas_unique`, `no_downgrade` |
| Function applied to itself or to its own order? | No | `improper_order` |
| Vacuous names of an empty type? | `inst` and `exI` need a name of the type. Without one, (x).φx ⊃ (∃x).φx is not a theorem; with one it is | `no_existence_without_name`, `existence_with_name` |
| `exDef` gives one direction only? | The other is derivable | `exDef_converse` |
| Comprehension over a variable of too high order? | Refused | `invalid_comprehension`, `invalid_parameter` |
| Free and bound variables confused? | Closing over an absent name is the lift; opening after closing gives the formula back | `close_absent`, `close_open` |
| Are the soundness hypotheses satisfiable? | Yes, in every context, in five kinds of model | `mon_assign`, `full_model` |

No defect was found that needed a correction. Two facts to know:

- **Vacuous generalization is allowed**: (x).p follows from p. M2 refuses it.
- **The baseline alone has little comprehension.** Even x = y ⊃ y = x needs it
  (`star13_16_needs_comprehension`).

## 5. From M2 to M3 (CC-032)

**Fragment.** Types: individuals, propositions, and functions of any number of
individuals. Formulas: any quantifiers over those types; no quantifier inside a
term. A function type gets its predicative order, 1.

| Preserved | Lean |
|---|---|
| typing | `lift_typed` |
| erasing gives the formula back; injective | `lift_erase`, `lift_injective` |
| renaming, substitution, closing | `lift_apply` |
| truth under full domains, quantifiers included | `lift_meaning` |
| the expansions ∗9·01–∗9·08 become provable equivalences | `expands_eqv` |
| derivations | `embed` |

`embed` turns a derivation of `FGTrace` into one of `RTrace` with **no** axiom.
`FGTrace` is `GTrace` with every asserted formula in the fragment; it is contained
in `GTrace` (`toGTrace`). The premises `WFC` and `FlatRich` hold together in a
stated context (`GF_ok`).

**Outside the fragment.** A function *into* individuals has no ramified type
(`no_ramified_type`). Functions of functions have several, so a translation must
choose orders; none is defined.

**Not claimed.** That an M2 theorem in the fragment has a derivation that stays
there; that M3 is conservative over M2. The rules do not translate back one by
one (`vacuous_generalization`).
