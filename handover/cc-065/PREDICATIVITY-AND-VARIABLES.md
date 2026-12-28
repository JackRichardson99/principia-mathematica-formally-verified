# Predicativity and apparent variables (CC-046 to CC-050)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `MatrixPredicativity.lean`, `RestrictedVariables.lean`. The order-based
calculus is unchanged; both variants stand beside it. All statements are about
these calculi, not about PM's own system.

## 1. What the text says

| Place | Wording | Reading |
|---|---|---|
| Introduction, ch. II | a predicative function is of the lowest order its arguments allow | by order |
| ∗12, p. 172 | "A function is said to be predicative when it is a matrix." | by form |
| ∗12, p. 173 | "the only functions which will be so used [as apparent variables] will be predicative functions, because, as we have just seen, this restriction involves no loss of generality" | restricts binders |
| Preface, p. viii | the account of types in the Introduction "differs slightly from that given in ∗12"; the later one "is stricter and is that which is assumed throughout the rest of the book" | **∗12 governs** |

The last line was found during this work. It bears on a choice we had made: the
calculus follows the Introduction's reading, by order. PM says that ∗12's is the
one it uses.

## 2. Two readings by form

Both concern comprehension: which expressions have a *predicative* coextensive
function. Everything else is the same.

- **Strict** (`MatComp`): matrices whose constituents respect the order bound.
  Quantified expressions get a function of a higher order only.
- **Literal** (`LitComp`): any matrix, whatever the order of the functions in it.

## 3. Comparison (CC-047)

| Claim | Lean |
|---|---|
| A matrix need not be of predicative order: f x̂, f a name of order 2 | `matrix_not_order` |
| An expression of predicative order need not be a matrix: (∃y).R!(x̂,y) | `order_not_matrix` |
| Strict axioms are among the order axioms | `mat_sub` |
| The inclusion is proper: comprehension at (∃y).R!(x̂,y), order 1 | `matrix_strict` |
| With reducibility at all arities, strict and order readings have the same theorems | `strict_with_reducibility` |
| The literal reading *is* the order reading with reducibility at all arities | `literal_is_reducibility` |

The last two rows assume a well-formed context with enough names of every type. So the
choice makes no difference where reducibility is assumed at *every* number of arguments.
With ∗12·1 and ∗12·11 alone, which is what PM assume, it does: PR #185 separates the
strict and order readings at three arguments.

Read literally, the definition on p. 172 already contains ∗12·1 and ∗12·11: "f x̂" is a
matrix whatever the order of f. That is an observation about `LitComp`. It is a reason to
doubt the literal reading, not evidence that PM's axiom is redundant.

Results that A does *not* prove something hold for the strict reading as well,
since it proves less. That A *does* prove ∗13·16 was not separately re-derived
from strict comprehension.

## 4. Only predicative apparent variables (CC-048)

`HTrace` is M3 with every bound variable of a hereditarily predicative type
(`PBound`). Names of any order remain, as PM's real variables do. Comprehension
can then be written with predicative witnesses only (`HComp`).

- Up to order 2 the restriction excludes no matrix (`low_order_free`). The first
  excluded binder is over functions of individuals of order 2, and it makes an
  expression of order 3 (`first_exclusion`).
- Holmes (2011, pp. 27–28) remarks that work without reducibility would require
  lifting this restriction. §5 gives one exact instance of what is lost.

## 5. The fragment and M3 (CC-049)

- **Embedding.** Every derivation of the fragment is one of M3 (`HTrace.toR`), and
  every theorem of the fragment obeys the restriction (`htrace_pbound`).
- **M3 proves more.** With comprehension and reducibility at two arguments, M3
  proves ∗12·1, which the fragment can express and cannot prove
  (`unrestricted_proves_more`). So M3 is not conservative over the fragment.
- **What is used.** The M3 proof names a function of order n with an idle argument,
  by comprehension at order n. Its witness is a bound variable of a non-predicative
  type, which p. 173 forbids.
- Open: whether plain A is conservative over its fragment.

## 6. The four theories under the restriction (CC-050)

| Result in M3 | In the fragment | Lean |
|---|---|---|
| A does not prove ∗12·1 | survives | `HA_not_unary` |
| B does not prove ∗12·11 | survives | `HB_not_binary` |
| D does not prove the ternary axiom | survives | `HD_not_ternary` |
| **C = D** | **fails**: C does not prove ∗12·1; B and C are incomparable | `HC_not_unary` |
| reducibility descends an arity | fails for names: reducibility at every other arity does not give it at j | `restricted_independent` |

**How C = D returns.** If ∗12·11 is taken at every *expression* of two variables,
not only at a function letter, the descent goes through in the fragment
(`schematic_descends`). PM states ∗12·11 with a function letter. Whether it is
meant for expressions is a question about how PM uses real variables, and it now
has a consequence.

This corrects an impression that `handover/cc-044` could leave. "∗12·11 gives
∗12·1" is a fact about a calculus with bound variables of all orders. Under PM's
own restriction it depends on how ∗12·11 is read.
