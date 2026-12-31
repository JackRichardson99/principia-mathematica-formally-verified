# Matrix or order, with reducibility at one and two arguments (CC-069)

24 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `Frames.lean`, `TwoArguments.lean`, `Ternary.lean`, `Historical.lean`. The theorem
of CC-047 for all arities (`strict_with_reducibility`) is not used in any step below.

## Answer

**They are not equivalent.** They agree at up to two arguments and part at three.

| Assumed for expressions | Strict and order reading agree | They part | Separating formula |
|---|---|---|---|
| no reducibility | at quantifier-free expressions | at one argument (`letters_separate`) | (∃y).R!(x̂, y) |
| ∗12·1 | at one argument | at two (`one_separate`, `B_readings_separate`) | (∃w).R!(x̂, ŷ, w) |
| ∗12·1, ∗12·11 | at nought, one and two (`order_up_to_two`) | at three (`expressions_separate`) | (∃w).R!(x̂, ŷ, ẑ, w) |

- **For function letters** the separation is already at one argument, and stays even
  when reducibility for the letters of *every* arity and order is added
  (`letters_separate`). In that case the quoted theorem would fail; it is a theorem
  about reducibility with comprehension at all orders.
- **For the unrestricted logic** the separation at three holds as well, against strict
  comprehension at all orders and reducibility for all expressions of at most two
  arguments (`general_separate`).

## Why they agree up to two

The order reading asks for a predicative function coextensive with a given expression
of lowest order. At one and two arguments that is an instance of ∗12·1 or ∗12·11.

## Why they part at three

The separating structure has *all* properties and *all* relations of two individuals, and
of the relations of three only those that finitely many two-place ones decide. A matrix
built from these is again so decided: strict comprehension holds. With a pairing of
individuals, a single matrix R!(x, y, z, w) can say "w codes the triple x, y, z, and
the triple is good". Its projection (∃w).R! is not decided by finitely many two-place
relations. Its order is the lowest possible, so the order reading demands a function
for it, and there is none.

## Correction to earlier statements

CC-065, result 7 and decision 1, says that with reducibility the two readings prove the
same theorems. That is right for reducibility at **every** number of arguments. PM
assumes it at one and two only. There, the choice of reading matters from three
arguments on.

Whether PM ever needs a function of three arguments in this way is a separate,
historical question. PM says of the axioms for three or more that they "are not
indispensable for our purpose".
