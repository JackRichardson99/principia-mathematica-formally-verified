# A prototype of ramified orders (CC-022)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `Research/M3/RamifiedCalculus.lean`, on `Research/M3/RamifiedTypes.lean`
(#121, preliminary). M2 is unchanged and does not import it.

## What it contains

| Subject | Definition or result |
|---|---|
| Types | `ind`, or a list of argument types with a level; `order` is 0 or the level |
| Vicious-circle condition | `WF`: every argument has lower order than the function |
| Predicative type | level = highest argument order + 1 |
| Order-sensitive variables | `RCtx` declares each name with a full type, level included |
| Typing | `RHas`, `RTyped`; arguments must match exactly, level included |
| Order of an expression | `ordF`: highest order of a free variable, or of a bound variable plus one |
| Function quantification | `bind` at any well-formed type |
| Order-preserving substitution | `order_preserved`: a type-respecting substitution keeps typing and leaves the order *equal* |
| No self-application | `no_self_application` |
| Erasure to simple types | `erase_typed`, `erase_apply`: preserves typing, commutes with every substitution |
| Link to M2 | `erase_comp`: the instance at ∼Px erases to the formula of `Star12Boundary` |

## One simple type, two orders

`same_simple_type_two_orders`. Take two matrices in one individual variable x:

- `P x`, with P of level 1: order 1;
- "every level-2 function true of c is true of x": order 3.

Functions representing them have types of level 1 and level 3. These erase to
the same simple type, and they differ. The difference matters: the second is
provably represented at level 3 and provably *not* represented at level 1 by
restricted comprehension.

## Choices that Codex and Jack should review

1. **Exact levels.** A function of level 1 may not be put where level 2 is
   declared. In a cumulative system it could. PM p. 172 speaks of functions "of
   the same order".
2. **Filling a place keeps the level.** φ(x, y) with y filled by a name keeps
   φ's level.
3. **Levels, not only order.** A type may have any level above its arguments, as
   PM allows on p. 171 ("any order superior to the order or orders of its
   arguments").
4. **Generalization over any declared type.** PM p. 173 uses only predicative
   functions as apparent variables. The prototype is wider.
5. **No propositions as variables**, in line with PM p. 172.

## Not done

- Typical ambiguity is not represented; every statement has fixed levels.
- Derivations are not erased. That theorems of `RTrace` become theorems of M2 is
  not proved.
- The calculus has ∗1·2–∗1·6, rules for instances, ∗10·12 and generalization. It
  has not been used to develop ∗10 or ∗11 again.
- Reducibility is not assumed anywhere.
