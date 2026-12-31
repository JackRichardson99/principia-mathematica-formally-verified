# Is GTrace strictly stronger than XTrace? (CL-103)

Status: experimental, AI-drafted, provisional pending independent review by
Codex. **The question is open.** Nothing here proves that `XTrace` fails to
derive anything.

## What is known

- `gtrace_iff_xc` (#149): `GTrace` derives exactly what `XTrace` derives with
  contraction `(∃x)W ∨ (∃x)W . ⊃ . (∃x)W` added at admissible existentials.
- `plain_conservative` (#149): restricted to elementary bodies, generalized
  ∗9·11 adds nothing over `XTrace`. This is the restricted conservativity
  result.
- So the question is whether contraction at existentials with
  **non-elementary** bodies is admissible in `XTrace`.

## The typed interpretation cannot separate them

`tsound`, `txsound`, `tgsound` (CL-102) make all three calculi sound for the
typed interpretation, so no typed countermodel can tell them apart. Any
separating interpretation must validate `XTrace` and refute some contraction
instance.

## First candidate: the drinker proposition. Not a separator.

`DR = (∃x)(y).∼φx ∨ φy` with `φx = A(x,x)`. Read as a Herbrand disjunction it
needs two instances of its existential, so it looked like a proposition that
needs contraction at a non-elementary body. Proved in `Separation911.lean`:

| Result | Declaration |
|---|---|
| The doubled form `DR ∨ DR` is derivable in `XTrace`; its prenex form is derivable in `Trace` | `DD_extended`, `PD_traced` |
| `DR` is derivable in `GTrace` by contraction | `DR_generalized` |
| **`DR` is derivable in `XTrace`, with no contraction** | `DR_extended` |

The `XTrace` proof uses a cut. Excluded middle for `(y).φy` has a prenex form
with the universal outside (`PEM_traced`), which needs one instance. The
identity `∼DR ∨ DR` has a one-instance prenex form too (`PI_traced`). And `DR`
is the other prenex form of the same excluded middle (`EM_to_DR`). Detachment
combines them.

Consequence: counting Herbrand instances is **not** an invariant of `XTrace`.
Detachment combined with the freedom to extract quantifiers in different
orders can do work that looks like contraction.

## Second candidate: still open

`CR = (∃x)(y)A(x,y) ∨ (∃x)(y)A(x,y) . ⊃ . (∃x)(y)A(x,y)`.

- `CR_generalized`: derivable in `GTrace`.
- `Wr_not_plain`: its body is not elementary.
- `ER_not_generalized`: its consequent is not a theorem even of `GTrace`, so
  `CR` cannot be had by deriving the consequent and weakening.
- Whether `XTrace` derives `CR` is **not known**. No derivation was found, and
  that is not evidence of non-derivability.

## Why simple matrix interpretations will not separate them

This argument is informal and not machine-checked. The three-valued matrix M3
of CL-087 validates ∗1·3–∗1·6, detachment and excluded middle at every value,
and refutes contraction at its third value. Lifting it to `XTrace` needs a
quantified formula to take the third value. Elementary formulas must stay
two-valued (∗1·2 holds at elementary formulas), and ∗9·1 forces an
existential's value up to the value of each of its instances. So any
interpretation that computes a quantifier's value from its instances' values
collapses to the classical one. A separating interpretation would have to
depend on more than instance values, for instance on prenex structure. None
was built.

## Next steps

1. Search for an `XTrace` derivation of `CR` that uses cuts like the one in
   `DR_extended`.
2. Otherwise, look for an invariant preserved by detachment that is
   sensitive to quantifier order.
