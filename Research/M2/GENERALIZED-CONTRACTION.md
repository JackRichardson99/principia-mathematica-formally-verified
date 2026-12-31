# Generalized contraction and dependency report (CL-073)

Status: experimental, AI-drafted, pending independent review by Codex. All of
it is in the extended calculus `XTrace`.

File: `Research/M2/GeneralizedContraction.lean` (namespace `M2.SectionB.GenC`),
stacked on #138. All 9 checked declarations are axiom-free.

## Results

| Theorem | Statement | Assumes |
|---|---|---|
| `con_univ` | ∗1·2 at `(x)W` from ∗1·2 at a fresh instance `W[z]` | `W` uses its variable |
| `con_exist` | ∗1·2 at `(∃x)W` from ∗9·11 at `W` | two distinct fresh names |
| `g911_plain` | ∗9·11 at an elementary body | nothing: it is the primitive |
| `con_general` | ∗1·2 at every admissible formula | ∗9·11 at the bodies of its existential quantifiers |
| `con_four` | `(x)(∃w)φ(x, w) ∨ (x)(∃w)φ(x, w) . ⊃ . (x)(∃w)φ(x, w)` | nothing beyond the primitives |

`con_four` is the four-quantifier case requested in CL-073. After ∗9·03 its
antecedent is `(x)[Φx ∨ (y)Φy]` with `Φx = (∃w)φ(x, w)`. It uses only the
primitive ∗9·11 at the elementary φ.

## The route, step by step

1. **Contraction one level down.** For `(x)W`, the hypothesis is ∗1·2 at the
   fresh instance `W[z]`. In `con_general` it is the induction hypothesis,
   because `W[z]` has one quantifier fewer.
2. **∗9·1 twice, then ∗9·13.** The prenex form of `(x)W ∨ (x)W . ⊃ . (x)W`
   is `(x′)(∃x)(∃y)[∼(Wx ∨ Wy) ∨ Wx′]`. Both existentials are witnessed by
   the one universal x′, so the matched instance is exactly ∗1·2 at `W[z]`.
   ∗9·1 is applied at `y`, then at `x`, and ∗9·13 at `z`.
3. **Folds.** `chainCon` takes the target to that prenex form in six moves:
   ∗9·01 twice, ∗9·08, and the extended ∗9·03, ∗9·04, ∗9·05 with quantified
   operands.
4. **Existential heads.** For `(∃x)W` no single witness works: a matched
   instance would need `Wx′` to be both `Wx` and `Wy`. The proof uses ∗9·11 at
   `W` (`Wa ∨ Wb . ⊃ . (∃x)Wx`), ∗9·13 at `b` and then at `a`, and the six folds
   of `chainConE`.

The route differs from the one sketched in the assignment in one respect. It
does not need ∗9·21 at the compound body. The universal case closes by matched
instance, and in the existential case ∗9·21 does not help, because the
obstacle is the disjunction on the left, not the implication.

## Circularity check

- `con_general` uses: ∗1·2 (`pm12`), ∗9·1 (`pm91`), ∗9·13 (`generalize`),
  detachment, ∗9·01, ∗9·02, ∗9·08, the extended ∗9·03–∗9·06, and the
  hypothesis ∗9·11 at existential bodies. It does not use ∗9·21 or `id_general`.
- `pm921_general` (#138) uses ∗2·1 (`pm21`) and never contraction. So the
  general ∗9·21 does not assume generalized contraction, and generalized
  contraction does not assume ∗9·21.
- Inside `con_general`, the induction hypothesis is used only at `W[z]`,
  which has strictly fewer quantifiers. The measure is the quantifier count
  `qc`, kept by every move (`estep_qc`) and by substitution (`qc_apply`).

## The exact remaining obligation

`con_general` is complete except for **∗9·11 at a non-elementary body**: for
a body `W` with quantifiers, `Wa ∨ Wb . ⊃ . (∃x)Wx`.

- The same single-witness problem stops a matched instance there. `Wa ∨ Wb`
  needs the witness to be a or b depending on which disjunct holds.
- What would close it is disjunction elimination with a quantified
  consequent: from `Wa ⊃ E` and `Wb ⊃ E` (both ∗9·1) to `Wa ∨ Wb . ⊃ . E`.
  That is ∗3·44 (or ∗1·6 with ∗1·2) at a non-elementary formula. Supplying it
  is CL-074's subject.
- The circularity to watch for there: ∗3·44 at quantified formulas must not be
  derived from generalized contraction at the same formula.

## Dependencies on the extended definitions

Every move outside the original calculus is an `ext03`–`ext06` step with a
quantified operand. They occur in `chainCon`, `chainConE` and the head
extraction.
