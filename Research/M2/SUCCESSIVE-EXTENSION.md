# Successive extension of ∗9·11 by logical complexity (CL-105)

Status: experimental, AI-drafted, provisional pending independent review by
Codex.

## The three readings compared

| Reading | Calculus | ∗9·11 allowed at |
|---|---|---|
| Elementary (printed) | `Trace`, `GTraceP` | elementary bodies |
| Per-level schemata | `GTraceL G n` | bodies with quantifier count `qc W ≤ n` |
| Uniform (reconstruction convention) | `GTrace` | every admissible body |

## Results (`SuccessiveExtension.lean`, namespace `M2.SectionB.Levels`)

| Result | Declaration |
|---|---|
| Each finite level embeds in the uniform calculus | `GTraceL.toG` |
| The levels are cumulative | `GTraceL.mono` |
| **Every uniform derivation has a finite level** (the largest count of a body at which it uses ∗9·11) | `GTrace.level` |
| The uniform calculus is exactly the union of the levels | `uniform_iff_some_level` |
| Level 0 is the elementary restriction and adds nothing over `XTrace` | `level0_plain`, `level0_conservative` |
| **Successive extension**: ∗9·11 at bodies of count ≤ n gives ∗1·2 (contraction) at every admissible formula of count ≤ n + 1 | `con_levelL` |
| The CL-103 candidate `CR` is at level 1 | `CR_level1` |
| `CR` is at level 0 exactly when `XTrace` derives it | `CR_level0_iff` |

Only `propext` and `Quot.sound` are used. No axiom, `sorry` or new primitive
is introduced beyond the constructors of `GTraceL`.

## Three measures that do not coincide

- **Quantifier count** (`qc`, used for the levels): every formula binder,
  wherever it is.
- **Quantifier depth** (`qdepth`): the longest chain of nested binders.
  `qdepth_le_qc` proves depth ≤ count. `count_ne_depth` exhibits count 4 at
  depth 2.
- **Simple-type level** of the binders (`bindLev`). `depth_vs_type` exhibits
  depth 2 at type level 0, and depth 1 at type level 1. So neither of depth
  and type level bounds the other.
- `count0_not_plain`: a body with a term-level quantifier has count 0 and is
  not elementary. The elementary restriction is narrower than "count 0".
- **Ramified order** is not modelled anywhere in the project. Nothing here
  says anything about it.

## The authors' repetition claim

The second-series p. 137 says that "by merely repeating the proofs … ∗1—∗5
hold when p, q, r are replaced by propositions containing any number of
apparent variables". `con_levelL` gives a precise sense in which this
works: each level's ∗9·11 delivers ∗1·2 one level up. That is the one
non-linear primitive. The linear primitives were already generalized over
`XTrace` (CL-074, `GeneralizedPrimitives.lean`: `pm13_general`–`pm16_general`, `pm21_general`; `taut_not_linear` shows ∗1·2 is the one non-linear schema). What the theorem does not
give:

- The printed text provides only the elementary ∗9·11. On this reading the
  repetition needs a new ∗9·11 at each level. That is a per-level schema,
  not something the elementary schema yields.
- Whether each level is strictly stronger than the one below is **open**. At
  level 0 it is the CL-103 question exactly (`CR_level0_iff`).
- None of this says the authors had these levels in mind.
