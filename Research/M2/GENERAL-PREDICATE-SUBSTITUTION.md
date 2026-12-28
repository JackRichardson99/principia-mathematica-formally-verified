# Substitution for proposition and predicate names (CL-150, CL-151)

Experimental, AI-drafted, pending independent review by Codex. Universal
admissibility of substitution is **not** assumed or claimed.

Lean: `Research/M2/PredSubst.lean` (namespace `M2.SectionB.PredSubst`).

## Specification

| Item | In this development |
| --- | --- |
| What is substituted | names (proposition, predicate or individual names) |
| What is put for a name | an *elementary closed term* (`Elem`): names and application only, no quantifier, no bound index |
| Arity, argument and result types | the image of a name of type k must have type k in the target context (`Admissible.typed`); so a predicate name of type ind → prop takes a term of type ind → prop, such as R(c, ·) for a relation R of type ind → ind → prop and an individual c |
| Free-variable conditions | the images may contain any names declared in the target context |
| Bound variables | none occur in an image, so no lifting of the image is needed (`ren_elem`) and substitution passes under binders unchanged (`act_under_sb`, `applyF_under_sb`) |
| Capture avoidance | at abstraction of a name x: x is not substituted, and x occurs in no image of another name free in the formula (`sb_abstract`); dropping it fails (`capture_breaks`) |
| Lifting, shifting, instantiation | commute with substitution (`sb_lift`, `sb_shift`, `sb_insertOuter`, `sb_instantiate`) |
| Simultaneous substitution | σ acts on all names at once |
| Composition | `sb_comp_act`: substituting σ and then τ is substituting `fun y => act (sb τ) (σ y)` |
| Well-formedness | `plain_sb`, `has_sb`, `typed_sb`, `scope_sb`, `ready_sb`, `bodyAt_sb`, `expands_sb`, `atStep_sb`, `fits911_sb` |

Not covered: a compound **formula** for a proposition name (needs formula-level
substitution for atoms), and a propositional function given by a formula with
an individual slot (the syntax has no formula abstraction). These are levels 4
and 5 of `PREDICATE-SUBSTITUTION.md`.

## Preservation of derivations

`TraceW R W` is `Trace` that records each generalization step (R y u) and each
witness name of ∗9·11, ∗9·1 and ∗10·1 (W y). `TraceW.erase` and
`TraceW.ofTrace` make it equivalent to `Trace` (`trace_iff_traceW`).

`TraceW.subst`: if σ is admissible from G to G', leaves every recorded witness
and generalized name in place, and puts no generalized name into the image of
another name free in the generalized formula, then a recorded derivation of u
in G gives a `Trace` derivation of the substituted u in G'.
`subst_propositional` is the case with no witness and no generalization step.

Rule by rule, the conditions are needed only at these rules:

| Rule | Condition | Why |
| --- | --- | --- |
| ∗9·11 (`pm911`), ∗9·1 (`pm91`), ∗10·1 (`pm101`) | the witness name is not substituted | the rules take a name as witness (`SubstLevels.witness_obstruction`) |
| generalization | the generalized name is not substituted and is not captured | `sb_abstract`, `capture_breaks` |
| every other rule and every expansion | none beyond admissibility | `plain_sb`, `ready_sb`, `expands_sb`, `atStep_sb` |

So the earliest rules that prevent unrestricted substitution are the witness
rules of ∗9 and ∗10·1; generalization needs only the usual freshness.

Non-vacuity: `Examples.lem_fx` puts f x for a proposition p in ∗2·1;
`Examples.all_lem_R` puts R(c, ·) for a predicate f through a generalization,
giving (x). ∼R(c, x) ∨ R(c, x).

## The other calculi (CL-151)

Not proved here. `TraceS` adds conditions `exS u = true` at the scope steps;
substitution of elementary terms does not change binder types, so these should
be kept, but that is not checked. `XTrace`, `XTraceS`, `GTrace` and `GTraceS`
add scope steps (no name condition) and, for the generalized ones, `g911`,
whose two witness names would need the same condition as `pm911`. None of this
is formalized; it is the next step.

## Applying it to the ∗9 entries (CL-152)

The existing ∗9 traces are `Trace` derivations. `TraceW.subst` needs them
recorded in `TraceW`, with the record showing which names are witnesses and
which are generalized. That record is not available without rebuilding the
traces through `TraceW`, so **no ∗9 assertion is yet proved under predicate
substitution**. In every ∗9 trace read so far the witnesses and generalized
names are individuals, so once recorded, substitution for proposition and
predicate names would meet the conditions; this is an expectation, not a result.

## Semantic substitution (CL-154)

`Research/M2/SemSubst.lean`, for the interpretation `Soundness.evalF`:

- `eval_subst`: the substituted formula is true in (σ', ρ) exactly when the
  original is true with each name read as the value of its image. Quantifiers
  need no extra condition, because images contain no bound index.
- `models_subst`: an admissible substitution turns a model of the target
  context into a model of the source context (the images have the right types,
  by `eval_safe`).
- `valid_subst`: so truth in every model of the source context carries over to
  every substitution instance in every model of the target context.
- Non-vacuity: `Examples.model_exists` is a model of the example context, and
  `Examples.instance_true` evaluates a substituted instance there.

No soundness theorem is used or stated. The regression safeguards of the
soundness defect (#143) are untouched: `semantic_regression.py --self-test`
passes, and no new declaration takes an impossible hypothesis.
