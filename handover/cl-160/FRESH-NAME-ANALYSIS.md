# Is the fresh-name supply of `Trace.rename_any` necessary? (CL-148, CL-149)

Experimental, AI-drafted, pending independent review by Codex. **Necessity is
not established.** Nothing below infers necessity from the failure of a proof
technique.

Lean: `Research/M2/ContextMeta.lean` (namespace `M2.SectionB.ContextMeta`).

## The five readings of the assumption

| Reading | Status | Lean |
| --- | --- | --- |
| An unbounded supply of names of every type declared in the source context | sufficient (CL-138) | `RenameGen.Trace.rename_any`; re-derived as `rename_any_again` |
| A supply only for the types that are actually generalized | sufficient, for a derivation recorded in `TraceR` | `TraceR.rename_local` |
| No generalization at all | no supply needed | `rename_without_generalization` |
| A temporary extension of the target with a supply | sufficient **if** traces can be strengthened back to the target | `rename_via_extension` |
| Context weakening followed by strengthening | weakening always holds; strengthening holds when the smaller context has a supply of every type declared in the larger | `weaken`, `strengthen_of_supply`, `remove_unused` |

So the assumption can be moved, but not yet removed: removing it from a target
G' is equivalent, by `rename_via_extension` and `weaken`, to strengthening from
an extension of G' back to G' for the formulas in question. Strengthening is
proved only when G' already has the supply (`strengthen_of_supply`), which is
circular for this purpose. That is the precise obstruction: **strengthening of
`Trace` in a context with finitely many names of some generalized type.**

## A finite reserve

The proof of `rename_any` redirects each generalized name to a name beyond the
free names of the renamed premise. A finite reserve suffices for a particular
derivation if, at each generalization step, some name of the right type is not
free in that renamed premise. A bound in terms of the derivation would count,
per type, the generalization steps on a path plus the names free in the
premises; stating it needs a derivation measure that `Trace` (a `Prop`) does not
carry. `TraceR.rename_local` is the part that is proved: the reserve is needed
only for the types the record says are generalized.

## A candidate counterexample (open)

`Candidate`: in a context `two` with individual names 0 and 1 and a relation
name 3, `(y). ∼R(0, y) ∨ R(0, y)` is derived by ∗2·1 and generalization over 1
(`source`). Identifying 0 and 1 is type-preserving into the context `one`,
which has the individual name 0 only (`collapse_typed`), and it leaves the
formula unchanged (`target_formula`). In `one`:

- the only individual name is 0 (`only_individual`), and `one` has no supply
  (`one_no_supply`), so `rename_any` does not apply;
- generalizing 0 gives `(y). ∼R(y, y) ∨ R(y, y)`, which is a different formula
  (`generalize_zero_differs`).

Whether `(y). ∼R(0, y) ∨ R(0, y)` is derivable in `Trace one` by some other
route (definitional expansions, ∗9·1 and ∗9·11, scope steps) is **not known**.
A proof that it is not derivable would show the supply necessary for
`rename_any`; it would need an invariant of `Trace one` that this formula
violates. A semantic invariant cannot be the standard one: the formula is valid,
and identifying names preserves validity. This is the same question as the
finite-variable phenomena of first-order Hilbert systems, which suggests, but
does not show, that the supply may be needed.

## Transport to the experimental calculi

Weakening for `XTrace` and `GTrace` is on `research/generalized-logic`
(`ContextMetaX.lean`). Renaming and strengthening for them are not proved.
