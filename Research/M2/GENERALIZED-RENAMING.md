# Generalization-sensitive renaming (CL-137, CL-138)

Experimental, AI-drafted, pending independent review by Codex. Nothing here is
a milestone or a final conclusion.

Lean: `Research/M2/RenameGen.lean` (namespace `M2.SectionB.RenameGen`).
CI step: "Check generalization-sensitive renaming (CL-137, CL-138)".

## The problem

`Trace.rename` (#162, `Rename9.lean`) carries a trace along a type-preserving
renaming π of free names, but only when π is injective. Injectivity is used at
one place only: the generalization rule, through `rn_abstract`
(renaming commutes with abstracting a name). Every other rule renames without it.

## The exact condition at a generalization step

`GenSafe π y u := ∀ z, Occurs z u → π z = π y → z = y`

π must not send the generalized name y to the same name as any *other* name
free in the premise u. This is a condition on collisions between y and every
free name of u, not only between generalized names.

`rn_abstract_gen`: under `GenSafe π y u`,
`applyF (rn π) (abstractF y u) = abstractF (π y) (applyF (rn π) u)`.

Negative controls (all in Lean):

- `injective_on_generalized_not_enough`: the map identifying 1 and 3 is
  injective on the one generalized name, 3, but `GenSafe` fails, because 3
  collides with the free name 1 of `p ∨ r`.
- `unsafe_step_fails`: there renaming and abstraction really do not commute.
- `bound_untouched`: renaming never acts on de Bruijn indices, so capture of a
  bound variable cannot arise; the only failure is the identification above.
- `identification_not_injective_on_formulas`: a non-injective π sends two
  different formulas to one.

## The recorded companion `TraceR` (CL-137)

`TraceR R G m u` is `Trace` with one change: the generalization rule also
requires `R y u` for the step generalizing y over u. Every other rule is copied
unchanged. R is the record of which names are generalized over which formulas.

| Requirement (CL-137) | Lean |
| --- | --- |
| Erasure | `TraceR.erase : TraceR R G m u → Trace G m u` |
| Preservation | `TraceR.ofTrace : Trace G m u → TraceR (fun _ _ => True) G m u` |
| Correspondence | `trace_iff_traceR_true` |
| Correct recording | the rule `TraceR.generalize` takes `R y u` for the exact (y, u) of the step |
| Monotonicity | `TraceR.mono` |
| No unauthorized primitives | `TraceR` has the same fifteen constructors as `Trace`, with the same hypotheses plus `R y u` at one |
| No added strength | `TraceR.erase`; everything a `TraceR` derives, `Trace` derives |

`Trace` itself is unchanged. No axiom, `sorry` or `admit` is used; the axiom
lines are in the CI step (at most `propext` and `Quot.sound`).

## The renaming theorems (CL-138)

1. `TraceR.rename`: if π is type-preserving and `GenSafe` at every recorded
   step (`∀ y u, R y u → GenSafe π y u`), a recorded derivation becomes a
   recorded derivation of the renamed formula, with the image record. No
   injectivity is assumed. `trace_of_recorded` is the `Trace` form.
2. `rename_of_injective`: the injective case, which is `Trace.rename` of #162.
3. `Trace.rename_any` (the strongest form proved): if the target context has an
   unbounded supply of names of every type declared in the source context
   (`Supply G' k := ∀ n, ∃ y, n ≤ y ∧ G' y = some k`), then *every*
   type-preserving π carries a trace to a trace. Proof: at each generalization
   over y, first redirect y to a name of its type beyond every free name of the
   renamed premise (`fMax`, `occurs_lt`); `GenSafe` then holds by freshness;
   the conclusion is the same formula, because the abstracted name does not
   occur (`close_names`, `rn_congr`). No record is needed.

Supporting lemmas: `rn_act_occ`, `rn_applyF_occ` (the renaming laws asked only
on names that occur), `act_ext_occ`, `applyF_ext_occ`, `rn_congr`, `rn_comp`
(composition of renamings), `tMax`/`fMax` with `fv_lt`/`occurs_lt`.

## What was investigated, and what remains open

- Composition: `rn_comp` proves `rn σ ∘ rn π = rn (σ ∘ π)` on formulas, so
  renamings compose; `rename_any` is closed under composition because its
  hypotheses are.
- Nested quantifiers: handled by `under`; the proofs go through every binder
  (`rn_applyF_occ` and `applyF_ext_occ` lift the agreement conditions under
  binders).
- Substitution: `pm91` and `pm101` instantiate a free name; `rn_instantiate`
  needs no injectivity. Substitution of formulas for names is not renaming and
  is CL-140, not this file.
- Side conditions: `Fits911`, `BodyAt`, `Ready`, `Plain`, `Expands`, `AtStep`
  are preserved by every type-preserving renaming (from #162, no injectivity).
- Collisions: the only collision that matters is between the generalized name
  and another name free in the premise of that step (`GenSafe`). Collisions
  between other names, generalized or not, are harmless.
- Open: whether `Supply` is necessary for `rename_any`. Without it, a context
  with a single individual name cannot redirect a generalized name. No
  counterexample has been constructed, and none is claimed. The supply-free
  route is `TraceR.rename`, which needs the derivation recorded in `TraceR`;
  the existing ∗9 traces were built in `Trace`, and recording them would mean
  rebuilding them through `TraceR`.
