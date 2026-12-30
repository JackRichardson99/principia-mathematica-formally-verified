# Complete typed semantics (CL-102)

Status: experimental, AI-drafted, provisional pending independent review by
Codex. Nothing here is declared complete or published.

## What was built

`Research/M2/TypedSemantics.lean` and `Research/M2/TypedModels.lean`
(namespace `M2.SectionB.Typed`) give a second, typed interpretation of the
Section B language, continuing Route A from #149. The existing interpretation
(`evaluate`, `evalF`, `Models`), its counterexample `trace_unsound`, and the
restricted sound calculi (`TraceS`, `XTraceS`, `GTraceS`) are unchanged and
still checked by CI.

| Component | Declaration |
|---|---|
| Type-indexed domains | `RouteA.Dom α : Ty → Type` (ind ↦ α, prop ↦ Prop, arr a b ↦ Dom a → Dom b) |
| Typed values | `TV α := Option (Σ k, Dom α k)` |
| Application | `tapp` (applies only at the argument's own type, otherwise no value) |
| Term evaluation | `tev` |
| Formula semantics | `tF` (a binder of type `k` ranges over all of `Dom α k`) |
| Typed assignments | `TModels G σ` (each name gets a value of its declared type) |
| Substitution semantics | `tev_ren`, `act_eq`, `applyF_iff`, `instantiate_iff`, `generalize_iff`, `shift_iff`, `insert_iff` |
| Definitional expansions | `expands_iff` (all of d01–d08), `ext03_iff`–`ext06_iff`, `atstep_iff`, `xatstep_iff` |
| Typing preservation | `tev_typed` (well-typed terms whose quantifiers range over individuals get a value of their type) |
| Limit of typing preservation | `typed_term_uninterpreted` |
| Model witnesses | `σA_models`, `typed_models_exist`, `σN_models`, `every_type_inhabited` |

## Results

All results assume one individual `x : α` and use only `propext`,
`Classical.choice` and `Quot.sound`.

1. `tsound`: every formula derivable in the **original calculus `Trace`**,
   with no restriction on its steps, holds in every typed model.
2. `txsound`: the same for `XTrace`.
3. `tgsound`: the same for `GTrace`, generalized ∗9·11 included.
4. `badF_typed_valid`: the formula behind `trace_unsound` holds in every
   typed model. The defect found in the earlier work is a defect of the
   earlier interpretation relative to the calculus, not a proof that the
   calculus derives something false in every reasonable interpretation.
5. `instance_not_derivable_trace` and
   `contraction_instance_not_derivable_trace`: the obstruction instances of
   #135 (`MI`, `MCI`) are not derivable in `Trace` itself. The earlier
   results needed the hypothesis `StepsHold ctxO Nat`; these need none.
6. `instance_not_derivable_X`, `instance_not_derivable_G`,
   `contraction_instance_not_derivable_G`: the same instances are not
   derivable in `XTrace` or `GTrace`.
7. `consistent_G`: `GTrace` does not derive the negation of `¬A(3,4) ∨ A(3,4)`.

## What this does and does not show

- This is a new interpretation, chosen because it gives every type a value
  once there is one individual. It is not claimed to be the interpretation
  Whitehead and Russell intended. The earlier interpretation is not replaced.
- The soundness of unrestricted `GTrace` proved here is relative to the
  typed interpretation only. It is a different statement from the soundness
  of `GTraceS` relative to `evalF`, and neither implies the other.
- Result 5 says that the particular instances that the #129 route would need
  are underivable. It does not say that ∗9·21 is underivable.
- Term-level quantifiers are read exactly as `evaluate` reads them: over
  individuals, and with no value at any other type. `typed_term_uninterpreted`
  records that a well-typed term quantifying over propositions has no value.
  A semantics with an impredicative `Prop` there is possible but is not built.
- No ramified orders are modelled; types are simple.

## Verification

Commands (Lean 4.35.0):

```
lake env lean Research/M2/TypedSemantics.lean
lake env lean -o .lake/build/lib/lean/Research/M2/TypedSemantics.olean Research/M2/TypedSemantics.lean
lake env lean Research/M2/TypedModels.lean
```

CI steps "Check the complete typed semantics (CL-102)" and "Check typed
models and unrestricted non-derivability (CL-102)" pin every `#print axioms`
line exactly and fail on any error, sorry or warning. Both were run locally
and passed.
