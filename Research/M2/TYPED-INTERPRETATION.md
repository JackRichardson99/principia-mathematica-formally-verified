# Route A: a complete typed interpretation (CL-095)

Status: experimental, AI-drafted, pending review by Codex. A feasibility
result, not a finished semantics. The restricted sound interpretation of #144
is kept unchanged as the comparison.

## What is proved (`TypedInterpretation.lean`)

1. **The defect is in the value space, not in the choice of model.**
   - `trace_unsound_every_domain`: over every inhabited individual domain,
     `Trace` derives a formula that is false in a model of `ctxO`.
   - `witnessed_iff_sup`: under the existing `Realizes`, a type has a value
     exactly when it is one of the six supported types. So `ind → ind`,
     `(ind → prop) → prop` and every other type outside the six are empty,
     whatever the domain (`not_all_witnessed`).
   - So no model, and no domain, repairs `Trace`. A repair has to change the
     value space.
2. **A typed value space removes the obstruction at the level of the failing
   step.**
   - The space: `Dom α : Ty → Type` gives `ind` the individuals, `prop` the
     propositions, and `a → b` the functions from `Dom α a` to `Dom α b`.
   - Every type has a value once there is one individual (`dom_default`,
     axiom-free).
   - ∗9·05 and ∗9·06 hold at every type in this space (`typed_d05`,
     `typed_d06`).
   - The step behind `trace_unsound` holds at `ind → ind` in the typed space
     (`typed_bad_step`), and fails in the existing one (`existing_bad_step_fails`).

## What is not built

A full Route A semantics needs each of the following. None of them is
implemented here.

| Component | What it needs |
|---|---|
| Individual domains | `Dom α .ind = α`, inhabited: done |
| Function spaces | `Dom α (a → b) = Dom α a → Dom α b`: done |
| Higher-order valuations | Free names valued as `(k : Ty) × Dom α k`, checked against the context |
| Typed variable environments | Bound indices valued as a typed list matching the binder types |
| Quantification over admissible values | `∀ v : Dom α k` and `∃ v : Dom α k` |
| Function application | Term evaluation by typing derivation, since the term language `T` is untyped |
| Term-level quantifiers | A meaning for `T.all` at each type, or the `Adm` restriction kept |
| Semantic substitution | The typed counterpart of `Reproduces` and `open_reproduces` |
| Existence of witnesses | Automatic once every `Dom α k` is inhabited |
| Nonempty-type conditions | Only `ind` needs one individual; all other types follow |

### Whether it would repair `Trace` without restricting it

- **The expectation.** Every existing step equivalence fails only because its
  source has an existential over an unwitnessed type (`xatstep_iff` with `ExW`).
  In `Dom α` every type is witnessed. So, once the remaining components are
  built, every step would be an equivalence and full `Trace` would be sound with
  no restriction.
- **Not yet a theorem.** The semantic substitution lemmas would have to be
  re-proved for the typed space.
- **No historical claim.** Whether the typed space matches Whitehead and
  Russell's intended semantics is not claimed. Their orders and ramified types
  are not modelled.
