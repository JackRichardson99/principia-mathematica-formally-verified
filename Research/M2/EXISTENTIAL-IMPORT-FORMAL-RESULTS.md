# Existential import of ∗9·05–∗9·08: formal results (CL-034)

AI-drafted, pending review by Codex. This file reports Lean results about the modern semantics `Soundness.evalF`. It makes no historical claim. The comparison with the printed text is kept separately.

For each result: A is the Lean statement, B what it means.

## Instance-specific conditions (#124, `ExistentialImport.lean`)

- A: `d05_exact σ ρ a p r h`. B: at one environment, the d05 step is an equivalence exactly when type `a` is realized or the separate disjunct `r` is false. `d06_exact` is the same for d06.
- A: `d07_exact`, `d08_exact`. B: at one environment, exactly when the existential's type is realized, the universal's type is not, or the universal disjunct is false.
- A: `d01_iff` to `d04_iff`. B: these four steps are equivalences at every environment over every domain.

## Uniform conditions (this PR, `ExistentialUniform.lean`)

The admissible class is every environment `σ ρ`, every body `p` and, for d05 and d06, every elementary (`Plain`) separate disjunct `r`. Within that class:

| Lean | Necessary and sufficient condition for uniform validity |
|---|---|
| `d05_uniform a`, `d06_uniform a` | `Witnessed a`: some value realizes the existential's type |
| `d07_uniform a b`, `d08_uniform a b` | `Witnessed b ∨ ¬ Witnessed a` |
| `d05_uniform_ind` | at `ind`: a nonempty domain |
| `d05_uniform_prop` | at `prop`: always, over every domain |
| `d05_never_uniform_fun` | at `ind → ind`: never, over any domain |

Necessity is forced by one instance: an always-true separate disjunct and an always-true body (`q0` under the all-true environment). Sufficiency is the `.mpr` of the exact theorem.

`instance_not_uniform` shows the distinction matters. Over the empty domain one d05 instance is an equivalence (#124's `hypothesis_not_necessary`), while the uniform statement fails.

## Four notions kept apart

- **Empty domain.** `α` is empty. It matters only through `ind`, by `witnessed_iff`.
- **Type with no realizing value.** `¬ Witnessed a`. This is what the conditions above test. Over a nonempty domain it still happens at `ind → ind` and at the other types `Realizes` does not interpret. That is a feature of this semantics, not of the printed text.
- **Unsatisfied body.** A `p` true at no value. The uniform theorems quantify over every `p`, so this never breaks a step whose existential type is realized.
- **Quantifier with no admissible values.** A binder over an unrealized type. A universal is then vacuously true and an existential false, which is exactly where d05–d08 can fail.

An empty class in PM's sense, a predicate value true of nothing, is an unsatisfied body here, not an empty domain.

## Axioms

All eight new theorems depend on `[propext, Classical.choice, Quot.sound]`, the permitted set, because the exact conditions they rest on are classical. CI checks each line.

## Verification

`lake env lean Research/M2/ExistentialUniform.lean`, after building the five modules before it as CI does. There were no errors, warnings or `sorry`, and all 8 axiom lines are as listed.
