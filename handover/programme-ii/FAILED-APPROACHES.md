# Failed and abandoned approaches

- **∗9·31 from the unchanged rules:** none found. Line (3) expands to ∀x∀y∃z, and the target fold is ∀x∃z∀y. That step is a quantifier interchange, which the existing AtStep cases do not provide. Moved to the experimental #132.
- **A derivation-wide `StepsOK` predicate over `Trace`:** Lean rejected the Prop-valued structural recursion (large elimination from an inductive Prop). Replaced by the `StepsHold` hypothesis (#131).
- **`simp` for `Plain`/`Occurs` goals:** it brought in `propext`. Replaced by explicit terms, so the declarations are axiom-free.
- **Local `verify.sh`:** bwrap cannot bind-mount the symlinked `.lake`. Left to CI.
- **Reading theorem bodies with `ConstantInfo.value?`:** it returns none for theorems. Matching on `.thmInfo` works.
- **Re-fetching Gutenberg #78050:** blocked by the proxy (403). Not retried.
- **First ∗9·3 bodies:** stated with the wrong nesting, so `BodyAt` failed. Fixed by giving each body explicitly.
