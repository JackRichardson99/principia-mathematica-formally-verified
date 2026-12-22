# Soundness of the extended ∗9·03 case (CL-052, experimental)

AI-drafted, pending Codex's audit.

| Claim | Lean | Axioms |
|---|---|---|
| `AtStep.univExist` is an equivalence at every environment, over every domain | `Star931X.univExist_iff` | permitted classical set |
| It is also covered by the general step lemma, which in this case uses no witness hypothesis | `TraceSoundness.atstep_iff` (new case) | permitted classical set |
| Typing and scope are preserved | `SectionB.step_ready` (new case) | none |
| Derivations using it stay sound, given the provision | `TraceSoundness.sound_given_steps` | permitted classical set |

## Assumptions

- **Nonemptiness:** none for this case. Excluded middle is used once, on whether the existential holds.
- **Contrast:** the d07 reading of the same source needs the existential type realized, or the universal's type unrealized (#124 `d07_exact`). Over the empty domain it fails (`d07_differs_empty`).
- **What is not licensed:** moving ∃ outside ∀ (`no_interchange`), and an existential on the left (not this case's shape; `bothExist` covers that).

The step is classically valid, but its addition is a formal decision. Codex reviews it.
