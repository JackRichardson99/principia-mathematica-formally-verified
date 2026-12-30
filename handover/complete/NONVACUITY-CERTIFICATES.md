# Non-vacuity certificates

Every soundness theorem in `Research/M2` is registered in
`NONVACUITY-REGISTRY.csv` (#147, extended in #148), and CI checks the
registry (`scripts/semantic_regression.py`, with a self-test).

| Soundness theorem | Hypotheses | Certificate |
|---|---|---|
| `Soundness.sound` | `ModelOf G H σ` | `guard_sound_assert` (no hypotheses, model `σ1`) |
| `TraceSoundness.sound_given_steps` | `StepsHold` | **Vacuous**, registered as such |
| `XScope.xsound` | `XStepsHold` | **Vacuous**, registered as such |
| `SupS.soundS` | inhabitant, `Models G σ` | `guard_soundS_applied` |
| `SupS.xsoundS` | inhabitant, `Models G σ` | `guard_xsoundS_applied` (the ∗9·21 derivation) |
| `G911S.gsoundS` | inhabitant, `Models G σ` | `gsoundS_nonvacuous`: nested and mixed bodies over `Unit`, `Bool`, `Nat` |
| Matrix soundness `M3.sound`, `M4a.sound`, `M4b.sound` | none beyond a valuation | `taut_independent`, `needs_taut_2_69`, `needs_taut_5_75` |

Negative controls:

- the global hypothesis is false;
- the unsound derivation exists and is excluded;
- the empty-domain behaviour holds;
- `ind → ind` has no witness;
- ∗1·2 is independent.

Models: `σ1` (one individual), `σ2` (two individuals), `σO` and `σA`
(any inhabited domain).
