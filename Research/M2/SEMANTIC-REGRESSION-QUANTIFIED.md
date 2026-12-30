# #147's semantic regression safeguards on the quantified chain (CL-131)

Status: experimental, AI-drafted, pending review by Codex. 23 December 2026.

Codex decided on 23 December that #147's safeguards should also protect the quantified research chain. #147 sits on the experimental chain (#146, #144, #143), and its `RegressionGuards.lean` imports the extended and generalized modules. This branch, stacked on #145 (the quantified chain's tip), brings over every safeguard whose subject exists on the quantified chain, from the quantified modules only.

## What is ported

| #147 safeguard | Here | Notes |
| --- | --- | --- |
| `scripts/semantic_regression.py` | Same script, from its latest version (#164: names `t?[gx]?sound…`) | It now accepts either guard file name, so one script serves both chains. The self-test is unchanged in what it injects. |
| `NONVACUITY-REGISTRY.csv` | The four rows whose declarations exist here | `Soundness.sound` (certified), `TraceSoundness.sound_given_steps` (vacuous), the new `QDefect.sound_given_steps_vacuous` (control) and #145's `Recover137.soundS` (certified) |
| `SOUNDNESS-DEPENDENCY-AUDIT.csv` (from #143) | The 18 rows about modules of the quantified rehearsal, unchanged | Rows about the extended and generalized modules and about documents outside `Research/M2` are left out |
| `guard_stepsHold_impossible` | `QGuards.guard_stepsHold_impossible` | Needs the vacuity theorem, which #143 proves in a module that imports #136. `StepsHoldDefect.lean` proves the `StepsHold` half from the quantified modules, by #143's argument. |
| `guard_sound_assert` | `QGuards.guard_sound_assert` | Witnessed over `Nat` with `σO` (#135) instead of #144's `σ1` |
| `guard_soundS_applied` (#144's `SupS`) | `QGuards.guard_recover_soundS_applied` (#145's copy of the same calculus) | Applied to the derivation of Z ∨ ∼Z by ∗2·1 in the model `σO` |
| — | `QGuards.guard_ctxO_hypothesis_false` | The hypothesis that #135 and #137 assumed is false |
| — | `QGuards.guard_steps_can_fail` | #131's own control, restated |

Not ported, because their subjects are not on this chain: `guard_xstepsHold_impossible`, `guard_xsoundS_applied`, `guard_models` (uses #144's σ1, σ2), `guard_trace_unsound` and `guard_unsound_excluded` (#144's counterexample), `guard_empty_domain` and `guard_function_types` (#144's certificates), `guard_taut_independent` (the contraction modules). They remain in force on #147 and in the integrated rehearsal.

## What the check covers here

`python3 scripts/semantic_regression.py --self-test` scans 376 declarations under `Research/M2`. It passes, and its self-test catches an injected `StepsHold` hypothesis, an unregistered soundness theorem and a missing certificate. Every declaration on this branch that takes `StepsHold` is either registered or classified vacuous in the audit: `sound_given_steps`, `Obs.instance_not_derivable`, `Obs.contraction_instance_not_derivable`, `Restricted.uu_instance_not_derivable` and `Restricted.eu_instance_not_derivable`. The audit also carries the rows for #134 (`Conservativity`) and #116, which are on sibling branches of the quantified chain, so the integrated quantified rehearsal is covered too.

## In the integrated branches

- In the quantified rehearsal, this branch merges with the other quantified PRs. Its registry and audit are the files there.
- In the experimental (integrated) rehearsal, #147's registry is a superset of these four rows except the `QDefect` row, which is added. `SoundnessDefect.stepsHold_iff` can be obtained from `QDefect.stepsHold_iff`, so the argument is proved once (CL-132).

## Commands

```
lake build Solution
for m in Binding SectionB Soundness ExpandsSemantics ExistentialImport TraceSoundness Obstruction921 Restricted921 Recover137 StepsHoldDefect; do
  lake env lean -o .lake/build/lib/lean/Research/M2/$m.olean Research/M2/$m.lean
done
lake env lean Research/M2/QuantifiedRegressionGuards.lean
python3 scripts/semantic_regression.py --self-test
```
