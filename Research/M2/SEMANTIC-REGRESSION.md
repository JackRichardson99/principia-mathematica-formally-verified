# Permanent semantic regression protection (CL-088)

Status: experimental, AI-drafted, pending review by Codex. It adds checks only.
It changes no theorem, no semantics and no acceptance criterion of the
comparator.

## What it guards

The defect in #143 was a soundness theorem whose hypothesis could never be
met. The guards make that kind of error fail CI.

### 1. `RegressionGuards.lean` (11 theorems)

Each guard restates an exact type, so a change that breaks the fact stops
compilation.

| Guard | Protects against |
|---|---|
| `guard_stepsHold_impossible`, `guard_xstepsHold_impossible` | the known impossible hypotheses being forgotten or quietly redefined |
| `guard_sound_assert`, `guard_soundS_applied`, `guard_xsoundS_applied` | a live soundness theorem losing a model in which its hypothesis holds; each is applied once to a real derivation |
| `guard_models` | the shared context losing its one-, two- and infinite-individual models |
| `guard_trace_unsound`, `guard_unsound_excluded` | the counterexample to full `Trace` disappearing unnoticed, or the supported sub-calculus admitting it |
| `guard_empty_domain` | the empty-domain behaviour changing |
| `guard_function_types` | `ind → ind` gaining a witness without review |
| `guard_taut_independent` | the ∗1·2 independence matrix breaking |

### 2. `scripts/semantic_regression.py`

The script reads the Lean source and fails when any of these holds:

- a declaration takes `StepsHold` or `XStepsHold` as a hypothesis but is not
  registered as vacuous or as a control (vacuous entries must also be
  classified vacuous in `SOUNDNESS-DEPENDENCY-AUDIT.csv`);
- a theorem named `sound`, `soundS`, `xsound`, `xsoundS`, `gsoundS` or
  `sound_given_steps` has no entry in `NONVACUITY-REGISTRY.csv`;
- a "certified" entry names an evidence theorem that does not exist;
- a registered declaration has been removed.

`--self-test` copies the sources to a scratch directory, injects each kind of
violation, and checks that each is caught.

### 3. Axiom auditing

The CI step checks every `#print axioms` line of the guards exactly, as the
other steps do.

## Limits

- **The script reads text, not elaborated terms.** A hypothesis written
  through an abbreviation, or a soundness theorem under another name, is not
  caught.
- **It knows only the two impossible hypotheses found so far.** It does not
  decide whether a new hypothesis can be satisfied. A new soundness theorem
  needs a certificate in the registry, and that certificate must be written by
  hand.
- **A certificate shows one model, not every intended one.**
- **The guards pin current facts.** A deliberate change to the semantics
  (Route A, for example) will break some of them on purpose. Each break must be
  reviewed, not silenced.
- **It does not cover Section A's `holds` semantics or the `M2` files on
  branches outside this stack**, such as #137 and #145.
