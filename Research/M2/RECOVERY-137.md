# Recovery of the #137 results (CL-085)

Status: AI-drafted, pending review by Codex.

`uu_instance_not_derivable` and `eu_instance_not_derivable` (#137) assumed
`StepsHold ctxO Nat`, which is false (#143). So they are vacuous. Both are left
unchanged.

`Recover137.lean` repeats, verbatim, the supported sub-calculus `TraceS` and
its soundness theorem `soundS` from #144. They are repeated because this
branch is stacked on #137, not on #144. It then proves:

| Recovered | Formula | Countermodel (a model of `ctxO`, `σO_models`) |
|---|---|---|
| `uu_instance_not_derivableS` | `MUI s₁ s₂ s₃ s₄`, `s₂ ≠ 12` | `uu_instance_invalid` |
| `eu_instance_not_derivableS` | `MEI s₁ s₂ s₃ s₄`, `s₂ ≠ 11` | `eu_instance_invalid` |

Each states non-derivability in `TraceS` only. Non-derivability in the full
`Trace` is not recovered, because `Trace` is unsound under the existing
interpretation (`trace_unsound`, #144).

## CL-132 (23 Dec 2026): the copy retired in the integrated rehearsal

Codex decided on 23 December that #144's `SupS.TraceS` and `SupS.soundS` are the canonical supported calculus. In the integrated rehearsal (`integration/cl-134-final-b-generalized`), `Recover137.lean` no longer repeats them: its two results are stated over `SupS.TraceS` with #145's names and hypotheses, and `Recover137Unified.lean` (#160), whose subject was the two copies, is removed there. #160's `same_calculus`, `preserved_uu` and `preserved_eu` (CI green at `76a046d`) are the evidence that nothing is lost. The quantified chain (#145, #168) keeps its copy, because it cannot import #144.
