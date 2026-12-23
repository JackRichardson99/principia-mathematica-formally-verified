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
