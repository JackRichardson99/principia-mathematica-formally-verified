# Strength of the calculi: XTrace and GTrace (CL-142)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.

All results named here are on `research/generalized-logic`
(`Research/M2/Conservativity911.lean`, CL-096) unless stated otherwise. CL-142
re-examined them; it adds no new Lean result, and it records why.

## What is proved

- Inclusions: `TraceS ⊆ Trace ⊆ XTrace ⊆ GTrace` and
  `TraceS ⊆ XTraceS ⊆ GTraceS ⊆ GTrace`, `XTraceS ⊆ XTrace`
  (`A_sub_C`, `C_sub_E`, `B_sub_A`, `B_sub_D`, `D_sub_C`, `D_sub_GS`, `GS_sub_E`).
- Exact characterization: given a supply of individual names, `GTrace` derives
  exactly what `XTrace` derives once contraction
  `(∃x).Wx ∨ (∃x).Wx . ⊃ . (∃x).Wx` is added at every admissible existential
  (`gtrace_iff_xc`, through the intermediate calculus `XCTrace`).
- Conservativity on the elementary fragment: `GTrace` with `g911` restricted
  to quantifier-free bodies derives nothing beyond `XTrace` (`plain_conservative`),
  because that instance is the original ∗9·11 (`Trace.pm911`).

## What is open

Whether `GTrace` is strictly stronger than `XTrace`. By `gtrace_iff_xc`, this is
exactly whether `XTrace` derives existential contraction at every admissible
body W that contains a quantifier.

Why the obvious route fails: in `XTrace`, the scope steps `ext05` and `ext06`
turn `(∃x).Wx ∨ (∃x).Wx` into `(∃x)(∃y).(Wx ∨ Wy)`. Closing that needs
`Wa ∨ Wb . ⊃ . (∃x).Wx` at a quantified W, which is `g911` itself; `pm911`
gives it only for quantifier-free W. Contraction `pm12` is likewise only for
quantifier-free formulas.

Why semantics cannot settle it as things stand: contraction is valid in every
standard interpretation, and `Trace` is not sound for `evalF` (#143). A
separation would need an invariant that `XTrace` preserves and contraction at
some quantified body breaks. None has been found or is claimed.

## Bearing on CL-137 to CL-139

`RenameGen.Trace.rename_any` is proved for `Trace` only. The same argument
should carry over to `XTrace` and `GTrace` (their extra rules contain no
generalization step of a new kind), but that is not proved, so no coincident-name
result is claimed in those calculi.
