# The calculi, as of CL-125 (23 December 2026)

Provisional, pending review by Codex. This updates `handover/complete/CALCULUS-COMPARISON.md` (as of #150).

| Calculus | What it is | Sound for `evalF` | Sound in typed models | Renaming of names | Section A at quantified formulas |
| --- | --- | --- | --- | --- | --- |
| `Derives` (Section A) | the original calculus, authoritative | classical truth | — | substitution admissible (`instantiate`) | — |
| `DerivesC` | Section A without ∗1·2 | classical truth, through `Derives` | — | substitution admissible (`DerivesC.instantiate`, CL-116) | — |
| `Trace` | the original ∗9 calculus | no (`trace_unsound`) | yes (`tsound`) | **yes** (`Trace.rename`, CL-118) | elementary instances only |
| `TraceS` | restricted, sound | yes (`soundS`; the copy in #145 is the same calculus, `same_calculus`, CL-113) | yes, as part of `Trace` | not proved | not established |
| `XTrace` | extended ∗9·03 to ∗9·06 | no | yes (`txsound`) | only for its `Trace` part | the 119 ∗1·2-free schemata (`transportC`, `liftC`) |
| `XTraceS` | restricted, sound | yes (`xsoundS`) | yes | not proved | not established |
| `GTrace` | ∗9·11 at every admissible body | no | yes (`tgsound`) | only for its `Trace` part | all of Section A (`liftA`) |
| `GTraceS` | restricted, sound | yes (`gsoundS`) | yes | not proved | not established |
| `GTraceL n` | `GTrace` with ∗9·11 up to level n | no | yes, inside `GTrace` | not proved | — |
| `GTraceP` | ∗9·11 at elementary bodies | no | yes, inside `XTrace` | not proved | — |
| `XCTrace` | `XTrace` plus existential contraction | no | yes, equal to `GTrace` | not proved | — |

## Relations

- **Inclusions:**
  - `TraceS ⊆ Trace ⊆ XTrace ⊆ GTrace`
  - `XTraceS ⊆ XTrace`
  - `GTraceS ⊆ GTrace`
  - `GTraceP ⊆ XTrace`
  - `GTraceL n ⊆ GTrace`
- **Equalities:**
  - `GTrace = XCTrace` (`gtrace_iff_xc`)
  - `GTrace = ⋃ₙ GTraceL n` (`uniform_iff_some_level`)
  - #145's `TraceS` = #144's `TraceS` (`same_calculus`)
- **Conservativity:** at depth 0, `GTrace` adds nothing to `XTrace` (`plain_conservative`, `level0_conservative`).
- **Open:** whether `XTrace` derives CR, that is, whether `GTrace` is conservative over `XTrace` at depth 1 (CL-119). Whether `XTrace` is conservative over `Trace` is also open.

## Where each calculus is proposed to live (Decision 4)

- `main`: Section A, `Derives`, infrastructure.
- `research/quantified-logic`: `Trace`, `TraceS` (as #145's copy, which needs no experimental module), and the renaming theorem.
- `research/generalized-logic`: everything else.

Finding: #144's `SupportedSoundness.lean` imports the experimental modules (`ExtendedScope`, `GeneralizedPrimitives`, `SectionATransport` and others), while #145's identical `TraceS` needs none of them. The supported calculus can therefore live in the quantified branch through #145's file. #144 can be retired there.
