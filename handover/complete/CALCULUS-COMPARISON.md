# The calculi (as of #150)

| Calculus | Status | Sound under `evalF`? | Section A at quantified instances | ∗9·21 |
|---|---|---|---|---|
| Section A `Derives` | Original, authoritative baseline | Classical semantics: `sound` (Solution.lean) | — | — |
| `Trace` | Original | **No** (`trace_unsound`, #144; every domain, #149) | Through Section A embedding (#134) at elementary instances | At elementary bodies (`Scope921.traced`) and for a universal and an existential body (#137) |
| `TraceS` | Restricted sound sub-calculus | **Yes**, given one individual (#144) | Not established | Not established in general |
| `XTrace` (#136) | Experimental | **No** (contains `Trace`) | Relative to ∗9·11 (#142); unconditionally without ∗1·2 (`transportC`, #146) | General, under four side conditions (#138) |
| `XTraceS` | Restricted sound | **Yes** (#144) | Not established | At the #135 bodies (`pm921_exampleS`) |
| `RTrace` (#139) | Experimental, restricted extension | Not established | Not established | At the #135 bodies, and when ψ is elementary |
| `GTrace` (#148) | Experimental, ∗9·11 at every admissible body | **No** (contains `Trace`) | **Unconditional** (`transportG`) | As `XTrace` |
| `GTraceS` (#148) | Restricted sound | **Yes** (#148) | Not established | As `XTraceS` |
| `XCTrace` (#149) | `XTrace` plus existential contraction | Not established | — | — |

## Relations proved

- **Inclusions.**
  - `TraceS ⊆ Trace ⊆ XTrace ⊆ GTrace`.
  - `TraceS ⊆ XTraceS ⊆ GTraceS ⊆ GTrace`.
  - `XTraceS ⊆ XTrace`.
- **Equivalences.**
  - `GTrace` = `XCTrace` (`gtrace_iff_xc`).
  - ∗9·11 at a body ⇔ ∗1·2 at its existential (#146).
- **Fragment conservativity.** Elementary ∗9·11 adds nothing to `XTrace`.
- **Open.** Whether `XTrace` is conservative over `Trace`, whether `GTrace` is
  strictly stronger than `XTrace`, and soundness of any unrestricted calculus
  under a repaired (typed) semantics.


## Update for CL-102 to CL-105 (23 Dec)

| Calculus | `evalF` (original interpretation) | Typed interpretation (CL-102) |
|---|---|---|
| `Trace` | unsound (`trace_unsound`) | sound over any inhabited domain (`tsound`) |
| `TraceS`, `XTraceS`, `GTraceS` | sound | sound (they embed in the unrestricted calculi) |
| `XTrace` | not claimed | sound (`txsound`) |
| `GTrace` | not claimed; `GTraceS` soundness is not attributed to it | sound (`tgsound`) |

The two interpretations are different. Neither result implies the other.
`GTraceL n` (CL-105) sits between `XTrace` (= level 0) and `GTrace` (= the
union of the levels). Whether `GTrace` is stronger than `XTrace` is open
(CL-103).
