# ∗10 progress (CL-172)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Experimental branch (`research/generalized-logic`). Decision 7 makes `GTrace`
the provisional working calculus for ∗10, with `GTraceS` for semantic claims
in its fragment; `Trace` and `XTrace` stay as comparison systems. Nothing here
assumes unrestricted soundness or conservativity.

**Update, 23 December 2026 (CC-006 to CC-008).** Every proposition of ∗10 is now
derived: see `handover/cc-012/STAR-10-LEDGER.csv`. The table and the
requirements below are the CL-172 record. Requirement 1 was mistaken about
∗10·5 (correction in place); requirement 2 is settled negatively by
`TermSpec.lean`: ∗10·1 at a compound term is not derivable.

| Entry | Status | Calculus | Lean |
| --- | --- | --- | --- |
| ∗10·1 | derived at every admissible body | `XTrace` | `Star10.pm101_general` (CL-107) |
| ∗10·11 | the generalization rule | all | `generalize` |
| ∗10·12 | derived at every admissible pair | `XTrace` | `Star10.pm1012_general` (CL-107) |
| ∗10·14 | **derived (new, CL-172)** at every admissible pair of bodies | `XTrace`, so `GTrace` | `Star10P.pm1014`, `pm1014_in_G` |
| ∗10·24 | derived at every body | `Trace` | `Star10A.pm1024` (CL-122) |
| ∗10·25 | derived, given one individual name | `XTrace` | `Star10A.pm1025` (CL-122) |
| ∗10·27 | derived (as ∗9·21) | `XTrace` | `Star10.pm1027_general` (CL-107) |

The readings of ∗10·14, ∗10·24 and ∗10·25 are the standard ones and have not
been checked against the 1910 page images.

## ∗10·14

PM: `⊢ :. (x).φx : (x).ψx : ⊃ : φy . ψy`, by ∗10·1 twice and ∗3·47. The Lean
route follows it: ∗10·1 at φ and ψ, the two lines joined by ∗3·2 (the
implicit ∗3·03), then ∗3·47. ∗3·2 and ∗3·47 are both derivable without ∗1·2
(CL-104), so `Star10.liftC` puts them in `XTrace` and no generalized ∗9·11 is
used. Dependencies on ∗9: ∗9·1 and the extended ∗9·05 step (inside ∗10·1).

## Exact requirements before going further

1. **Orders (∗10·5 onwards and the typical ambiguity of ∗10·13).** `Good`
   admits existential binders only at the individual type
   (`Star10.good_excludes_function_binders`), so neither the generalized
   primitives nor `liftA` reach a formula that quantifies over a function.
   Going on needs a decision on how ramified orders are represented: either
   typed binders over function types with their own ∗9·1 and ∗9·11 (a new
   primitive), or a separate order index on names. This is a foundational
   choice for Codex and Jack, and nothing here makes it.

   **Correction, 23 December 2026 (CC-001).** The claim above that ∗10·5 needs
   quantification over functions, or orders, is wrong. The printed ∗10·5
   (1910, p. 155) is `(∃x).φx.ψx .⊃: (∃x).φx : (∃x).ψx`: its only apparent
   variable is x. No numbered proposition of ∗10 or ∗11 binds a function; the
   first to do so is ∗12·1 (p. 174). The earlier wording is kept as the
   record. See `handover/cc-012/HISTORICAL-PREMISE-CORRECTIONS.md`. The
   typical ambiguity of ∗10·13 is a separate question: see
   `ACTUAL-TYPE-BOUNDARIES.md`.

2. **Term witnesses.** ∗10·1 instantiates at names only. The ∗10 entries that
   instantiate at a compound term need a term form of ∗10·1, which `Trace`
   does not have (`SubstLevels.witness_obstruction`).
3. **Semantics.** `pm1014_in_G` is in `GTrace`, where the typed semantics
   (`tgsound`, CL-120) applies to every derivation; a separate `GTraceS`
   derivation of ∗10·14 is not given.
