# GTrace and XTrace after CL-161 to CL-172 (CL-171)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
No new separation or equivalence result. Equivalence is not inferred from the
absence of a separating formula. Updates `handover/cl-160/CALCULUS-COMPARISON.md`.

## What stands

- `GTrace` derives exactly `XTrace` plus existential contraction at admissible
  bodies (`Cons911.gtrace_iff_xc`, CL-096); nothing new at elementary bodies
  (`plain_conservative`).
- Decision 7: `GTrace` is the provisional working calculus for ∗10, `GTraceS`
  for semantic claims in its fragment; `Trace` and `XTrace` stay as comparison
  systems.

## Do generalized substitution and witness freshening eliminate generalized ∗9·11?

No, and the reason is now sharper.

1. **Elementary substitution keeps bodies elementary.** `PredSubst.plain_sb`:
   every image of an admissible substitution is an elementary term, so an
   elementary body stays elementary. No substitution instance of an elementary
   ∗9·11 instance is ∗9·11 at a quantified body, which is what `g911` adds.
2. **Freshening moves only generalized names.** `wfreshen` and `TraceI.freshen`
   (CL-167) rename generalized names away from a bound; they do not change any
   formula at which ∗9·11 is applied. The ∗9·11 witnesses are the obstruction
   that remains (`wsubst_fresh` keeps the witness condition).
3. **Formula substitution would be circular.** Putting a quantified formula for
   a predicate name in an elementary ∗9·11 instance gives ∗9·11 at a quantified
   body. A theorem that this substitution preserves derivability in `XTrace`
   would therefore already contain `g911`; using it to eliminate `g911` assumes
   what is to be shown. This is recorded as a check, not a result.
4. **∗10·14 does not need g911.** The ∗10 pilot (CL-172, #181) derives ∗10·14
   in `XTrace`, because ∗3·2 and ∗3·47 are free of ∗1·2. So the first derived
   ∗10 entry gives no evidence either way about strictness.

## Approaches examined, none carried to a result

| Approach | Status |
| --- | --- |
| Rule elimination (derive g911 in `XTrace`) | blocked at Wa ∨ Wb ⊃ (∃x)Wx at a quantified W |
| Substitution into elementary ∗9·11 | only elementary images are admissible; quantified images are circular (item 3) |
| Witness freshening | changes generalized names only (item 2) |
| Separating interpretation | none; contraction is valid in every standard interpretation |
| Structural invariants | none found that `XTrace` keeps and `GTrace` breaks |

The question stays open (`OPEN-MATHEMATICAL-QUESTIONS.md`, item 5).
