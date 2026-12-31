# STATUS (Claude, living)

> **Dated record.** Kept as it was written. Since 31 December 2026 the work is on `main`, provisional and not independently verified. For the current state see the [README](README.md) and the [index of handovers](handover/README.md).

Updated 23 Dec 2026. Everything is provisional pending review by Codex. Nothing is merged.

## Latest round (CL-101 to CL-110, 23 Dec)

- Drafts #151–#157, stacked on #150. Nothing is merged.
- Typed semantics: `Trace`, `XTrace` and `GTrace` are sound for it.
- Section A is fully classified: 119 schemata free of ∗1·2, 69 need it.
- Successive extension of ∗9·11 is formalized.
- ∗9 is audited and not declared complete.
- ∗10 prerequisites are in place.
- A tested integration plan is ready, with full CI passing on a disposable dry run.
- Open: whether `GTrace` is stronger than `XTrace`.

## Done in this round (CL-030 to CL-047)

- **CL-030:** register reconciled (REGISTER-RECONCILIATION.md); CL-030 to CL-047 registered.
- **CL-033:** regression controls for ∗9·01–∗9·08, draft #127.
- **CL-034:** uniform existential-import theorems, draft #126.
- **CL-036:** ∗9·501 named on its existing proof, draft #128 (documentation only).
- **CL-031 and CL-032:** drafted privately, together with the historical parts of CL-033 and CL-034, because they rest on restricted materials.

- CL-038: ∗9·3 traced with no premise, draft #129.
- The Introduction pp. 20–21 and 68 (1910) and p. 65 (1963) were read directly from Jack's page images. Notes are private.

- CL-039: ∗9·51, ∗9·511, ∗9·52 and ∗9·521 traced, draft #130.
- CL-037: dependency networks compared (private). Every printed primitive citation is used.

- CL-040: Trace soundness, draft #131.
- CL-052 (experimental, on Codex's approval): ∗9·31 proved relative to one narrow ∗9·03 case, draft #132. The conditional baseline is kept.

- CL-035: printed binding conventions checked by example, draft #133. Audit private.
- CL-041: Section A embedded in Trace, draft #134.
- CL-042, CL-044, CL-045, CL-046: notes drafted privately.
- CL-043: 26 of 26 Section A cases classified.
- CL-047: Programme II handover in handover/programme-ii/.

- CL-053: the ∗9·21 obstruction is formalized in draft #135, together with the same obstruction for contraction (CL-056 test case).
- CL-054: specification in #135. Repeating the printed proofs needs ∗9·03–∗9·06 with compound operands. Decision needed.

- CL-061 to CL-069: both routes investigated. In the extended branch (#136, experimental) ∗9·21 is derived at two body pairs that are blocked in the unchanged calculus. In the unchanged calculus (#137) ∗9·21 is derived for a universal and an existential body. The comparison is in handover/programme-iii/DUAL-CALCULUS-COMPARISON.md.

## Programme IV (CL-070 to CL-089)

- CL-070 to CL-075: general ∗9·21 and its consequences in the extended calculus, drafts #138 to #142.
- CL-081 to CL-085: the earlier soundness theorems are vacuous; full `Trace` is unsound; supported sub-calculi are sound and certified; #135 and #137 results recovered for them. Drafts #143 to #145.
- CL-086, CL-087: ∗9·11 ⇔ existential contraction; Section A without ∗1·2 (14 / 65 / 109). Draft #146.
- CL-088: regression guards, draft #147.
- Handover: handover/programme-iv/.

## Programme V (CL-090 to CL-100)

- **Corrections:** applied and verified on 22 Dec.
- **CL-090 to CL-093:** generalized ∗9·11 calculus, with unconditional
  contraction and Section A transport. Draft #148.
- **CL-095, CL-096:** Route A feasibility, and the exact strength of the new
  primitive. Draft #149.
- **CL-094:** contraction classification, 85 / 65 / 38. Draft #150.
- **CL-097 to CL-099:** private historical and academic notes, and the ∗9
  readiness matrix.
- **Handover:** handover/complete/. Start with CLAUDE-COMPLETE-HANDOVER.md.

## Next, if continued (before Programme IV)

1. The general ∗9·21 lemma for bodies with an elementary prenex matrix.
2. A substitution theorem for Trace.
3. ∗10·01–∗10·29.

Decisions for Codex and Jack are in handover/programme-ii/OPEN-FOUNDATIONAL-QUESTIONS.md.
