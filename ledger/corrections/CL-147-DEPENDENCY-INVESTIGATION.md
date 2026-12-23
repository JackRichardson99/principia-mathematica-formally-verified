# The nine remaining dependency proposals (CL-147)

Status: provisional, pending independent review by Codex. 23 December 2026.
**The ledger is not changed on this branch.** The corrections classified as
confirmed are prepared, unapplied to the research branch, on the separate
branch `research/cl-147-proposed-ledger-corrections`.

Each of the nine entries cites a family by name ("Transp": ∗2·03, ∗2·15,
∗2·16, ∗2·17; "Syll": ∗2·05, ∗2·06), and PM-MATS, and so `deps_pm`, reads the
name as ∗2·03 or ∗2·05. `CL-147-DEPENDENCY-INVESTIGATION.csv` has one row per
entry with the requested fields: the printed citation as the chapter reports
record it, the 1910 page, the PM-MATS annotation, the direct Lean
dependencies, whether the PM-MATS member is still a transitive dependency, the
step, its substitution instance, the Lean evidence, the alternatives and the
classification. Lean: `Research/SectionA/DependencyProposals.lean`.

| Entry | Classification | Member | How it is settled |
| --- | --- | --- | --- |
| ∗3·13 | CONFIRMED-CORRECTION | ∗2·15 | whole step fixed (∗3·11 to ∗3·13); disjointness |
| ∗3·4 | CONFIRMED-CORRECTION | ∗2·15 | whole step fixed (∗2·51 to ∗3·4); disjointness |
| ∗3·45 | CONFIRMED-CORRECTION | ∗2·16 | premise of the form (x⊃∼r) ⊃ (y⊃∼r) admits only ∗2·16, for any x, y, r |
| ∗5·14 | CONFIRMED-CORRECTION | ∗2·16 | premise Simp, q ⊃ (p⊃q), admits only ∗2·16 at the printed variables |
| ∗3·33 | CONFIRMED-CORRECTION | ∗2·06 | the product order p⊃q . q⊃r needs ∗2·06; not a ∗2·05 instance at the variables |
| ∗3·41 | CONFIRMED-CORRECTION | ∗2·06 | whole step fixed (∗3·26 to ∗3·41); never a ∗2·05 instance |
| ∗3·42 | CONFIRMED-CORRECTION | ∗2·06 | whole step fixed (∗3·27 to ∗3·42); never a ∗2·05 instance |
| ∗3·22 | HISTORICALLY-AMBIGUOUS | ∗2·17 if Transp is cited | the formal step is ∗2·17 and no other member, but whether the printed proof cites Transp at that step needs a page reading |
| ∗5·54 | ALTERNATIVE-PROOF-ROUTE | ∗2·16 in the Lean route; ∗2·03 also possible | ≡ is a product and so a negation; ∗2·03 applies to the Lean premise directly (`prem554_by_2_03`), and the Lean route differs from the printed one elsewhere too |

No entry is METADATA-ONLY or UNRESOLVED.

Qualifications, recorded and not hidden:

- The printed citations are taken from the chapter reports' facsimile review
  (CHAPTER-3.md, CHAPTER-5.md). The page images were not re-read in this session.
- ∗3·45's premise is the reconstructed Syll line; the result holds for any
  premise of that shape. Its Syll (∗2·05 in PM-MATS, ∗2·06 in Lean) is a
  further question and is not proposed.
- ∗5·14 is settled at the printed variables. If q were a negation, ∗2·15 would
  also take the premise.
- "Not an instance" means not an instance as a `Formula` term with the
  definitions unfolded. PM could reach the same line by two steps with a
  double negation; that is a different proof, not a reading of one citation.
- In every case PM-MATS's member remains a transitive dependency, except where
  the table says otherwise; the correction concerns the direct citation only.

## Commands

```
lake env lean Research/SectionA/DependencyProposals.lean
python3 scripts/dependency_layers.py 3.13 3.22 3.4 3.45 3.33 3.41 3.42 5.14 5.54
python3 -m unittest Tests.test_dependency_investigation
```
