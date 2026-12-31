# The nine remaining dependency proposals (CL-147)

Status: provisional, pending independent review by Codex. 23 December 2026.
Updated for CL-161: Codex and Jack approved the seven confirmed corrections
(Decision 2) and supplied the printed reading of ∗3·22 (Decision 3); ∗5·54 keeps
∗2·03 provisionally (Decision 4).
**Since 31 December 2026 the approved corrections are in the ledger here** (through #180).
When this was written, the ledger was not changed on this branch and they were
applied on the separate branch `research/cl-147-proposed-ledger-corrections`
(draft PR #174; on this generalized branch, its counterpart), with the PM-MATS values kept.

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
| ∗3·22 | CONFIRMED-CORRECTION | ∗2·17 | whole step fixed by the printed (1) and the theorem (see below); disjointness, and `step322_17_args` fixes the arguments |
| ∗5·54 | ALTERNATIVE-PROOF-ROUTE | ∗2·16 in the Lean route; ∗2·03 also possible | ≡ is a product and so a negation; ∗2·03 applies to the Lean premise directly, and a complete route with ∗2·03 exists (see below). ∗2·03 is kept provisionally |

No entry is METADATA-ONLY or UNRESOLVED. Eight entries are now
CONFIRMED-CORRECTION.

## ∗3·22 (CL-161, Decision 3)

Spook examined the printed demonstration in the 1910 edition (pp. 116–117,
Wikisource pages 138 and 139 of vol. I) and the 1963 reprint (p. 111, PDF
p. 156). Both show ∗3·13 with the arguments exchanged, Perm, ∗3·14, the line
marker (1) and Transp, and the printed note gives (1) as ∼(q.p).⊃.∼(p.q).
This session could not open the Wikisource pages (the host is not reachable
from the cloud workspace), so the reading is Spook's, as Jack reported it, and
was not re-checked here. An earlier private transcription did not record
Transp at this step; that is why CL-147 left the entry ambiguous.

With (1) printed, the Transp step is the formula (1) ⊃ (p.q ⊃ q.p):

- `step322_from_line1` and `step322_is_2_17`: that formula is ∗2·17 at p.q, q.p.
- `step322_not_2_03`, `_2_15`, `_2_16`: it is an instance of no other
  Transp proposition of ∗2, for any arguments.
- `step322_17_args`: any ∗2·17 instance equal to it has arguments p.q and q.p.
- `line322_derived`: (1) follows from ∗3·13 at q, p, Perm and ∗3·14.
- `pm322_printed_route`: ∗3·22 by (1) and ∗2·17.

The other propositions PM names Transp (∗3·37, ∗4·1, ∗4·11) come after ∗3·22.
So ∗2·17 is uniquely established, and the corrected entry replaces ∗2·03 by
∗2·17, keeping the PM-MATS value. The chaining of the three citations into
(1) is Syll, which `deps_pm` does not list for ∗3·22; that is recorded here and
not changed.

## ∗5·54 (CL-161, Decision 4)

The bracket on p. 130 cites ∗4·44, ∗4·73, ∗5·1 and Transp with no
intermediate lines. Write M = p.q, A = (M ≡ p). By ∗4·01 and ∗3·01, A is ∼X,
where X = ∼(M ⊃ p) ∨ ∼(p ⊃ M), and ∗5·54, A ∨ (M ≡ q), is by ∗1·01 the
formula X ⊃ (M ≡ q) (`pm554_is_imp`).

- The first contraposition, from q ⊃ A, is ∗2·16 exactly, giving ∼A ⊃ ∼q
  (`step554a_by_2_16`). It is also ∗2·03 exactly, at q and X, giving X ⊃ ∼q
  (`step554a_by_2_03`). The two differ by a double negation
  (`step554a_conclusions_differ`).
- With ∗2·03 the route ends at X ⊃ (M ≡ q), which is ∗5·54 itself, and needs
  no ∗2·54 (`route554_by_2_03`). With ∗2·16 it needs ∗2·54, as the Lean proof
  `PM_5_54` does.
- The second contraposition, from M ⊃ q to ∼q ⊃ ∼M, is ∗2·16 in both routes;
  ∗2·03 cannot take the premise M ⊃ q unless q is a negation
  (`step554b_not_2_03`).

So the expansion of equivalence does account for ∗2·03 at the first
contraposition, and the ∗2·03 route fits the bracket's omission of ∗2·54
better than the ∗2·16 route. But neither route matches the bracket: both need a
second Transp (∗2·16) and use ∗3·22, ∗1·3, ∗4·21 and ∗4·11, which it does not
cite, and the bracket fixes no intermediate line. The ledger keeps ∗2·03, as
Decision 4 directs.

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

## Related records (CL-161, Decision 8)

`DEPENDENCY-REGISTER.md` on #159 is the canonical consolidated reference once
#159 and the research branches meet; when they do, its rows for these nine
entries should cite this file and `STAR-3-37-DEPENDENCIES.md` as the detailed
records. Until then this file is the record for the nine entries.

## Commands

```
lake env lean Research/SectionA/DependencyProposals.lean
python3 scripts/dependency_layers.py 3.13 3.22 3.4 3.45 3.33 3.41 3.42 5.14 5.54
python3 -m unittest Tests.test_dependency_investigation
```
