# Section A and ∗1·2: classification (CL-094)

Status: experimental, AI-drafted, pending review by Codex. The original
calculus is imported and not changed. `CONTRACTION-CLASSIFICATION.csv` lists
all 188 schemata and the rule ∗3·03, each with its Lean evidence.

| Class | Count | Evidence |
|---|---|---|
| Free of ∗1·2 | 85 | A derivation in `DerivesC` (no ∗1·2), checked by Lean |
| Needs ∗1·2 | 65 | A finite matrix that validates ∗1·3–∗1·6 and ∗1·11 and refutes the schema, checked by Lean |
| Undetermined | 38 | Neither |
| The rule ∗3·03 | 1 | Free of ∗1·2 (`Lift.D_PM_3_03`) |

This updates CL-087 (#146), which had 14, 65 and 109.

## How the 71 new contraction-free schemata were found

1. **First search: 26.** A condensed-detachment search from ∗1·3–∗1·6
   (`ContractionClassification.lean`).
2. **First lifting: 30.** The printed proofs whose citations had become free
   of ∗1·2, copied into `DerivesC` (`ContractionLift.lean`). The helper
   rules Syll and the ∗3·03 form of equivalence are copied too.
3. **Second search: 11.** The same search started from the 69 known schemata
   (`ContractionSearch2.lean`).
4. **Second lifting: 5** (`ContractionLift2.lean`).

Lean checks every derivation. Every one is axiom-free. The search is not
trusted: it only proposes proofs.

## Negative routes

- **Matrices.** No matrix with 3, 4 or 5 values separates any of the 38. The
  3-valued search is exhaustive. The 4- and 5-valued searches are complete SAT
  searches for each schema. This does not show that the 38 are derivable
  without ∗1·2.
- **Algebraic characterization.** None is established. The contraction-free
  fragment is not captured by any matrix of 5 values or fewer for these 38.
  Larger matrices, or non-matrix semantics such as relevance or affine
  models, are the next candidates.

## Relationships used

- **Inheritance.** A schema whose printed proof cites only contraction-free
  schemata is itself contraction-free (the two liftings).
- **Refutations.** A schema refuted by a matrix stays refuted whatever else
  holds.
- **Consistency.** No schema was found in both classes. That would have been a
  contradiction in Lean.

## The 38 undetermined schemata

∗2·85, ∗2·86, ∗3·47, ∗3·48, ∗4·11, ∗4·12, ∗4·14, ∗4·15, ∗4·22, ∗4·32, ∗4·36, ∗4·37, ∗4·38, ∗4·39, ∗4·52, ∗4·53, ∗4·54, ∗4·55, ∗4·56, ∗4·57, ∗4·61, ∗4·65, ∗4·73, ∗4·74, ∗4·84, ∗4·85, ∗4·86, ∗5·1, ∗5·15, ∗5·17, ∗5·21, ∗5·22, ∗5·35, ∗5·5, ∗5·501, ∗5·54, ∗5·55, ∗5·6.

Each is open in both directions. Their printed proofs use ∗1·2, but that does
not show they need it.
