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

**CL-104 update (23 Dec 2026).** The CL-094 counts 85, 65 and 38 above are
kept as the record of that stage. CL-104 settles all 38: four need ∗1·2 and 34
are free, giving **119 free, 69 need ∗1·2, 0 undetermined**, every one
checked by Lean. See "CL-104: the remaining 38" at the end.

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

## CL-104: the remaining 38

All results are relative to `DerivesC`: ∗1·3, ∗1·4, the first-edition ∗1·5
and ∗1·6 as schemata, with ∗1·11 (detachment), over the elementary formulas of
`Solution.lean`. ∗1·2 is the only primitive removed.

### Four need ∗1·2 (machine-checked)

| Schema | Certificate | Derivable with ∗1·2 |
|---|---|---|
| ∗4·86 | `Principia.NoTaut.M6.N1.needs_taut_4_86` | `M6.N1.derivable_4_86` |
| ∗5·15 | `M6.N2.needs_taut_5_15` | `M6.N2.derivable_5_15` |
| ∗5·35 | `M6.N3.needs_taut_5_35` | `M6.N3.derivable_5_35` |
| ∗5·501 | `M6.N4.needs_taut_5_501` | `M6.N4.derivable_5_501` |

Each certificate is a six-valued matrix (designated value 0). It validates
∗1·3–∗1·6, preserves ∗1·11, and refutes the schema at the given valuation.
Lean checks every case by `decide` (`ContractionMatrix6.lean`). The matrices
were found by `matrix_sat.py 6`. No matrix with five values or fewer refutes
any of the four, so five values was too few, not the method.

### How the four were picked

`DerivesC` is sound for classical affine multiplicative linear logic, in
which `∨` is read as par and `¬` as linear negation: each of ∗1·3–∗1·6 has a
cut-free affine proof, and ∗1·11 is cut. `scripts/contraction/affine_mll_search.py`
decides cut-free affine provability. As a check on the script, it agrees
with every Lean-checked classification: all 84 testable free schemata are
provable and all 64 testable needs-∗1·2 schemata are not. Three entries
were not tested: ∗4·87 and ∗5·53, which use the ∗4·34 abbreviation the script
does not expand, and the rule ∗3·03. Of the 38, it finds no proof
for exactly the four above, and a proof for the other 34.

The search is untrusted, and the soundness argument relies on cut
elimination for affine MLL, which is a standard result but is not
machine-checked here. That is why the four are classified only by their
Lean-checked matrices.

### The other 34 are free of ∗1·2 (machine-checked)

∗2·85, ∗2·86, ∗3·47, ∗3·48, ∗4·11, ∗4·12, ∗4·14, ∗4·15, ∗4·22, ∗4·32, ∗4·36,
∗4·37, ∗4·38, ∗4·39, ∗4·52, ∗4·53, ∗4·54, ∗4·55, ∗4·56, ∗4·57, ∗4·61, ∗4·65,
∗4·73, ∗4·74, ∗4·84, ∗4·85, ∗5·1, ∗5·17, ∗5·21, ∗5·22, ∗5·5, ∗5·54, ∗5·55
and ∗5·6.

- `AffineSequent.lean` defines `ASeq`, a one-sided cut-free affine sequent
  calculus over the elementary formulas, and proves `ASeq.sound`: every `ASeq`
  proof of a sequent gives a `DerivesC` derivation of its disjunction. The
  proof uses only ∗1·3–∗1·6, ∗1·11 and theorems already checked as free
  (∗2·04, ∗2·05, ∗2·08, ∗2·12, ∗2·16, ∗2·21, ∗2·31, ∗2·32, ∗3·2).
- `AffineFree.lean` gives an `ASeq` proof of each of the 34, generated by
  `scripts/contraction/emit_aseq.py` and checked by Lean, as
  `Principia.NoTaut.Affine.free_…`.

The direction that matters for these 34 (affine proof ⇒ derivation without
∗1·2) is fully machine-checked. No cut elimination is used. Cut elimination
is used only in the reasoning that picked the four above, and those four rest
on their matrices.

## Final classification after CL-104

| Class | CL-094 | CL-104 |
|---|---|---|
| Free of ∗1·2 | 85 | 119 |
| Needs ∗1·2 | 65 | 69 |
| Undetermined | 38 | 0 |
| The rule ∗3·03 | free | free |

The first three rows count the 188 proposition schemata; the rule ∗3·03 is counted separately (CL-129). Over all 189 entries that makes 120 without ∗1·2 (119 schemata and the rule) and 69 needing it. See `CONTRACTION-PACKAGE.md`.
