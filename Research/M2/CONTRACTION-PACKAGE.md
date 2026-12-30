# The deductive role of ∗1·2 in Section A: a self-contained classification (CL-116)

23 December 2026 · Claude (AI-assisted) · experimental, pending independent review by Codex. Not a publication.

## Result

Two denominators are kept apart throughout (CL-129). Section A's 189 theorem entries are 188 proposition schemata and one rule, ∗3·03. The classification is of schemata; the rule is settled separately.

**The 188 proposition schemata** (∗2 to ∗5 of Vol. I, as listed in `ledger/ledger-m1.csv`), relative to the calculus without ∗1·2 (Taut, `p ∨ p .⊃. p`):

| Class | Schemata | Evidence in Lean |
| --- | --- | --- |
| Derivable without ∗1·2 | 119 | a derivation in `DerivesC` |
| Not derivable without ∗1·2 | 69 | a finite matrix that validates every primitive of `DerivesC` and refutes the schema |
| Undetermined | 0 | |
| Total | 188 | |

**The rule ∗3·03** (p. 116: from ⊢ p and ⊢ q, infer ⊢ p.q) is not a schema, so it is not one of the 188. It is shown separately to hold without ∗1·2: `Principia.NoTaut.Package.free_3_03` proves `∀ p q, DerivesC p → DerivesC q → DerivesC (p.q)`, that is, `DerivesC` is closed under the rule. This is a derived rule, built from the printed demonstration by `Lift.D_PM_3_03`, and uses no axiom. A matrix cannot refute a rule in the same way, so "needs ∗1·2" has no counterpart for it.

**All 189 entries together**, where a count of this kind is wanted:

| Class | Entries |
| --- | --- |
| Without ∗1·2 | 120 (119 schemata and the rule ∗3·03) |
| Needs ∗1·2 | 69 (all schemata) |
| Undetermined | 0 |

Every row is restated in `Research/M2/ContractionPackage.lean` against the entry's own Lean statement and checked by Lean. The per-entry record is `Research/M2/CONTRACTION-COMPLETE-CLASSIFICATION.csv`; its `entry_type` column is `schema` for the 188 and `rule` for ∗3·03.

## Exact deductive basis

`Principia.NoTaut.DerivesC` (`Research/M2/ContractionFree.lean`) has exactly these rules, over formulas built from variables with `neg` and `disj`, where ⊃, `.` and ≡ are the definitions ∗1·01, ∗3·01 and ∗4·01 of `Solution.lean`:

- ∗1·3 Add: `q ⊃ p ∨ q`
- ∗1·4 Perm: `p ∨ q ⊃ q ∨ p`
- ∗1·5 Assoc: `p ∨ (q ∨ r) ⊃ q ∨ (p ∨ r)`
- ∗1·6 Sum: `(q ⊃ r) ⊃ (p ∨ q ⊃ p ∨ r)`
- modus ponens (∗1·1, ∗1·11)

It is `Derives` with the single constructor `taut` removed (`DerivesC.toDerives` embeds it back). Substitution is admissible (`Package.DerivesC.instantiate`), so a derivation or refutation at distinct variables settles the schema.

This system is narrower than "contraction" in the structural sense. ∗1·2 is the only axiom that duplicates a formula, but the calculus keeps unrestricted modus ponens and the defined connectives of PM. The result says which of PM's own theorems need ∗1·2 in PM's own presentation. It does not classify any other logic, and it says nothing about a sequent calculus with or without a contraction rule except through the embedding used for the 34 affine proofs below.

## How each class is evidenced

| Method | Count | Module |
| --- | --- | --- |
| Printed proof re-checked in `DerivesC` | 48 schemata and the rule ∗3·03 | `ContractionFree`, `ContractionLift`, `ContractionLift2` |
| Condensed-detachment search, first round | 26 | `ContractionClassification` |
| Condensed-detachment search, second round | 11 | `ContractionSearch2` |
| Cut-free affine sequent proof, translated by `ASeq.sound` | 34 | `AffineSequent`, `AffineFree` |
| Three- or four-valued matrix | 65 | `ContractionFree` (M3, M4a, M4b) |
| Six-valued matrix | 4 | `ContractionMatrix6` (N1 to N4) |

The searches only propose proofs; Lean checks each one.

For a refutation, the evidence is: a matrix (truth tables for ∼ and ∨, ⊃ read as ∼a ∨ b), the designated values, a proof that every rule of `DerivesC` preserves designation (`sound`, by `decide` over all values), a refuting assignment, and the value of the schema there, which is not designated. The CSV gives the tables, the assignment and the value for every one of the 69. The generator also recomputes each matrix's validity and each target value in Python, exhaustively, and asserts agreement with Lean's result.

## The matrices

### M3 (3 values, designated {0}; refutes 63)

| a | ∼a | a∨0 | a∨1 | a∨2 |
|---|---|---|---|---|
| 0 | 1 | 0 | 0 | 0 |
| 1 | 0 | 0 | 1 | 2 |
| 2 | 2 | 0 | 2 | 0 |

M3 is Bernays's matrix "Group I" from his 1926 paper (*Math. Z.* 25, 305–320), which he used to show that ∗1·2 is independent of ∗1·3 to ∗1·6: with α, β, γ read as 0, 1, 2, his equations ∼α = β, ∼β = α, ∼γ = γ, α ∨ p = p ∨ α = α, β ∨ p = p ∨ β = p and γ ∨ γ = α give exactly the tables above, with α designated (as read in R. Zach's English translation, 2012, pp. 43–58). So 63 of the 69 refutations use Bernays's own independence matrix; M4a, M4b and N1 to N4 are not his. Found in the CL-130 literature review.

### M4a (4 values, designated {0}; refutes 1)

| a | ∼a | a∨0 | a∨1 | a∨2 | a∨3 |
|---|---|---|---|---|---|
| 0 | 1 | 0 | 0 | 0 | 0 |
| 1 | 0 | 0 | 1 | 2 | 3 |
| 2 | 3 | 0 | 2 | 0 | 0 |
| 3 | 2 | 0 | 3 | 0 | 3 |

### M6.N1 (6 values, designated {0}; refutes 1)

| a | ∼a | a∨0 | a∨1 | a∨2 | a∨3 | a∨4 | a∨5 |
|---|---|---|---|---|---|---|---|
| 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 5 | 0 | 1 | 1 | 3 | 4 | 0 |
| 2 | 0 | 0 | 1 | 2 | 3 | 4 | 5 |
| 3 | 4 | 0 | 3 | 3 | 3 | 0 | 0 |
| 4 | 3 | 0 | 4 | 4 | 0 | 4 | 0 |
| 5 | 1 | 0 | 0 | 5 | 0 | 0 | 0 |

### M6.N2 (6 values, designated {0}; refutes 1)

| a | ∼a | a∨0 | a∨1 | a∨2 | a∨3 | a∨4 | a∨5 |
|---|---|---|---|---|---|---|---|
| 0 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 2 | 0 | 2 | 0 | 2 | 1 | 2 |
| 2 | 1 | 0 | 0 | 0 | 0 | 2 | 0 |
| 3 | 3 | 0 | 2 | 0 | 0 | 3 | 2 |
| 4 | 0 | 0 | 1 | 2 | 3 | 4 | 5 |
| 5 | 5 | 0 | 2 | 0 | 2 | 5 | 0 |

### M6.N3 (6 values, designated {0}; refutes 1)

| a | ∼a | a∨0 | a∨1 | a∨2 | a∨3 | a∨4 | a∨5 |
|---|---|---|---|---|---|---|---|
| 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 4 | 0 | 1 | 1 | 3 | 0 | 5 |
| 2 | 0 | 0 | 1 | 2 | 3 | 4 | 5 |
| 3 | 5 | 0 | 3 | 3 | 3 | 0 | 0 |
| 4 | 1 | 0 | 0 | 4 | 0 | 0 | 0 |
| 5 | 3 | 0 | 5 | 5 | 0 | 0 | 5 |

### M6.N4 (6 values, designated {0}; refutes 1)

| a | ∼a | a∨0 | a∨1 | a∨2 | a∨3 | a∨4 | a∨5 |
|---|---|---|---|---|---|---|---|
| 0 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 2 | 0 | 1 | 0 | 1 | 1 | 0 |
| 2 | 1 | 0 | 0 | 2 | 2 | 2 | 0 |
| 3 | 5 | 0 | 1 | 2 | 3 | 3 | 0 |
| 4 | 0 | 0 | 1 | 2 | 3 | 4 | 5 |
| 5 | 3 | 0 | 0 | 0 | 0 | 5 | 0 |

### M4b (4 values, designated {0}; refutes 1)

| a | ∼a | a∨0 | a∨1 | a∨2 | a∨3 |
|---|---|---|---|---|---|
| 0 | 2 | 0 | 0 | 0 | 0 |
| 1 | 3 | 0 | 1 | 1 | 0 |
| 2 | 0 | 0 | 1 | 2 | 3 |
| 3 | 1 | 0 | 0 | 3 | 0 |

## Axioms used by the Lean evidence

Of the 190 `#print axioms` lines in the package: 87 use no axiom (the derivations from printed proofs and searches, the rule ∗3·03 and the substitution lemma), 69 use `propext` (the refutations, through `decide`), and 34 use `propext`, `Classical.choice` and `Quot.sound` (the affine proofs, through `List.Perm` decisions and `ASeq.sound`). No `sorry` and no new axiom.

## Independence from the quantified research

The branch is main plus the contraction files copied unchanged from #154 (`research/cl-104-remaining-schemata`) and this package. Its modules import only `Solution`. CI builds `Solution` and these nine modules and nothing else.

## Reproduction

```
lake build Solution
mkdir -p .lake/build/lib/lean/Research/M2
for m in ContractionFree ContractionClassification ContractionLift ContractionSearch2 ContractionLift2 ContractionMatrix6 AffineSequent AffineFree; do
  lake env lean -o .lake/build/lib/lean/Research/M2/$m.olean Research/M2/$m.lean
done
python3 scripts/contraction/emit_package.py .
lake env lean Research/M2/ContractionPackage.lean
```

The CI step "Check the self-contained contraction classification (CL-116)" runs exactly this, regenerates the package and the CSV and requires both to be unchanged, checks all 190 axiom lines, rejects errors, `sorry` and warnings, and checks the counts separately: 119 schemata free and 69 needing ∗1·2, by `entry_type` `schema`, and the one `rule` entry free.

## Limits

- The classification depends on the Lean statements in the ledger. Where the ledger's statement differs from a printed reading (for example a grouping convention), the classification is of the Lean statement.
- "Not derivable without ∗1·2" is relative to this exact basis. It is not a claim about Assoc, which Bernays (1926) showed is derivable from the others; removing ∗1·5 as well would need its own study.
- A literature review is needed before any claim that the classification is new (CL-117).
