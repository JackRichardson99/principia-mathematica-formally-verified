# Contraction classification scripts (CL-087, CL-094)

These scripts are experimental and AI-drafted. They were run from a scratch
directory, `/tmp`, with the intermediate files named in each script.

None of them is trusted. Every result they found was emitted as Lean source
and checked by Lean in `Research/M2/ContractionFree.lean`,
`ContractionClassification.lean`, `ContractionLift.lean`,
`ContractionSearch2.lean` and `ContractionLift2.lean`. A failed search proves
nothing.

1. **The statements.** `stmts.json` holds the 188 Section A schemata as
   `[name, variables, statement]`. They are read from `Solution.lean` (see
   CL-087 in `STAR911-AND-CONTRACTION-FREE.md`).
2. **The 3-valued matrix.** `matrix3_exhaustive.py 3` searches every 3-valued
   matrix (designated value 0) that validates ∗1·3–∗1·6 and preserves ∗1·11 but
   refutes ∗1·2. It finds one, up to renaming.
3. **Larger matrices.** `matrix_sat.py N LIST` searches, for each named schema,
   an N-valued matrix with the same properties that refutes it. It uses
   python-sat with CaDiCaL. The search is complete for each N.
   - N = 4 refuted ∗2·69 and ∗5·75.
   - N = 5 refuted none of the remaining 109.
4. **First search for derivations.** `detachment_search.py MAX ROUNDS SECONDS`
   runs condensed detachment from ∗1·3–∗1·6: most general unification of a
   premise with the antecedent of an earlier theorem. It keeps theorems up to
   MAX symbols and reports the Section A schemata that are instances of what it
   derives.
   - The run used was `13 8 500`.
   - `emit_lean.py` writes the Lean proofs.
5. **Lifting the first results.** `lift_proofs.py` finds the Section A proofs
   whose citations are all now free of ∗1·2. It does this by inspecting proof
   terms in a non-module copy of `Solution.lean`. It then copies those proofs
   into `DerivesC`.
6. **Second search.** `detachment_search_known.py` repeats the search from the
   schemata already shown free. The run used was `14 4 450`.
   `emit_lean_known.py` writes the Lean proofs.
7. **Lifting the second results.** `lift_proofs_round2.py` lifts again.
8. **Third search.** A third search (`13 3 300`) found nothing new.

9. **Affine linear logic (CL-104).** `affine_mll_search.py STMTS OUT` decides
   cut-free provability in classical affine multiplicative linear logic, which
   `DerivesC` is sound for. It agrees with every Lean-checked classification.
   Of the 38 undetermined it found no proof for ∗4·86, ∗5·15, ∗5·35 and
   ∗5·501. `matrix_sat.py 6` then found six-valued matrices refuting those
   four, checked in `ContractionMatrix6.lean`.
10. **Affine proofs (CL-104).** `emit_aseq.py STMTS NAMES OUT` writes cut-free
   affine proofs as `ASeq` terms. `AffineFree.lean` is built from its output,
   and Lean checks each proof through `ASeq.sound`.
