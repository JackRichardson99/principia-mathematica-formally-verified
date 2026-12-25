# ∗22·01 to ·53: the pilot (CC-142)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only, stacked on PR #189 at `63ee72f`. No
existing Lean file is changed. The theorems are about the calculus and the reading of classes in
`handover/cc-120/CLASSES.md`, not about PM itself.

## 1. Result

Six definitions and **all 30 propositions from ∗22·1 to ·52** are formalized by the printed route.
One line for each is in `STAR-22-ROUTES.csv`, with the classes and columns of
`handover/cc-126/CLASSIFICATION.md` (draft PR #193), which are themselves still proposals.

| Class | Number | Routes |
|---|---|---|
| EXACT, on printed lines | 6 | ∗22·351 ·39 ·4 ·45 ·481 ·5 |
| EXACT, on references alone | 18 | ∗22·1 ·2 ·3 ·31 ·33 ·34 ·35 ·36 ·37 ·38 ·41 ·42 ·44 ·441 ·46 ·47 ·51 ·52 |
| EXACT-ANALOGUE | 2 | ∗22·391 ·392 |
| PARTIAL | 4 | ∗22·32 ·43 ·48 ·49 |
| RECONSTRUCTED, ALTERNATIVE, UNRESOLVED | 0 | |

The class is our judgement. Lean checks the proofs and not the class. The second line is the weaker
finding: there was only a bracket to compare with.

∗22 has been formalized by others, by their own account: willmcginnis/principia-mathematica-lean reports all
72 propositions and l-pommeret/principia-mathematica some. Those projects were not built or used here, and
nothing in these files is taken from them. The comparison is CC-139. "Not begun" means here.

The pilot stops at ∗22·53, because PM change their way of citing just before it, and ∗22·54 begins
another kind of proof (`SPECIFICATION.md` §4).

## 2. Two files

| File | Contents |
|---|---|
| `Star22.lean` | the printed demonstrations only, `p22_1` to `p22_52` |
| `Star22Premisses.lean` | ALTERNATIVE proofs with fewer premisses, `s22_33` to `s22_52`, and what ∗22·5 gives back |

No alternative proof is used in the first file. The same theorems for two arguments are the proofs that
PM leave out for ∗23·1 to ·52; ∗23·441 and ·46 are stated apart (`p23_441`, `p23_46`). The statements of
∗23 have not been compared with its pages.

## 3. The four departures

| No. | Cited | Also needed |
|---|---|---|
| ·32 | ∗20·2 . (∗22·05) . ∗22·2 . ∗20·32 | ∗20·3 and ∗20·15 |
| ·43 | ∗3·26 . ∗10·11 | ∗22·33 |
| ·48 | ∗10·31 | ∗22·33, ∗10·413 |
| ·49 | ∗10·39 | ∗22·33, ∗10·413 |

**∗22·32** says α − β = x̂(x ∈ α . x ∼∈ β). The definition and ∗22·2 give x̂(x ∈ α . x ∈ − β). To write x ∼∈ β
for x ∈ − β under the circumflex is ∗22·35, which stands three numbers later, or ∗20·3, with ∗20·15 to
pass to the classes. ∗20·32 says only that x̂{x ∈ ẑ(φz)} = ẑ(φz). We found no reading by which the
printed references are enough; that is not a proof that there is none.

**∗22·43, ·48, ·49** leave out ∗22·33 one page before PM say that they will.

## 4. What the classes turn on

1. **Uncited small steps with ∗10.** If these were not allowed under EXACT, ∗22·39, ·391 and ·392 would
   become PARTIAL: ∗10·11 is not cited between line (1) and ∗20·33. The other uses of ∗10·27 listed
   under T3 come from our binding the real variable x where PM leave it free, and not from PM. That
   sentence is a reading; no version with x free was made to test it.
2. **∗22·33, ·34, ·35.** PM cite ∗22·2, ·3 and ·31. In this reading those have one formula on both
   sides, so the definition does their work. Lean checks it (`Star22.lean` §1, three examples by "rfl"),
   and CC-126 rule 8 allows it. Without that rule the three would be PARTIAL.
3. **∗22·351.** PM's first two lines differ only by "(x)" and are one theorem here.
4. **∗22·4.** The first two of the three lines hold by definition alone (`p22_4_lines`).

## 5. Premisses

Every theorem states the functions at which ∗12·1 is used. See `SPECIFICATION.md` §3 and the last two
columns of the table. In the last column "none, with BoolAt" means that the premisses of the route follow
by `red_cap`, `red_cup` or `red_neg`. It is stated as a theorem only where "lean_other_proof" names one.

## 6. Checks

83 theorems, in `VERIFIED-DECLARATIONS.csv` with their axioms; none uses more than `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit` or new axiom. Lean 4.35.0. From the root:

```sh
lake build Solution Calculus Challenge
python3 scripts/check_cc012.py                        # CC-002 to CC-142
python3 scripts/reducibility_dependencies.py --check
python3 scripts/ramified_regression.py
python3 scripts/check_handover_names.py
python3 scripts/check_ledger.py
python3 -m unittest discover -s Tests
python3 scripts/semantic_regression.py --self-test
bash verify.sh                                        # needs bubblewrap
(cd handover/cc-142 && sha256sum -c SHA256SUMS)
```

`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory
too. No check was removed or relaxed. Draft PRs #192 and #193 extend the same lists, so whoever joins the
branches must keep the entries of all of them.

## 7. For review

1. Is ∗22·32 really beyond its references?
2. Are the six EXACT routes on printed lines right, line by line? Begin with ∗22·45 (`Lines45`) and
   ∗22·481 (`Lines481`).
3. A second reader for ∗22·84 and ·85 (p. 224).
