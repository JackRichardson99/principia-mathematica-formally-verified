# ∗22·54 to ·95: the rest of ∗22 (CC-142, continued)

26 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only, stacked on PR #195 at `a74fe86`, which is
left as it was. No existing Lean file is changed. The theorems are about the calculus and the reading of
classes in `handover/cc-120/CLASSES.md`, not about PM itself.

## 1. Result

The definition ∗22·71 and **all 42 propositions from ∗22·54 to ·95** are formalized by the printed
route. With PR #195 that is every definition and all 72 propositions of ∗22. One line for each is in
`STAR-22-REST-ROUTES.csv`, with the classes of `handover/cc-126/CLASSIFICATION.md` (draft PR #193), which
are themselves still proposals.

| Class | Number | Routes |
|---|---|---|
| EXACT, on printed lines | 8 | ∗22·59 ·62 ·64 ·68 ·74 ·91 ·93 ·95 |
| EXACT, on references alone | 26 | ∗22·551 ·56 ·57 ·58 ·61 ·63 ·631 ·632 ·633 ·65 ·66 ·7 ·72 ·73 ·8 ·81 ·811 ·82 ·83 ·831 ·86 ·87 ·88 ·89 ·9 ·92 |
| EXACT-ANALOGUE | 2 | ∗22·621 ·69 |
| RECONSTRUCTED | 2 | ∗22·84 ·85 |
| PARTIAL | 4 | ∗22·54 ·55 ·6 ·94 |
| ALTERNATIVE, UNRESOLVED | 0 | |

The class is our judgement. Lean checks the proofs and not the class. EXACT on references is the weaker
finding, and it is weaker here than in the pilot: from ∗22·63 on PM often give one proposition of ∗4 and
describe the rest once for all (p. 223), so there is little to compare with. Ten of the 34 EXACT turn on
a question that is still open (§3).

∗22 has been formalized by others, by their own account: willmcginnis/principia-mathematica-lean reports
all 72 propositions and l-pommeret/principia-mathematica some. Those projects were not built or used
here, and nothing in these files is taken from them. The comparison is CC-139.

| File | Contents |
|---|---|
| `Star22Rest.lean` | the printed demonstrations, `p22_54` to `p22_95` |
| `Star22RestPremisses.lean` | ALTERNATIVE proofs with fewer premisses, and which uses of ∗12·1 cannot be avoided |

Two lemmas of the first file, `eq_subL` and `eq_subR`, are also ALTERNATIVE proofs of ∗22·54 and ·55.
Every other demonstration of that file which puts an equal class beside ⊂ uses them, and does not use ∗22·54 or ·55,
because PM do not cite those either.

The theorems hold for any list of arguments, so for two arguments they are the proofs that PM leave out
in ∗23. **The statements of ∗23 have not been compared with its pages.**

## 2. The departures

| No. | Printed | Departure |
|---|---|---|
| ·54 ·55 | [∗20·18] | ∗20·18 gives α the whole of "α ⊂ γ" for its scope. ∗22·01 gives it only "x ∈ α". The passage needs ∗12·1 at α and β and is not cited |
| ·6 | ∗10·1 | γ is ẑ(φ!z), and α ∪ β is not given so. The step is ∗20·17, with ∗12·1 at α ∪ β, and a change of scope as in ·54 |
| ·94 | ∗10·1, twice | the same at − α and − (− α) |
| ·84 | − α ∨ − β | ∪ is meant. As printed it has no meaning |
| ·85 | − (− α ∨ − β) | the same |

**∗22·6 and ·94.** PM say on p. 206 that ∗10·1 may be quoted for ∗20·17, so the citation alone would not
make these PARTIAL. The change of scope does. CC-126 does not count it as tacit.

**∗22·95** cites ∗22·94 for ∼f. With a class in "∼f" there are two readings of its scope. We take the
smallest, ∼(fα), and so `p22_94` is proved for fα and for ∼(fα) together. With that ∗22·95 needs nothing more.

**∗22·84 and ·85** have had one reader (p. 224). A second is wanted before the misprint is called certain.

## 3. What the classes turn on

1. **∗20·43 for putting equals for equals.** After ∗22·52 PM leave out ∗20·43. In ·632, ·633, ·64, ·65,
   ·811, ·87 and ·92 an equation has to be turned round, joined to another, or used beside ⊂, and nothing is
   cited for it. ∗20·43 does this with ∗10·32, ·301 or ·413, and we have let the notice cover it. The
   nearer references would be ∗20·21, ·22 and ∗22·54, ·55, which the notice does not name. If it is not to
   be stretched so far, these seven are PARTIAL. ∗22·85 uses the same step, and is RECONSTRUCTED anyway.
2. **Uncited small steps with ∗10.** If these are not allowed under EXACT, ·58 and ·62 become PARTIAL, and
   ·621 with ·62: ∗10·11 is not cited there, and the notice about ∗10 comes only after ·63. This is the
   question already open for ∗22·39.
3. **The ten** are ·632 ·633 ·64 ·65 ·811 ·87 ·92 by the first, ·58 ·62 ·95 by the second and the
   reading of ∼f in §2.
4. **∗10·301 and ·413 under the notice of p. 223.** It says "such further propositions of ∗10 as may be
   required". Each one used is named in the table.

## 4. Premisses

Every theorem states the functions at which ∗12·1 is used (`RedAt`). What is needed, given that predicative
functions are closed under ∼ and ∧ (`BoolAt`, from strict comprehension without reducibility):

| | ∗12·1 still needed | Lean |
|---|---|---|
| ∗22·54 ·55 | none, and `BoolAt` is not needed either | `s22_54`, `s22_55` |
| ·551 ·632 ·633 ·73 ·811 | none, though PM's route uses it at α, β | `s22_551` … `s22_811` |
| ·6 ·94 ·95 | none | `s22_6`, `s22_94`, `s22_95` |
| ·56 ·621 ·63 ·631 ·8 ·83 ·831 | at α | `need_22_56` … `need_22_831` |
| ·62 ·92 | at β | `need_22_62`, `need_22_92` |
| the other 23 | none | five stated: `s22_68`, `s22_69`, `s22_7`, `s22_84`, `s22_86`; for the rest it is our reading, not a theorem, that they follow in the same way by `red_cap`, `red_cup`, `red_neg` |

An equation with a bare α on one side gives ∗12·1 at α back (`red_of_eq`), because by ∗20·01 it says that
some predicative function has the extension of α. For ·62, ·621, ·83, ·831 and ·92 the need is shown at one choice of
β, so it is shown for the general proposition and not for every pair α, β.

`eq_in` is what makes the second line possible: α = β alone gives x ∈ α .≡ₓ. x ∈ β, by `Leib`. It goes
through the completeness theorem and is ours, not PM's.

## 5. What this corrects in PR #195

`handover/cc-142/` is not edited. Where it says "not begun", this directory is later. Its forecasts in
`SPECIFICATION.md` §4 were wrong in part:

- ·632, ·64, ·65 and ·811 do not need ∗20·18. ∗20·43 is enough.
- ·633, ·85, ·87 and ·92 do not need ∗20·21 or ∗20·22. ∗20·43 is enough.
- ·54 and ·55 are PARTIAL, as it said they might be.

## 6. Checks

102 theorems, in `VERIFIED-DECLARATIONS.csv` with their axioms; none uses more than `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit` or new axiom. Lean 4.35.0. The commands are those of
`handover/cc-142/PILOT.md` §6, and

```sh
(cd handover/cc-142-rest && sha256sum -c SHA256SUMS)
```

`check_cc012.py`, `check_handover_names.py` and the check of hashes in the workflow cover this directory
too. No check was removed or relaxed. Draft PRs #192, #193 and others extend the same lists, so whoever
joins the branches must keep the entries of all of them.

## 7. For review

1. May ∗20·43, as a tacit reference, be used to put one class for an equal one (§3.1)?
2. Are ∗22·6 and ·94 PARTIAL, or does p. 206 cover the change of scope too?
3. The eight EXACT routes on printed lines, line by line. Begin with ∗22·74 (`Lines22_74`) and ·93 (`Lines22_93`).
4. Is ∼(fα) the right reading of "∼f" in ∗22·95?
5. A second reader for ∗22·84 and ·85, and the pages of ∗23.
