# Why two corrections belong together

Section A · E-002 · 2 January 2027

Whitehead and Russell's [1912 errata, Volume II, p. viii](https://www.gutenberg.org/files/78255/78255-src/78255-src.htm#Page_viii) settle two editorial decisions. Restore the negation in the consequent of ∗2·52 and change the reference at ∗5·12 from ∗2·52 to ∗2·51. Both decisions are already reflected in the [integrated proof](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/6e09e76764ee7e3939bcc9a2c50367e78a5dee93/Solution.lean) and [ledger](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/6e09e76764ee7e3939bcc9a2c50367e78a5dee93/ledger/ledger-m1.csv). The tests below explain why the two changes work together. They add no entries to the verification count.

Historical evidence gives us reasons to hold particular conclusions fixed. Repeating the inference then tells us which commitments can stand together. A check of theoremhood alone settles neither the choice of citation nor the role of the cited result.

## Which instruction does each reading satisfy?

Write A for p → q. The [transcription of Volume I, p. 112](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/134) repeats the formula of ∗2·51 at ∗2·52. Call this T. Call the reading with the restored negation R.

| Test with the prescribed operations fixed | T · ¬A → (p → ¬q) | R · ¬A → (¬p → ¬q) |
| --- | --- | --- |
| Derivable in the encoded calculus | Yes, ∗2·51 | Yes, ∗2·49 with the stated substitution |
| Exact output of substituting ¬p for p throughout ∗2·49 | No | Yes |
| Immediate input needed by ∗2·521 with ∗2·17 | Mismatch | Fits |
| Immediate input needed by ∗5·12 with the old reference and ∗2·54 | Fits | Mismatch |

1. Substitution into ¬(p ∨ q) → (¬p ∨ ¬q) gives ¬(¬p ∨ q) → (¬¬p ∨ ¬q). Expanding implication in R gives exactly this expression.
2. At ∗2·521 the relevant instance of ∗2·17 takes ¬p → ¬q to q → p. The **isolated** shorter consequent cannot supply that implication in general. With p false and q true, p → ¬q is true and q → p is false. Both complete candidate theorems remain valid.
3. The [transcription of p. 129](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/151) cites ∗2·52 and ∗2·54 at ∗5·12. The latter takes ¬A → B to A ∨ B. The required second disjunct is p → ¬q, which T supplies. Using R gives ¬p → ¬q in that position. The errata direct the reader to ∗2·51, where T remains available. The same page of errata also changes the citation at ∗5·11 from ∗2·51 to ∗2·5.

Why keep the two conclusions? On [p. 128](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/150) the authors describe ∗5·11 and ∗5·12 in prose. In one, the antecedent varies between p and ¬p. In the other, the consequent varies between q and ¬q. They also say that many proofs here will be abbreviated to references. The prose corroborates the targets independently of our choice of premise. Applying ∗2·54 to ∗2·51 under the old reference at ∗5·11 actually gives the target of ∗5·12. Applying it to ∗2·5 produces ∗5·11. The [1925 second edition](https://archive.org/details/dli.ernet.247278/page/n3/mode/2up) displays the restored sign on [p. 107](https://archive.org/details/dli.ernet.247278/page/n153/mode/1up) and the corrected references on [p. 123](https://archive.org/details/dli.ernet.247278/page/123/mode/1up).

This is a retrospective comparison. The instructions come from the text and can conflict. Two nearby steps could share an error, so counting matches cannot settle a reading. For a transcription, identify the physical copy and describe the visible mark. For a reconstruction of the argument, preserve the indicated substitutions and intermediate results or document departures. For a corrected text, record the published errata. The errata leave the origin and date of a mark in any particular scan open. A mismatch rules out the specified direct application under these conventions. Another derivation might still succeed.

## One expanded step, two citations

At [∗3·24](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/139), put D = ¬p ∨ ¬¬p. Both versions use ∗2·11 to obtain D. The earlier proof invokes ∗2·12 and the printed proof cites ∗3·14. By [∗3·01](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/138), ¬(p ∧ ¬p) expands to ¬¬D. Both proofs therefore detach ¬¬D from D and D → ¬¬D. Unfolding the formula preserves the final inference but loses the evidence about which result the reader was told to use.

## What does each resource establish?

Elkind’s [preprint, §4.1, p. 17](https://philpapers.org/archive/ELKCVF.pdf#page=17) asks whether a reconstruction cites each theorem the demonstration mentions and uses only resources available at that point. The following comparison tests how much these conditions alone establish about the arrangement of the printed steps. A more demanding account of following the authors’ recipe could require that arrangement too.

Take the reverse implication at [∗4·4, p. 124](https://en.wikisource.org/wiki/Page:Russell,_Whitehead_-_Principia_Mathematica,_vol._I,_1910.djvu/146). Write S for (p ∧ q) ∨ (p ∧ r).

| Printed line | Inference | Result |
| --- | --- | --- |
| (3) | Apply ∗3·44 to the projections given by ∗3·26 | S → p |
| (4) | Apply ∗3·48 to the projections given by ∗3·27 | S → (q ∨ r) |
| (5) | Combine (3) and (4) by Comp | S → (p ∧ (q ∨ r)) |

In `reverse44Printed` we read Comp as ∗3·43 and supply ∗3·03 to pair premises. This gives six distinct scanned references, including the four numbers explicitly printed in (3)–(4). In the integrated `PM_4_4`, the forward direction already uses ∗3·48. A list for the whole theorem therefore hides its absence from the reverse proof.

**A constructed alternative.** In `reverse44AllInside`, first obtain S → (q ∨ r) as in (4). Each alternative implies S by ∗2·2 or ∗1·3. Compose by ∗2·05 to recover q ∨ r from each alternative. Each also gives p. Use Comp in each branch and then ∗3·44 to finish. This uses all six references above plus those three earlier resources. Now ∗3·44 yields the whole conjunction where it previously yielded p alone. The example satisfies citation coverage while moving the conjunction. The two sets have different sizes.

**A separate test of set equality.** The constructed `reverse44Inside` and `reverse44Outside` use the same eight distinct references, with different multiplicities. Both omit ∗3·48. They conjoin inside the cases or after two case analyses. Neither is an attribution to Whitehead and Russell.

[Discussion material](Discussion.md) gives the ∗5·74 example, the two-version counts and questions for reviewing individual proofs.

## Editorial checks in Lean

The [seven checks](EditorialChecks.inc) run after the [six existing controls](Controls.inc) in scratch copies of the integrated solution.

| Declaration | What it establishes |
| --- | --- |
| `conditional314` | The conditional formulas agree by expanding ∗3·01. Instantiate q with ¬p. |
| `conclusion324`, `witnesses44` | Equalities of proofs in Prop follow by [proof irrelevance](https://lean-lang.org/doc/reference/latest/The-Type-System/Propositions/). They do not identify historical arguments. |
| `transcribed511`, `corrected511`, `outputs511` | The two premises with ∗2·54 produce the two distinct syntactic targets. |
| `reverse44AllInside` | The reverse implication follows by the alternative arrangement above. Inspect the source and the scanner output to assess citation use. |

## Related work

Landon D. C. Elkind, [“Computer Verification for Historians of Philosophy”](https://doi.org/10.1007/s11229-022-03678-y), *Synthese* 200 (2022), article 198, [preprint §4.1](https://philpapers.org/archive/ELKCVF.pdf#page=17), [publisher correction](https://doi.org/10.1007/s11229-023-04151-0). The Coq reconstruction covers the same 189 theorems among 206 entries. The [version of PL.v inspected](https://github.com/LogicalAtomist/principia-rewrite/blob/3f3bfc09b43df42b34b03b2efb6ecdd764d1ea10/PL.v) uses R in `n2_52`, passes it to `n2_521`, and uses ∗2·51 at `n5_12`. Compare `n3_24` and `n4_4` for the other two routes. Agreement across implementations does not create another witness to the printing. The Coq file was inspected without recompilation.

## Repeat the comparison

Use a full Git clone containing both revisions, Python 3.9 or later and Lean 4.35.0. From the repository root run

```sh
python3 Research/SectionA/Errata1912/check.py
```

An optional first argument selects a Lean executable. The script reads the two Git blobs below, creates a new temporary directory and prints its path. Logs, scratch files and the 189-row `comparison.csv` stay there for inspection. The working solution and ledger are untouched.

| Solution.lean | Git blob |
| --- | --- |
| [Earlier, 18a14c93](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/18a14c93ed0c2667229beca59f119d443aba0fb3/Solution.lean) | `fcd7e4ee2174e80e49f100cb4547348c05144bea` |
| [Integrated, 6e09e767](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/6e09e76764ee7e3939bcc9a2c50367e78a5dee93/Solution.lean) | `69a599fb63e106de142b079a6bdfcdb12646347a` |

- Both solutions check. All 189 numbered theorem entries, including the derived rule ∗3·03, report no additional Lean axiom dependencies. The encoded calculus has postulates.
- The [scanner](../../../scripts/lean_refs.py) checks the reference sets described above. It measures source references and cannot decide historical fidelity. The [discussion notes](Discussion.md) explain the revision counts.
- `Only324`, `ShortAlone`, `ShortAt512` and all thirteen comparison checks must pass. `UnchangedContinuation` must fail at the application involving ∗2·05 at ∗2·521. `LongAt512` must fail at the application involving ∗2·54 at ∗5·12. The driver requires the corresponding type mismatch in each case. It isolates ∗5·12 from the earlier failing step and checks that the outputs differ syntactically. No failing file is a proof.
- Separately checked in Lean 4.35.0 were the [intermediate revision](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/8f683d4e52b237359f7680a09a2bae88f39e6e0a/Solution.lean) and [standalone comparison](https://github.com/JackRichardson99/principia-mathematica-formally-verified/blob/85e355f31e3bdcee67bd7dea3f58775c8b4f8d27/Research/CPA-Essay/ComparativeTest.lean). The latter assumes the cited steps. The solution files supply the derivations. These two extra runs are outside the driver. This audit does not rerun Nanoda, Con-Ron or the external comparator. Later sections remain provisional.
