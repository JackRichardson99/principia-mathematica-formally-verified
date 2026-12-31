# The restricted calculus of ∗9, second round (CC-129 to CC-135)

26 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only, started from `0bbd9a5`, the head of PR #197, which stands
on PR #196. No earlier Lean file and no earlier handover was changed. `Trace` is unchanged.

This takes up three open points of `handover/cc-135/OPEN-AND-FAILED.md`: 1, 3 and 4. That file is a frozen checkpoint and
still lists them as open. Whether the restricted calculus counts as *the* historical one is for Jack and Codex. Nothing
below assumes an answer.

"Comes out as ∃" is said of a quantifier that is ∃ once all negations before it are counted: the (x) in ∼(x).φx is one.
Below, "∃" counts these. An admissible formula is well typed, without idle quantifiers and with individual variables only.

## 1. The exact strength of `HistX` (`Research/M2/HistXExact.lean`)

`HistX` is the restricted calculus with the scope definitions ∗9·03 to ∗9·06 for a quantified side formula.

- **`histX_iff`.** For admissible p and enough names, `HistX` proves p exactly when p is valid, at most one
  quantifier of p comes out as ∃, and no ∀ is locked under it (`Free` of `inner`). `inner` pushes every quantifier in as far
  as ∗9·01 to ∗9·06 let it go. "Valid" may be replaced by "a theorem of `GTrace`".
- For these p `HistX`, `XTrace` and `GTrace` agree.
- The third condition is needed: **`histX_locked`**. `Trace` proves (∃x)(y).∼A(x, y) ∨ A(x, y), which has one ∃, and
  `HistX` does not.
- So the six halves of equivalences that the first table left undecided are all theorems of `HistX`.

## 2. Generalized ∗9·11 without generalized ∗9·1 (`Research/M2/Hist911.lean`)

`Hist911` is `HistX` with ∗9·11 at every function, even with fewer conditions than `GTrace` puts on it.

- **`hist911_form`.** A theorem has at most one ∃, or it has the form of ∗9·11 itself, χ ∨ χ .⊃. χ up to the quantifiers and the
  arguments of the atoms.
- So ∗9·21, ∗9·22, ∗9·3 and every instance of ∗9·1 at a quantified function stay underivable
  (`not_921_911`, `not_922_911`, `not_93_911`, `not_91_911`).
- **None of the 96 propositions of ∗9 to ∗11 that `HistX` lacks comes back**, for elementary letters (§4). Generalized ∗9·11 does not
  replace generalized ∗9·1.
- It is not idle: it proves the formula of `histX_locked` (`hist911_locked`).

## 3. The process of ∗9 repeated (`Research/M2/HistRepeat.lean`)

`Rep` n is ∗9 after n repetitions: the functions of ∗9·1 and ∗9·11, and the side formula of ∗9·03 to ∗9·06, may have up to n
quantifiers. ∗1·2 to ∗1·6 and ∗2·1 stay at elementary propositions.

- No repetition is the restricted calculus (`rep_zero`).
- All stages together are `GTrace`, so they contain `Trace` and `XTrace` (`rep_of_gtrace`, `gtrace_of_rep`). The two theorems
  differ in one point: when a definition may be read from left to right. The first allows it in every
  formula, the second in admissible ones only.
- At stage n at most 2n+1 quantifiers come out as ∃ (`rep_cnt`). So no stage is the last: for each n there is a theorem of
  `Trace` that stage n lacks (`rep_strict`).
- ∗9·31 is a theorem of stage 1, along its printed lines (`rep_931`). So are ∗9·21 and ∗9·22, by way of `stage_rep`.

**What is ours and not the text's.** PM (1910) says on p. 136 that the definitions "can be repeated for successive types".
It does not say how the repetitions are to be counted. Counting by the number of quantifiers is our reading. The remark is about the
definitions; that ∗9·1 and ∗9·11 are taken again with them is also a reading, supported by line (3) of ∗9·21, p. 139. Under this
reading the process ends with ∗9·11 generalized too, though the print never uses it so. No new page was read for this round.

## 4. The table (`STAR-9-10-11-CALCULI.csv`)

130 propositions of ∗9 to ∗11, and both halves of their equivalences where Lean states them, 236 formulas in all, with elementary letters. All
are decided in all four calculi. Every verdict is a Lean theorem in `HistTable.lean` or `HistTable2.lean`.

| Of the 130 propositions | Number |
|---|---|
| Theorems of `Hist` | 32 |
| Also of `HistX`: ∗9·31 and ∗10·52 | 2 |
| Not of `HistX`, but of `Stage` | 25 |
| Of none of `Stage`, `HistX`, `Hist911` | 71 |

The column "repetitions_of_9_at_least" is a lower bound for the stage of `Rep`, from the number of ∃. It is not claimed to be enough. Eight
propositions of ∗11 need at least three. ∗11·27 is among them only because its printed halves are one formula here, so
that it is an instance of ∗4·2.

`STAR-911-USES.csv` is the table of the first round with the uses in the new files. CI checks that no row of the first was lost.

## 5. Still open

1. The exact strength of `Hist911` for formulas with one ∃, and for those of the form of ∗9·11.
2. The exact strength of each stage of `Rep`. Only the bound 2n+1 is known.
3. Whether all stages with the definitions restricted to admissible formulas give all of `GTrace`.
4. Point 2 of the first round: ∗9·31 from ∗9·1 at (∃y)(∃z).elementary alone.
5. `XTrace` against `GTrace` (`handover/cc-137-prefix`). §1 adds nothing to it: formulas with one ∃ and no ∀ under it are covered there.
6. Landini (2000) has still not been read by this thread.

## 6. Tried, and what did not work

- *The number of ∃ alone against `Hist911`.* ∗9·11 at a quantified function has several. The skeleton of ∼ and ∨ was needed.
- *The skeleton alone.* ∗9·3, and one half of ∗11·7, (∃x, y).φ(x, y) ∨ φ(y, x) .⊃. (∃x, y).φ(x, y), have the form of ∗9·11.
  How the quantifiers are shared between the two sides excludes them (`Share`, `not_117_911`).

## 7. Reproduction and review order

As in `handover/cc-120/REPRODUCTION-INSTRUCTIONS.md`. `scripts/hist_table_2.py --check` compares the table and its Lean file with the
statements. The checks read this directory too; none was removed or relaxed. `VERIFIED-DECLARATIONS.csv` lists 232 theorems.

Review first the definitions, since every claim of non-derivability rests on them: `Hist911`, `Given`, `RStep`, `Rep`. Then
`inner_step`, `histX_iff`, `hist911_form`, `rep_cnt`.
