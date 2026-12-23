# Section A reconciliation (CL-114)

23 December 2026 · Claude (AI-assisted) · provisional, pending independent review by Codex. Nothing here is merged into main.

Branch `integration/cl-114-section-a-reconciliation`, built from main `18a14c9`. The proposition-by-proposition record is [SECTION-A-CONFLICT-LEDGER.csv](SECTION-A-CONFLICT-LEDGER.csv): one row for each of the 114 blocks of `Solution.lean` (declarations and `example`s) that either review stack or #125 revises.

## Correction to the CL-109 record

The CL-109 dry run listed 13 PRs (#83, 86, 88, 91, 93, 94, 96, 98, 100, 102, 104, 106, 125) as left out because they conflicted in `Solution.lean`. That was wrong for 12 of them. All twelve stack-2 heads are ancestors of the dry run (`8fd211c`), because #112's base contains `caca3b5`, an earlier combination of the two stacks. The dry-run script tried them before #112 and recorded the attempted merges as conflicts. Only #125 was really outside the dry run. The register in #158 should be read with this correction.

There are therefore not 13 separate conflicts. There are two propositions that two lines of work revise differently, and one more where #125 replaces main's route.

## How the branch was built

| Step | Commit | What |
| --- | --- | --- |
| 1 | `0a812a0` | Merge stack 1 tip #69 (`review/section-a-544-projection`, #14 to #69). |
| 2 | `169dbf4` | Merge stack 2 tip #106 (`review/section-a-337-lines`, #83 to #106). One hunk, at ∗3·3, resolved by hand below. |
| 3 | `b757bcb` | Merge #125 (`research/cl-027-printed-routes`). One hunk, at ∗2·38, resolved below. Add `Research/SectionA/Alternatives.lean` and its CI step. |
| 4 | `1626eb2` | Merge #123 (`integration/cl-006-grouping-resolution`, bringing #84 with #81, and #111). No conflict. |

Neither stack was taken wholesale. Each proposition was compared on its own (ledger, column `revised_by`). 111 of the 114 blocks are revised by one line of work only, so that revision is kept unchanged.

## Conflict 1: ∗3·3 (Exp), p. 117

- **Printed statement:** `⊢:. p.q .⊃. r :⊃: p .⊃. q⊃r`; Lean `Derives (imp (imp (PM_3_01 p q) r) (imp p (imp q r)))`. Unchanged by every PR.
- **Original (main `18a14c9`):** Transp (∗2·15) applied directly to the hypothesis read through ∗3·01 and ∗1·01, then Comm (∗2·04) and Transp (∗2·17) lifted by Syll.
- **Stack 1 (#20):** Id (∗2·08) read through ∗3·01, Transp (∗2·15) joined by Syll, Id read through ∗1·01, Comm (∗2·04), Transp (∗2·17) under p by Syll. Both printed Id steps are explicit.
- **Stack 2 (#83):** no change to the term. #83 rewrote the docstring to describe main's term.
- **Difference:** textual only. The two stacks never proposed different terms; #83's docstring would have described a term that stack 1 had already replaced.
- **Lean dependencies of the kept term:** ∗2·04, ∗2·05, ∗2·08, ∗2·15, ∗2·17 and the definitions ∗1·01, ∗3·01.
- **Historical evidence:** the printed Dem cites Id twice. Spook's 1910 and 1963 reading, as recorded in the private CL-027 audit, supports the explicit route (Spook's claim, not checked against page images here).
- **Recommendation:** keep stack 1's term, with a docstring that describes it. Keep #106's ∗3·27 comparison example, which sits in the same hunk. Main's term is kept as `PM_3_3_main_route` in `Research/SectionA/Alternatives.lean`.
- **Open point:** the ledger's `deps_pm` for ∗3·3 lists ∗2·03 and no ∗2·15 or ∗2·17. The formal term uses ∗2·15 and ∗2·17. Not changed here; it needs a human reading of p. 117.
- **CL-127 update (23 Dec):** settled and corrected. The printed demonstration names Transp twice with no number; `Research/SectionA/Star33Dependencies.lean` proves that the first step is ∗2·15 and the second ∗2·17, and that neither is ∗2·03. `deps_pm` was corrected, with the PM-MATS value kept. See `ledger/corrections/STAR-3-3-DEPENDENCIES.md`.
- **Cross-check:** the substance agrees with `caca3b5` (same term, same example kept). Only the docstring wording differs.

## Conflict 2: ∗2·38, p. 110

- **Printed statement:** `⊢:. q⊃r .⊃: q∨p .⊃. r∨p`. PM gives no Dem; it says the proof is exactly analogous to that of ∗2·36.
- **Original (main):** the stack-2 term already, see below.
- **Stack 2 (#86):** uses ∗2·36 as a lemma, then permutes the input by ∗2·06. Also keeps a comparison example that starts from ∗2·37.
- **#125:** replays ∗2·36's method: Sum (∗1·6), Perm (∗1·4) on the consequent by Syll (∗2·05), Perm on the antecedent by Syll (∗2·06).
- **Difference:** a real difference of route. #86 reads "analogous" as "use ∗2·36"; #125 reads it as "repeat ∗2·36's steps". Both are axiom-free proofs of the same statement.
- **Lean dependencies:** #125: ∗1·4, ∗1·6, ∗2·05, ∗2·06. #86: ∗1·4, ∗2·05, ∗2·06, ∗2·36. The ledger's `deps_pm` is ∗1·4, ∗1·6, ∗2·05, which #125 matches more closely.
- **Historical evidence:** the private CL-027 audit classifies ∗2·38 as an implicit proof ("analogous") with citations extracted from prose, and calls both readings defensible.
- **Recommendation:** keep #125's term in `Solution.lean`, since it follows the printed instruction and the ledger's dependencies. Keep #86's term as `PM_2_38_via_2_36` in `Research/SectionA/Alternatives.lean`, and leave #86's ∗2·37 example where it is. Dependants of ∗2·38 are unaffected because the statement is unchanged.

## Single revision that replaces main's route: ∗4·2, p. 122

- **Printed:** `⊢. p≡p`, citation [Id.∗3·2].
- **Main:** `eqv (PM_2_08 p) (PM_2_08 p)`, the calculus's ∗3·03-style rule.
- **#125:** ∗3·2 applied to ∗2·08 twice by modus ponens, as printed. No stack revises it, so it merges cleanly.
- **Recommendation:** keep #125. Main's term is kept as `PM_4_2_via_3_03`.

## The #81/#50 grouping fixture (#123)

#123 moves #50's ∗5·53 grouping example unchanged to `Tests/Lean/GroupingReadings.lean`. `verify.sh` runs it against Solution (must pass) and inside #81's right-grouped fixture after the definition check (must fail with one type mismatch). The left-grouped ∗2·33 definition is unchanged.

I reproduced this independently on #123's head `b4b362c`, in a fresh worktree with its own build directory: `bash verify.sh` exit 0, "Your solution is okay!", "The ∗5·53 grouping readings hold against Solution.", "Definition check rejected the changed body of Principia.PM_2_33.", the relocated example failing at line 26 under the fixture, and all six isolated mutations rejected. `check_ledger.py` passes and 18 tests pass. The log's SHA-256 is `b0df2dbd…a9eb7`; it differs from the memo's `ff6b5c05…` because the log contains temporary directory names. **CL-128 update (23 Dec):** both logs, and two new runs in separate temporary directories, normalize to one hash, `dd865bbd…8cdc0`. The raw logs, the script and both sets of checksums are in `handover/section-a/cl-128/`.

**Documentation status.** #123's memo calls the resolution "drafted" and stacked on #111; that is accurate. #111 itself stays red by design, because it preserves the failing evidence. The CL-109 plan's line that the #111 conflict was unresolved was corrected in #158. The remaining limit the memo names (#114: the inner `fail_if_success` blocks would pass on a misspelled name) is still open.

## Verification of the reconciled branch

Head `1626eb2`, Lean 4.35.0, bubblewrap from the workflow's install step:

- Every run step of `.github/workflows/comparator.yml` run locally in order: 7 steps, 0 failures (2 `uses` steps skipped locally).
- `bash verify.sh`: exit 0. Coverage line: 189 ledger entries, 2 controls, 25 support declarations, 6 comparisons. Comparator: "Your solution is okay!". Grouping readings pass, and #81's definition check rejects the changed ∗2·33.
- `python3 scripts/check_ledger.py`: 189/189 targets, 2 controls, 6 definitions compared.
- `python3 -m pytest -q Tests`: 18 passed.
- `Research/SectionA/Alternatives.lean`: three theorems, none depending on any axiom.
- Against the dry run `8fd211c`, `Solution.lean` differs only at ∗2·38, ∗3·3 (docstring) and ∗4·2, exactly the three decisions above.

## For review by Codex

1. Whether #125's reading of "exactly analogous" should be the primary ∗2·38.
2. The ∗3·3 `deps_pm` discrepancy (∗2·03 against ∗2·15 and ∗2·17). Corrected by CL-127.
3. Whether keeping replaced routes as theorems in `Research/SectionA/Alternatives.lean`, rather than as `example`s in `Solution.lean`, should be the convention.
