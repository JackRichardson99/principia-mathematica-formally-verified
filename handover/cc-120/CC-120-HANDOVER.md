# Review package, CC-091 to CC-120

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Draft only; nothing merged or published.
Branch `claude/historical-classes-cc091`, from `75500e3` (PR #185). PRs #184 and #185 are
untouched (`BASELINE.md`). The theorems are about calculi defined in Lean under a stated
reading of PM, not about PM itself. No existing Lean file was changed.

## 1. Results

**The historical calculus**
1. Unrestricted order comprehension is conservative over the language with predicative
   apparent variables. CC-077 is settled, positively (`order_conservative_all`).
2. The hereditary clause can be dropped without changing what is provable in the narrower
   language, with comprehension alone or reducibility at all arities. With ∗12·1 and ∗12·11
   only, this is open. The hierarchy by arities does not depend on the clause.

**∗14**

3. The printed demonstrations of all 47 propositions are followed, 38 exactly and 9 in part,
   beside the earlier proofs.
4. ∗14·17 has its five printed lines, with ∗12·1 at "x = b" in line (4) only (`printed_14_17`).
5. No question of necessity is left. For ∗14·3, ·32, ·331 and ·332 less is needed than was said.
6. Descriptions may be eliminated in any order with the same result (`steps_unique`).

**∗20 and ∗21**

7. Classes and relations are incomplete symbols, removed by a function that keeps types and
   captures no variable. No primitive was added.
8. All 55 propositions of ∗20 and 48 of ∗21 are proved, with stated premisses. The printed route
   is followed exactly for 34 and 30, in part for 8 and 6, and not reconstructed for 13 and 12.
9. In ∗20·3 the axiom of reducibility is used once, in the last step. ∗20·2 at ψ is *equivalent* to
   ∗12·1 at ψ. ∗21·3 uses ∗12·11 only, and ∗21·2 cannot be had from ∗12·1.
10. Several printed proofs use ∗12·1 where it is not needed (`HISTORICAL-DISCREPANCIES.md` §3).

**M2**

11. In `XTrace`, ∗1·2 is derivable at all formulas (x)…(∃y)… with elementary matrix. The question
    whether `GTrace` is stronger is now confined to a universal quantifier under an
    existential one. It stays open.
12. ∗9·1 at compound terms is conservative over formulas that contain no function into the
    individuals (`term_conservative`).

## 2. Files

| Wanted | File |
|---|---|
| exact commits | §4; `BASELINE.md` |
| reproduction | `REPRODUCTION-INSTRUCTIONS.md` |
| theorem inventory | `VERIFIED-DECLARATIONS.csv` (591; 2398 with the earlier five records) |
| historical dependencies | `HISTORICAL-DEPENDENCIES.csv` (∗14, ∗20, ∗21) |
| minimal mathematical dependencies | `MINIMAL-DEPENDENCIES.csv` (∗13, ∗14, ∗20, ∗21) |
| modern assumptions | `ASSUMPTION-REGISTER.csv` (37 entries, seven kinds) |
| semantic assumptions, non-vacuity | `AXIOM-AND-SEMANTIC-AUDIT.md` |
| countermodels | `COUNTERMODEL-INVENTORY.md` |
| discrepancies; page images | `HISTORICAL-DISCREPANCIES.md`; `PAGE-IMAGE-LIST.md` |
| corrections | `CORRECTIONS.md` |
| open questions | `OPEN-MATHEMATICAL-QUESTIONS.md` |
| subject by subject | `PREDICATIVITY.md`, `STAR-14.md`, `CLASSES.md`, `LITERATURE-COMPARISON.md` |

"Minimal" means the least premisses *proved* sufficient. The column "necessity" says whether
they were also shown necessary: 58 propositions yes, 55 need nothing, 63 not shown.

## 3. Assignments

| | Status | |
|---|---|---|
| CC-091 | done | |
| CC-092 to 094, 096 | done | one comparison open (§1, 2) |
| CC-095 | done | semantic proof; no translation of derivations |
| CC-097 | done | evidence from the transcription |
| CC-098 to 101 | done | 9 routes in part |
| CC-102 | done | |
| CC-103 | readings recorded | page images needed |
| CC-104, 105 | done | |
| CC-106 | done as far as the text decides | the reading for a variable f is ours |
| CC-107, 108 | done | from the transcription |
| CC-109 to 111, 113 to 115 | done | |
| CC-112, 116 | propositions done | 13 and 12 printed routes not reconstructed |
| CC-117 | one question closed for ∗9–∗11, one narrowed | three open |
| CC-118 | **unfinished** | Church, Landini, Mares, Peressini, Klement unread in full |
| CC-119 | drafted | private, with Jack |
| CC-120 | this directory | |

## 4. Principal theorems

| Claim | Theorem | Commit |
|---|---|---|
| 1 | `order_conservative_all`, `matrix_conservative_all`, `all_types_conservative` | `f9dd41d` |
| 2 | `nonhereditary_conservative`, `hereditary_largest`, `n_expression_chain` | `d1c6957` |
| 3, 4 | the `p14_…` theorems of `STAR-14-ROUTES.csv`; `printed_14_17` | `d55c7c6`, `5dfb960` |
| 5 | `need_123`, `need_124_subs`, `need_26`, `need_3`, `need_scope` | `dce9e84` |
| 6 | `steps_unique`, `step_wf`, `capture` | `374a06e` |
| 7 | `celim`, `cel_typed`, `cel_apply`, `cel_true` | `7242062` |
| 8 | the tables for ∗20 and ∗21 | `8d7c120`, `b0ab2dd`, `bad77fe`, `6bfd9b4`, `7597f73` |
| 9 | `p20_3`, `p21_3`, `need_red`, `m_3_iff`, `reflexivity_not_free` | `8d7c120`, `20064f1`, `bad77fe` |
| 11 | `two_exs`, `xtrace_taut`, `xtrace_911` | `8b53866` |
| 12 | `term_conservative` | `c460bd2` |

## 5. Suggested order of review

1. **`Classes.lean` §1**: does `celim` say what ∗20·01 and ∗21·01 say, with the scope PM intend?
   Everything on classes rests on it.
2. **Page images** in `PAGE-IMAGE-LIST.md`: pp. 184, 187, 188, 194, 198, 203, 213, 214, 216.
3. **`p20_3` and `p21_3`** (`Star20Printed.lean`) against pp. 203 and 214.
4. **`ASSUMPTION-REGISTER.csv`**: are the kinds right, above all where we write "convention" or
   "implicit practice"?
5. **`Star14Complete.lean`** against p. 188.
6. **`Coding.lean`, `Unrestricted.lean`**: result 1. The hardest proof here; errors would lie in the
   definitions (`MS`, `SO`), not in the steps.
7. **`ContractExists.lean`**: short, and independent of all the rest.
8. Samples from `STAR-14-ROUTES.csv`, `STAR-20-INVENTORY.csv` and `STAR-21-INVENTORY.csv`. "Exact"
   is our judgement; Lean does not check it.

## 6. Decisions for Jack and Codex

1. Is expression-based reducibility to stay the standard for ∗20 and ∗21? PM's use of ∗20·3 at compound
   ψ supports it; no sentence of PM states it.
2. Which of the two proofs should be primary where the printed one uses more than is needed?
3. Is the reading of ∗14·3 for a variable f acceptable (`STAR-14.md` §6)?
4. Next: the 25 missing routes of ∗20 and ∗21, classes of classes (∗20·08), or ∗22?
