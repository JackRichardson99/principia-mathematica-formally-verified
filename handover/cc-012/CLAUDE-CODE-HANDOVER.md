# Claude Code handover: CC-001 to CC-012

23 December 2026 · Claude (AI-assisted) · provisional, pending independent
review by Codex. Nothing here is merged, published or claimed as novel.

## Main results

1. **∗10 is derived in full at quantifier-free and at quantified matrices.**
   (Limits by calculus, route and evidence: `handover/cc-027/STAR-10-AUDIT-NOTE.md`.)
   Every numbered proposition has a Lean declaration, except the definitions
   ∗10·02·03 (written out) and the statements of significance
   ∗10·121·122·221 (typing). At quantifier-free matrices all are in `XTrace`.
2. **∗10·5 by its printed proof**, with no function variable, and also without
   Comp in the weaker calculus. Its converse is refuted with two individuals.
3. **Replacement of equivalents under quantifiers is derivable**, at any depth,
   without a new rule.
4. **∗10·1 at a compound term is valid but not derivable.** The missing schema
   is isolated for a decision.
5. **Unrestricted `Trace`, `XTrace` and `GTrace` are sound for `evalF`** at
   every conclusion that binds individuals only. This closes the soundness gap
   of the ∗9 proof copies.
6. **∗9 beyond elementary matrices:** compound 1 → 27 of 32 in `Trace`;
   quantified 0 → 28 of 32 in `GTrace`. The other four are ∗9·6 to ∗9·63,
   typing statements.

## Assignments

| Id | Result | Where |
| --- | --- | --- |
| CC-001 | Done. Dated corrections in 12 records; original wording kept | `HISTORICAL-PREMISE-CORRECTIONS.md` |
| CC-002 | Done, on transcription evidence except pp. 146, 155, 174 | `ACTUAL-TYPE-BOUNDARIES.md`; `Star11Boundary`, `Star12Boundary` |
| CC-003 | Done | `QUANTIFIER-CONGRUENCE.md`; `QuantKit`, `QuantReplace` |
| CC-004 | Done: replacement at any depth, six kinds of invalid replacement refuted | the same |
| CC-005 | Name-only form cannot be generalized; primitive isolated | `TermSpec` |
| CC-006 | Done; table below | `Star10Full`, `Star10Elementary` |
| CC-007 | Done, two proofs and countermodel | `S10.pm105_printed`, `S10.pm105`, `Quant.pm105_countermodel` |
| CC-008 | Done | `STAR-10-LEDGER.csv` |
| CC-009 | Compound done in `Trace`; quantified in `XTrace`/`GTrace`, open in `Trace` | `STAR-9-GENERALITY-MATRIX.csv`; `FormulaSubst`, `Star9Compound`, `Star9Quantified` |
| CC-010 | Done | `Bridge` |
| CC-011 | Local checks done; comparator only on GitHub | below |
| CC-012 | This folder | |

## CC-006: four entries against the printed text

| Entry | Printed | Lean | Calculi |
| --- | --- | --- | --- |
| ∗10·13 (p. 146) | rule; φx̂ and ψx̂ "take arguments of the same type"; Dem. from ∗9·61·62·63·131, ∗2·11, ∗3·01, ∗2·32, ∗9·12 | rule; the condition is that both matrices are bodies over one type, opened at one name. The steps are ∗3·2 and detachment twice; PM derives that line from ∗2·11 | `Trace` at quantifier-free matrices, `XTrace` and `GTrace` at all |
| ∗10·14 (p. 146) | by ∗10·1, ∗10·13, ∗3·47; "true whenever it is significant, but it is not always significant when its hypothesis is significant" | same route. In M2 one binder type is fixed for both matrices, so the case PM warns of cannot be written | `XTrace`, `GTrace`; not found in `Trace` |
| ∗10·24 (p. 149) | "This is ∗9·1" | the primitive proposition | all three, every matrix |
| ∗10·25 (p. 149) | ∗10·1·24 | same route in `XTrace`; a definitional route in `Trace` | `Trace` at quantifier-free matrices, `XTrace` and `GTrace` at all |

## CC-005 in brief

Read every quantifier over a chosen nonempty part of its type that contains the
values of the names. All three calculi stay sound under this reading
(`r_gtrace`). A function may carry a chosen individual out of the part, so
P(f a) can hold while no chosen x has Px. Hence φt ⊃ (∃x)φx and (x)φx ⊃ φt are
not derivable at t = f(a), and substitution of terms for names is not
admissible (`term_substitution_not_admissible`). `TTrace` adds the one schema and
is sound. **It is a proposal: no other module uses it.** The verified name-only
∗10·1 is unchanged.

## CC-010 in brief

The gap was not in the ∗9 derivations but in the semantics: `evalF` gives no
values to variables of some types, and `trace_unsound` exploits that. On
formulas that bind individuals only, `evalF` and the typed semantics agree
(`Bridge.agree`), and the typed semantics is sound for everything. So 26 ∗9
copies are true in every `evalF` model, models exist over every inhabited domain,
and some atoms are false (`evalF_nontrivial`). `trace_unsound` stays in place as
a control; `restriction_needed` shows its formula is of the excluded kind.

## Verification (CC-011)

At the commit that adds this file, whose Lean sources are those of `ff30b0c`:

| Check | Result |
| --- | --- |
| `lake build Solution Calculus Challenge` | success |
| 87 research modules compiled | 0 errors |
| `scripts/check_cc012.py` | 11 modules, 368 declarations, every axiom report matches |
| the same with one altered record | fails, as it should |
| CI run steps, locally | 79 of 82 pass |
| remaining 3 | sandbox install and `verify.sh` (comparator) not run here, no bubblewrap; the CC step was run directly, as above |
| `check_ledger.py`, 39 unit tests | pass |
| `semantic_regression.py --self-test` | pass, after four missing non-vacuity certificates it reported were added |

For the local CI run each module was compiled once and its output given to
every step that checks it. GitHub CI recompiles in each step.

Axioms: only `propext`, `Classical.choice`, `Quot.sound`, all from Lean itself.
No `sorry`, `admit`, new axiom or `native_decide`. No existing Lean statement
was changed; the premise correction touched one comment. `trace_unsound` and
the other controls are intact.

## Branch and ancestry

Branch `claude/wonderful-noether-6qdxbd`, proposed against
`research/generalized-logic`.

- That base (`3295c44`) is an ancestor.
- The branch merges the draft stacks of #181 (`f60cead`) and #183 with #182
  (`66418fb`), because this work needs both (`f983534`). **The diff therefore
  includes those unreviewed stacks.** Review them first.
- `research/quantified-logic` (`02a9846`) is not an ancestor. #171's change is
  there; the base has its counterpart from #172.
- Neither research branch, main, nor any other PR branch was modified.

## Deferred and revised assignments

- **Ramified orders: deferred.** #121 and `Research/M3/RamifiedTypes.lean`
  (CL-021) are preserved as they are. Also deferred: the order content of ∗9·6
  to ∗9·63 (CL-169), typical ambiguity as a mechanism (CL-042), ∗12·1.
- **CL-172's next step, an orders decision before ∗10·5: withdrawn.**
- **CL-176 to CL-193:** no definitions were found in this repository, its
  history, or its pull requests. The numbers are reserved, not reused; this
  programme uses CC numbers. If they are defined elsewhere, the register needs
  that text.

## For review, in order

1. `TermSpec.r_gtrace` and the two underivability theorems.
2. `Bridge.agree` and `gtrace_evalF`.
3. `FSubst.formula_subst`, with its side conditions `Ok`.
4. `Repl.sound` and `S10E.con_one`.
5. The *route* column of `STAR-10-LEDGER.csv` against the page. A printed passage
   by ∗10·1·11·21 or ∗10·11·27 is one derived rule here and is called "as
   printed". The column describes the `S10` proofs; the `S10E` versions may take
   other routes.
6. The two decisions in `OPEN-MATHEMATICAL-QUESTIONS.md`: a term form of ∗9·1,
   and comprehension.
