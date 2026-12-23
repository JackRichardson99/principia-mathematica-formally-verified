# Section B implementation ledger (CL-018)

Provisional, pending Codex's review. This ledger records what `Research/M2/SectionB.lean` (as on #107, 109d89a) implements for ∗9 and what it cites. It does not check any citation against the printed pages: the page images were not reachable from the session that made it (Wikisource refused, and the stored Project Gutenberg text ends before Section A).

## Files

- `section-b-ledger.csv`: one row per top-level declaration and per `Trace` constructor (321 rows: 140 theorems, 133 abbreviations, 18 definitions, 8 structures, 7 inductive types, 15 `Trace` constructors). Columns: line, kind, declaration, PM numbers cited by the comment directly above or by a `pmNNN` name, the number implied by a `Scope9NN` namespace, pages cited, `#print axioms` result, and the first 200 characters of the comment.
- `section-b-citations.csv`: every PM number written anywhere in the file (28 numbers), with the lines and namespaces that cite it.
- `section_b_ledger.py`: regenerates both. CI regenerates them from the source and from that run's axiom lines, and fails on any difference.

Regenerate locally with `lake env lean Research/M2/SectionB.lean > section-b.log`, then `python3 Research/M2/section_b_ledger.py section-b.log` and `python3 Research/M2/section_b_ledger.py --by-number`.

## What the ledger shows

- 117 declarations have `#print axioms` lines and all 117 report no axioms. The other 204 rows are abbreviations, definitions, constructors and helper theorems that the file does not print.
- 224 rows are tied to a PM number by a comment, a name or a namespace. Namespaces cover ∗9·21, ∗9·22, ∗9·25, ∗9·3, ∗9·31, ∗9·32, ∗9·34, ∗9·36, ∗9·4 and ∗9·5.
- Binding requirements in force: `BodyAt` (one open binder of the stated type), `Occurs` and `Independent` (the ∗9·13 side condition on hypotheses), `Fits911` (both instances from one body), and the `AtStep` cases `bothUniv`/`bothExist`, which the file keeps separate from elementary `Expands` because ∗9·3 and ∗9·31 apply ∗9·03 and ∗9·05 with a quantified right operand.
- Type requirements: simple types only (`Ty.ind`, `Ty.prop`, arrows). No order, ramification or reducibility appears; CL-021 must add these without changing this file's simple-type checks.

## Discrepancies found by the ledger (recorded, not corrected)

1. The comments "∗1·3 (Add), elementary inputs only." and "First-edition ∗1·5, p. 101. The third operand stays on the right." both stand above the `Trace.pm16` constructor, whose statement is the ∗1·6 (Sum) form. Read by position they describe `pm16`; read by content they appear to belong to `pm13` and `pm15`. The Lean statements themselves are unaffected.
2. ∗9·501, ∗9·32, ∗9·34 to ∗9·371 and ∗9·41 to ∗9·421 are named in commit subjects on the M2 stack but not written as numbers in the file; the file ties them only through namespaces (`Scope932`, `Scope934`, `Scope936`, `Scope94`, `Scope95`) or not at all (∗9·501 is `target95 exist` inside `Scope95`). A reviewer reading the file alone cannot find ∗9·501.
3. 53 theorems carry no PM tie at all. Most are infrastructure (renaming, scope, typing lemmas); a reviewer should confirm none of them is meant as a numbered proposition.

## Not done

Statements were not transcribed or compared with the printed ∗9 text, and no proposition past ∗9·501 was added (CL-020), because the printed pages are not reachable here.
