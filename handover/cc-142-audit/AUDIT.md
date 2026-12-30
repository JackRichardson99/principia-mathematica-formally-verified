# The routes of ∗22 under the approved standard

26 December 2026 · Claude (AI-assisted) · provisional. Codex has reviewed a part of these records since, on 29 December.
**Nothing here has been independently verified.** Jack approved the six classes of CC-126 with amendments on
26 December 2026, after Codex's review. The amended wording is version 2.1,
`handover/fidelity-standard/STANDARD.md` on branch "claude/route-standard-v2" (draft PR #202, commit `077a3ee`), and had not itself
been reviewed when this was written. It is version 2.3 now, and Codex has reviewed it. This page applies it to all 72 propositions of ∗22, one by one. PRs #195 and #198 are left as they
were, and their tables keep their meaning.

## 1. Result

| Local class | Routes | |
|---|---|---|
| EXACT | 58 | 14 on printed lines, 44 on references alone |
| EXACT-ANALOGUE | 4 | ∗22·391 ·392 ·621 ·69 |
| RECONSTRUCTED | 2 | ∗22·84 ·85 |
| PARTIAL | 8 | ∗22·32 ·43 ·48 ·49 ·54 ·55 ·6 ·94 |

**No route changed its local class.** The six that turned on whether an uncited ∗10 step is allowed (∗22·39 ·391 ·392
·58 ·62 ·621) meet the five conditions and keep theirs. The seven that turned on an uncited ∗20·43 are settled by Jack's
decision T4.1 (§4).

**The inherited class is much weaker**, and there are two figures for it:

| Of the 58 EXACT routes | inherit PARTIAL | inherit EXACT | inherit nothing that has a class |
|---|---|---|---|
| by the printed citations, as the standard has it | 30 | 6 | 22 |
| with the references that PM say they leave out | **52** | 2 | 4 |

The second says more. From ∗22·551 on PM often print a proposition of ∗4 only, though by their own account ∗22·33·34·35 and ∗20·43 are used
as well, and then the first figure is "none". All of the 52 but ∗22·47, which rests on ∗22·43, go back to ∗20·13 and ∗20·14. Only
∗22·1, ·4, ·42, ·44, ·441 and ·46 rest on nothing PARTIAL in either way. So "∗22·68 is EXACT" is about its own demonstration, and should not be said
without "inherits PARTIAL".

## 2. Files

| File | Contents |
|---|---|
| `ROUTE-CLASSES.csv` | all of ∗22 in one table, with the columns of the standard and four more (§5) |
| `TACIT-STEPS.csv` | the 30 uncited quantifier steps (25 until 29 December 2026, see §3), each with the print before and after, the rule and the Lean lemma |
| `T4-STEPS.csv` | every reference that PM say they leave out, in 29 routes: what it does, the Lean lemma, PM's authority, page and scope |
| `CONCORDANCE.csv` | each printed line beside the Lean statement of it; one row where there is only a bracket |
| `Star22Audit.lean` | the identities by which a citation is discharged by definition |

## 3. What was checked

**Uncited quantifier steps.** Every one is by T3-01, T3-06, T3-07 or T3-10 of list T3-1.0. 14 are in PM. The other 11 are ours,
since a real variable x of PM is bound in Lean, and PM's own step is only a detachment.

1. *The print determines it.* Both sides are in the table. In all 14 the step is a generalization before a proposition that has
   "(x)" in its hypothesis or in its definition, or passes along ∗22·33 or ·34 under "(x)", or turns an equivalence round.
2. *Side conditions.* They are hypotheses of the lemmas, so Lean has checked them.
3. *No existence.* None of the four rules brings one in. ∗22·351 uses ∗10·251, but cites it.
4. *No further premiss.* The lemmas have none. In the six routes that turn an equation round, only `sm_symm` is the T3 step;
   the passage between = and ≡ₓ before and after it is ∗20·43, which is a matter for T4.1.
5. *Named.* In the table.

**Added on 29 December 2026.** ∗10·413 ends in "φx ⊃ ψx .≡ₓ. χx ⊃ θx" (p. 154), and the last lines of ∗22·45 and ∗22·59 have "≡" between the closed expressions. The step between is ∗10·271, by T3-07. `n10_413` makes it together with ∗10·413, and the table did not say so. It has now two rows more, both PM's.
The conditions are met as for ∗22·43, and no class changes. The figures 25 and 14 in this section are from before, and are now 27 and 16.

**And after Codex's review of the same day:** `p22_45`, `p22_551` and `p22_59` use `sm_refl` for the side that does not change. That is ∗4·2 and then ∗10·11, so T3-01, and it was not in the table. ∗10·413 and ∗10·411 have "≡ₓ" in both hypotheses, so the step is one that the printed reference asks for.
Three rows are added; no class changes. The figures are now 30 and 19. The only other route of ∗22 with `sm_refl` is ∗22·43, where it is part of the T3-07 step already in the table, ∗10·11·271.

`lines`, `lines_imp` and `n10_413` are not named in the list. They are made of `necN`, `kN` and `under2`, which are.
From ∗22·63 on, steps with ∗10 are under PM's own notice (p. 223) and so under T4. They are named in the column
"tacit_steps" of the classes and not in the table of T3.

**Change of scope.** The quantifier steps inside it in ∗22·54, ·55, ·6 and ·94 are not counted as T3. Those routes are PARTIAL
because of it.

**Exchanges of quantifiers.** None in ∗22.

**Discharged by definition.** Seven routes have such a citation. It stands in "printed_citations", since PM print it, but is not
an invocation of the theorem.

| Route | Citation | Lean |
|---|---|---|
| ∗22·4 ·45 ·59 | ∗22·1 | `d22_1` |
| ∗22·32 ·33 | ∗22·2 | `d22_2`, `d22_33` |
| ∗22·34 | ∗22·3 | `d22_3`, `d22_34` |
| ∗22·35 | ∗22·31 | `d22_31`, `d22_35` |

∗20·3 in ∗22·33, ·34, ·35, ·39 and ∗20·6 in ∗22·95 are **not** of this kind. They are used, under other names: ∗20·3 is the
hypothesis `Three`, supplied by `three_1` and `three_2`, and ∗20·6 is `c20_6`, proved again there for any formula.

## 4. Settled: an uncited ∗20·43 that puts one class for an equal one (T4.1)

Jack decided on 26 December 2026, after Codex's review, that T4 "may cover reversing, joining or transporting class equations through an
explicit derivation using ∗20·43 and the applicable authorized ∗10 transformations", and only where the step is
demonstrably reducible to those. ∗22·632, ·633, ·64, ·65, ·811, ·87 and ·92 keep EXACT, provisionally, and ∗22·85 keeps RECONSTRUCTED.

| Routes | What the equation is made to do | Derivation | Lean |
|---|---|---|---|
| ·633 ·87, and ·85 | turned round | ∗20·43, ∗10·32, ∗20·43 | `eq_turn` |
| ·92 | turned round, and joined to another | the same; then ∗20·43 at both, ∗10·301, ∗20·43 | `eq_turn`, `eq_join` |
| ·632 ·811 | turned round, and used beside ⊂ | the same; and ∗20·43, ∗10·11·27 | `eq_turn`, `eq_subR`, `eq_subL` |
| ·64 ·65 | used beside ⊂ | ∗20·43, ∗10·11·27 | `eq_subL`, `eq_subR` |

*Reducible.* The proofs of the four lemmas use `c20_43`, which is ∗20·43, and `sm_symm`, `sm_trans` or `lines_two`, which are ∗10·32, ·301 and
·11·27, and tautologies. Nothing else about identity comes in except through ∗20·43 itself.

*Authority.* For ∗20·43 the notice of p. 221, after ∗22·52, with no end stated. For ∗10 the notice of pp. 222–223, for ∗22·63 and the later
propositions of ∗22. All eight routes come after both.

*Limits.* This is no waiver for ∗20·21, ∗20·22, ∗22·54, ∗22·55, for putting identicals for one another at will, or for uncited reasoning
about identity elsewhere in PM. None of the four is used in the eight routes.

*A correction.* The table of PR #198 names ∗10·413 for the use beside ⊂. The Lean proof goes by ∗10·11·27. ∗10·413 would serve as well.

## 5. Columns that are ours

- **"inherited_class_with_omitted"** and **"inherits_with_omitted"** follow the references that PM say they leave out (T4) as well as the
  printed ones. "inherited_class" and "inherits" follow the printed ones only, as in the tables of ∗14, ∗20 and ∗21, where the two
  figures would be the same.
- **"premisses_on_route"** and **"premisses_enough"** are carried over from #195 and #198.

The classes of ∗14, ∗20 and ∗21 are those of `handover/fidelity-standard/ROUTE-CLASSES.csv` in PR #202. Numbers before ∗14 have no class and
are not listed as unaudited; nor are definitions. ∗20·6, which ∗22·95 cites, was unaudited then. It is EXACT since 27 December (PR #213) and rests on no PARTIAL route, so the entry of ∗22·95 no longer names it, and its inherited class stays PARTIAL. The four routes "as in" another name their model
in "printed_citations", so that the citations of the model are followed too. The inherited classes were computed a second time by the code of
"scripts/check_fidelity_tables.py" of that PR, over the 199 routes of the four numbers together, with the same result. That check is not
in the workflow here, since the other table is not in this stack.

## 6. Checks

Seven new theorems, all by "rfl", without axioms (`VERIFIED-DECLARATIONS.csv`). No proof of #195 or #198 is changed. No `sorry`, `admit` or
new axiom. The commands are those of `handover/cc-142/PILOT.md` §6. `check_cc012.py`, `check_handover_names.py`
and the check of hashes in the workflow cover this directory too; no check was removed or relaxed.

## 7. For review

1. Are the derivations of §4 within T4.1?
2. Which of the two inherited figures should be quoted (§1)?
3. The 19 steps that are PM's in `TACIT-STEPS.csv`, first ∗22·551 and ∗22·62. The other 11 are ours. (14 and 11 until 29 December 2026: §3.)
4. A second reader for ∗22·84 and ·85 (p. 224).
