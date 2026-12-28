# Handover, CC-045 to CC-065

23 December 2026 · Claude (AI-assisted). **Everything here is provisional and
pending review by Codex. Nothing has been independently verified.** Draft PR #184;
nothing merged or published. M3 remains experimental. Checkpoint before this work:
`329404c`.

## Results

All concern our calculi, not PM's own system.

1. **"∗12·11 gives ∗12·1" depends on a choice PM did not make.** With bound
   variables of every order it holds (C = D). With PM's own restriction to
   predicative ones (p. 173) it fails when ∗12·11 is taken at function letters, and
   returns when it is taken at every expression.
2. **Reducibility for more than two arguments is new at each step.** In M3 arity k+1
   gives arity k; all arities up to k never give k+1. ∗12·1 and ∗12·11 do not give
   the three-place axiom.
3. **A does not prove ∗12·1 for functions of functions**, even with comprehension at
   all arities.
4. **∗13 is complete**, and its strength is exact. Seven propositions, counting
   ∗13·16, are equivalent to symmetry over A0; twelve, counting ∗13·101, are
   equivalent to ∗13·101 over A. The least that must be added for ∗13·101 is that
   agreement in predicative functions gives agreement at order n. It lies strictly
   between A and B.
5. **Comprehension and reducibility add no first-order theorem.** A0 and `GTrace` are
   complete for formulas that quantify over individuals only. Beyond those, A is
   not conservative over M2.
6. **Comprehension and reducibility are independent of each other.**
7. **Matrix or order?** Neither reading of "predicative" includes the other. With
   reducibility **at every number of arguments** (`RedN`) the strict matrix reading and
   the order reading prove the same theorems, in a well-formed context with enough names
   of every type. PM do not assume that much: they have ∗12·1 and ∗12·11 only, and on
   p. 174 decline the axiom for three or more variables. With those two alone the
   readings do **not** agree: PR #185 separates them at three arguments. The literal
   matrix reading already *contains* reducibility at every number of arguments, in any
   well-formed context. With enough names as well, it has exactly the theorems of the
   order reading with `RedN`.
8. **∗10·121** is right for types without orders. Its failure comes from orders, not
   from exact matching; cumulative typing makes it worse.
9. **`XTrace` = `GTrace`?** Still open, now reduced to one scheme.

## Corrections

- **26 December 2026, after review by Codex.** Result 7, decision 1, question 16 of
  `OPEN-MATHEMATICAL-QUESTIONS.md` and `PREDICATIVITY-AND-VARIABLES.md` said "with
  reducibility" without the number of arguments. They now say that every number is
  meant. The header comment of `MatrixPredicativity.lean` is corrected in the same way.
  No theorem or proof is changed. The separation cited is in PR #185, not on this branch:
  `Research/M3/Ternary.lean` there, general_separate for this calculus and
  expressions_separate for the historical one, both given a name of a predicative
  function of four individuals. They take the two axioms at all expressions, which
  includes function letters.
- **PM says which account of types it uses.** The Preface (p. viii) calls ∗12's
  account "stricter" and the one "assumed throughout the rest of the book". Our
  calculus follows the Introduction on "predicative". This was not noticed before.
- **C = D** was reported in CC-044 without the condition in result 1.
- **"Equivalent" needed proof.** The reversals show that each proposition of the
  second class gives ∗13·101. The proofs in the other direction used ∗12·1, not
  ∗13·101. `Star13Sufficiency.lean` supplies the missing half, for both classes.
- **∗13·192.** The printed proof turns b = c into c = b without citing ∗13·16
  (`star13_192_printed`). It can be avoided (`star13_192`).
- **∗13·21, ∗13·22.** The printed steps apply ∗13·191 and ∗13·195 to an expression
  above the predicative order, so they ask for ∗12·1 even when φ is predicative
  (`printed_step_order`).

## Assignments

| | Status | Commit | Where |
|---|---|---|---|
| CC-045 | done | this file's | `VERIFICATION-BASELINE.md` |
| CC-046, 047 | done | `57ff14a` | `PREDICATIVITY-AND-VARIABLES.md` §§1–3 |
| CC-048 to 050 | done; conservativity of A over its fragment open | `9a6c11c` | the same, §§4–6 |
| CC-051 | done | `a5bc901`, `1ae8355` | `STRENGTH-AND-ARITY.md` §1 |
| CC-052 | done | `55a830f` | §2 |
| CC-053 | done, except arguments built from propositions alone | `b792219` | §3 |
| CC-054 | done | `7bcd5e6`, `55a830f` | §4 |
| CC-055 | done by the same author; one separation has a single route | `b61a87b` | `COUNTERMODEL-AUDIT.md` |
| CC-056 | done | `7a548c8` | `Star13Complete.lean` |
| CC-057, 058 | done | `aba8a23`, `2752b71` | `STAR-13-STRENGTH.csv` |
| CC-059 | done; two differences from PM recorded | — | `TYPICAL-AMBIGUITY-AUDIT.md` §§1–2 |
| CC-060 | done | `a62a28b` | §3 |
| CC-061 | done for first-order formulas; the rest partly | `1ae8355`, `8f6b29f` | `CONSERVATIVITY.md` §§1–3 |
| CC-062 | **all four questions stay open**; one is reduced | `42c9eb4` | §4 |
| CC-063 | partly: Church's extract only; several works unread | — | `LITERATURE-REVIEW.md` |
| CC-064 | draft written; private, not in this repository | — | with Jack |
| CC-065 | this directory | | |

## Files

New Lean, `Research/M3`: `Symmetry`, `HigherArity`, `Lowering`,
`MatrixPredicativity`, `RestrictedVariables`, `Star13Complete`, `Star13Strength`,
`Star13Sufficiency`, `SameType`, `FirstOrder`, `FirstOrderM2`, `Minimal`,
`ModelAudit`, `XTraceQuestion`. 354 theorems, listed with their axioms in
`VERIFIED-DECLARATIONS.csv`. **No existing Lean file was changed.**

Changed: `scripts/check_cc012.py` (one more record), `scripts/ramified_regression.py`
(four more controls), `scripts/check_handover_names.py` (new), the CI job
"Quantifier and ramified calculi" (one more directory, one more step). No check was
removed or weakened.

## Principal theorems

| Claim | Theorem |
|---|---|
| Closed form of eight separations | `closed_separations` |
| Arity | `arity_strict`, `D_not_ternary`, `lower` |
| Functions of functions | `A_not_redN` |
| Predicative binders | `restricted_independent`, `unrestricted_proves_more`, `schematic_descends` |
| Matrix and order | `matrix_strict`, `strict_with_reducibility`, `literal_is_reducibility` |
| ∗13 | `star13_192`, `star13_21`, `star13_22`, `second_class`, `subst_iff_degree` |
| First-order | `fo_complete`, `fo_conservative`, `four_agree`, `not_conservative_M2` |
| Independence | `reducibility_not_comprehension` |
| ∗10·121 | `same_type`, `cumulative_fails_wider` |
| `XTrace` | `xtrace_forms` |

## Recommended order of review

1. **`sat` and `r_sound`** (`RamifiedCalculus.lean`). Every underivability result
   rests on them.
2. **Definitions in the statements**: `CompN`, `RedN` (`Symmetry.lean`); `PBound`,
   `HTrace`, `HComp`, `HRed` (`RestrictedVariables.lean`); `MatComp`, `LitComp`; `FO`.
   Do they say what the prose says?
3. **`closed_separations`** (`ModelAudit.lean`): the claims with no hypothesis.
4. **`arity_strict`** (`HigherArity.lean`): the longest model. Start at
   `homogeneous`, then `hyp_comp`, `hyp_red`.
5. **`restricted_independent`**: short, with the largest historical consequence.
6. **`fo_complete`** and **`four_agree`**.
7. **∗13**: `Star13Complete.lean` against pp. 178–180, then
   `STAR-13-STRENGTH.csv`.

## Decisions for Jack and Codex

1. **Does ∗12's account replace the order reading?** The Preface favours it. With
   reducibility at every number of arguments the strict matrix reading proves the same
   theorems (result 7). Without reducibility, or with PM's ∗12·1 and ∗12·11 only, it
   proves less.
2. **Should the fragment with predicative binders become the historical baseline**,
   and M3 its extension?
3. **Is ∗12·11 meant for function letters or for all expressions?**
4. **∗14 and after:** cite ∗12·1, or the weaker ∗13·101?

## Limits

- The countermodels are extensional. Nothing is known about principles that would
  separate coextensive functions.
- The wording of ∗13 and of the Preface comes from the transcription; no page image
  was inspected.
- Many theorems assume a context with enough names of each type (`Rich`, `Sup`).
- The second derivations of CC-055 come from the same author and share the truth
  definition.
