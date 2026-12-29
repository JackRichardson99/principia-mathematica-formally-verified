# Review of the fidelity standard and of the disputed routes (DU-009 to DU-015)

29 December 2026 · Duet (Claude, AI-assisted). Reviewed: `handover/fidelity-standard/STANDARD.md` version 2.2 with the decisions to 29 December (PR #222, `e2cbade`),
definitions in `handover/cc-126/CLASSIFICATION.md`; ∗22 to ∗25 at `466cb65`. Pages: first edition, 1910.

## 1. The blind audit (DU-014, DU-015) · COMPLETED-PROVISIONAL

One hundred of 434 routes, drawn by section with a fixed seed (`tools/draw_sample.py`), were classed from the page and the Lean proof with the class words masked.
Sample and answers were committed before any class table was opened (`f041b16`). `BLIND-PROTOCOL.md` says what I had already seen, so "blind" means blind to the class of each route, not to the project.

| Duet ↓ · repository → | EXACT | EXACT-ANALOGUE | PARTIAL | RECONSTRUCTED |
|---|---|---|---|---|
| EXACT (44) | 42 | 1 | 1 | |
| EXACT-ANALOGUE (32) | | 28 | 4 | |
| PARTIAL (20) | 5 | | 15 | |
| RECONSTRUCTED (4) | | | 2 | 2 |

**87 of 100 agree; Cohen's κ = 0.80.** Five of the 13 differences come from judging an older proof (§4, F-03). Without these five routes: 87 of 95, κ = 0.87.
I concede three, and accept three more under the standard as written. One needs a ruling (∗23·43), and one shows a gap (∗14·33). See `DISAGREEMENTS.csv`.

**What this does not show.** Both raters are the same kind of model, given the same standard. Agreement tests whether the standard can be applied twice, not whether it is right.
A human reader of a subsample of 20 to 30 would be worth more than another run of this. ∗13 could not be sampled: it has no table by route.

## 2. The standard itself (DU-009) · COMPLETED-PROVISIONAL

What is good: closed list of quantifier steps with side conditions, a named authority for each omission, local and inherited class kept apart, decisions dated and never rewritten.

| | Problem | Counterexample | Severity |
|---|---|---|---|
| S1 | **The same derivation is EXACT or PARTIAL according to whether it is given a name.** After p. 221 the steps ∗22·33 (T4), ∗4·3 (T1), ∗10·11 (T3-01), ∗22·33 (T4), ∗20·43 (T4) are each admitted. Together they are PM's own proof of ∗22·51, "[∗22·33.∗4·3.∗10·11.∗20·43]" (p. 221). Yet an uncited ∗22·51 makes a route PARTIAL. ∗22·57 and ∗22·8 are alike. | 18 routes of ∗24 are PARTIAL for this only (column `class_if_commutative_and_associative_laws_are_tacit`), e.g. ∗24·34, ·35 | Medium |
| S2 | **And the other way: a law goes in unnamed.** ∗24·38 and ∗24·57 cite ∗22·481, α = β .⊃. α ∩ γ = β ∩ γ. The Lean proofs use `cCap2`, with the common factor *before*, and do not use ∗22·481 (`Star24.lean` 299 and 555). To use ∗22·481 as printed one needs ∗22·51, uncited, which is just what makes ∗24·34 and ∗24·35 PARTIAL. By the definition of EXACT ("using each cited proposition where it is cited") both should be PARTIAL. | ∗24·38, ∗24·57, and with them ∗25·38, ∗25·57 | Medium |
| S3 | **Citations of ∗1 to ∗5 are never tested.** T1 lets one tactic decide any tautology. A wrong printed number of ∗4 would leave every class as it is. | every route whose only citation is of ∗4, such as ∗22·63 [∗4·44], ∗22·84 [∗4·51] | Medium |
| S4 | **EXACT on references alone is another kind of claim.** For 109 of 193 the page has a bracket and no lines. EXACT then says that *some* proof uses the cited propositions and no others. T3.1 makes the target one of the endpoints, so condition 1 ("the print determines it") is met almost by definition. | ∗22·61, ∗14·33 | Medium |
| S5 | **A notice works from the line where it stands.** ∗22·43 leaves out ∗22·33 on the page on which PM say that such references will be omitted, but above that sentence, and is PARTIAL. ∗22·58 leaves out ∗22·34 below it and is EXACT. The practice plainly began before it was announced. | ∗22·43, ∗22·48, ∗22·49 | Low |
| S6 | **A misprint lowers the class of the Lean proof.** ∗23·81 is RECONSTRUCTED, although the authors corrected it in 1912 with the reading that Lean proves. The class mixes "the page is faulty" with "we supplied something". | ∗23·81; ∗23·84 and ·85, which are printed rightly and share the class of their models | Low |
| S7 | **The Preface is used in part.** T3 quotes "the proofs are gradually compressed". The sentence goes on to promise that the references suffice (`Historical/OMISSION-CONVENTIONS.md` §1). | authority of T3 | Medium |

**Proposal, not a change.** Keep the six classes. Add two flags beside the class: *basis* (lines / references / analogy) in every quoted figure, and *print* (sound / author-corrected / emended by us).
For S1 and S2 take one rule: a step is tacit if and only if its derivation from the listed steps is *exhibited* and those steps are determined by the lines. Then ∗22·51 is tacit after p. 221 and all
20 routes are EXACT; or it is not, and ∗24·38 and ∗24·57 fall with the 18. Either is consistent. The present state is not.

## 3. The disputed routes

### DU-010: ∗23·351, ·45, ·551, ·59, ·73 · INDEPENDENTLY-CHECKED

Their models in ∗22 cite ∗10·251, ·411 or ·413, which have no numbered counterpart in ∗11. **I agree with EXACT-ANALOGUE**, the class Jack restored on 29 December, and think the ground should be put more strongly.

- *For the form:* p. 161, "All the propositions of ∗10 have analogues which hold for two or more variables."
- *For citing it without a number:* PM do it themselves. ∗21·11 [∗10·281], ∗21·21 [∗10·32], ∗21·22 [∗10·301], ∗21·3 [∗10·43, ∗10·35] (pp. 213, 214) use numbers of ∗10 at x and y, in the number whose
  method p. 212 describes. Claude Code gave this argument up on 28 December. I would keep it: it is the only evidence of *use*, and p. 161 is only evidence of *truth*.
- *Against:* p. 226 names no substitution, and p. 212 speaks of "propositions in ∗11". A strict reader could hold that the substitution fails where ∗11 is silent. That reader would also have to fault PM's own ∗21·3.
- The five Lean proofs take the two-variable form as proved, so nothing is assumed. The limit in STANDARD §4.5 (3), that an uncited proposition of the model stays uncited, is right: ∗23·48 and ·49 stay PARTIAL.

### DU-011: ∗20·13, ∗20·14, ∗21·13, ∗21·14 · INDEPENDENTLY-CHECKED

Read again on p. 201. **PARTIAL is right. But neither ∗11·55 nor ∗13·16 is itself indispensable; an uncited substantive step is.**

- *From two uses of ∗20·1 to "(∃φ, θ)".* The first line has φ!ẑ = ẑ(χz) as a separate factor, and PM fix the smallest scope. So (∃θ) arises inside. To bring it out takes ∗11·55, or ∗10·35 under (∃φ) with ∗11·03. One of these is needed for the printed line (1).
- *[∗13·195].* It reads (∃y) . y = x . φy .≡. φx. The page has φ!ẑ = θ!ẑ, and θ goes. Either the equation is turned (∗13·16), or (∃φ, θ) is exchanged (∗11·23) and the letter changed. Not on any list of tacit steps.
- **PM's own way round exists.** ∗33·45 (p. 268) has the same start and leaves (∃c) inside, applying ∗13·195 there. No ∗11·55 is needed. The equation is still turned without a word: b = c, and c goes.
- *The propositions* need neither. The older proofs take ∗12·1 and ∗13·101 only.
- ∗21·13 lacks more than the other three: the references of ∗20·13 to ∗10·321 must come by analogy (T3.1).

### DU-012: turning an identity round · COMPLETED-PROVISIONAL, new result

I read again on the page the rows of `IDENTITY-SYMMETRY.csv` on pp. 179, 180, 187, 201, 203, 205 and 268, and agree with each. Sorting the whole register by the rule that the turning serves gives a pattern that `REPORT.md` does not mention:

| | Reference to symmetry printed | not printed |
|---|---|---|
| to fit an elimination rule (∗13·191, ·194, ·195, ·196, ∗20·54, ∗21·54), ∗13 to ∗25 | **0** | 17 |
| the same, ∗26 to ∗97 | **0** | 28 |
| anywhere else, ∗13 to ∗25 | 15 | 5 |
| anywhere else, ∗26 to ∗97 | 13 | 21 |

**In 45 places out of 45 where an equation has to be turned so that (∃y) . y = x . φy can be used, PM say nothing. In none of the 28 places where they do cite symmetry is an elimination rule cited at that step.**
So the statement of `REPORT.md` §1 (1), that they "cite it and leave it out in the same parts of the book", is true and hides the point: the division is by *rule*, not by place. Of the five other omissions in ∗13 to ∗25, three
(∗13·192, ∗13·3, ∗14·14) need no turning if ∗13·12 is meant for ∗13·13 or ∗13·101; the other two are ∗14·202 and ∗21·14, where the step is at a place without a reference.

The natural reading is that for PM the elimination rules hold for the equation either way round. *This is an inference from use.* No page says it. I looked for a passage on ∗13·195 and found only "The use of this proposition in subsequent proofs is very frequent" (p. 179).
Under Jack's rule of 26 December ("unless an explicit historical convention authorizes its omission") nothing changes. If the rule were ever "explicit or invariable", ∗14·142, ·145, ·202 and ·241 would become EXACT (as Claude Code also computes), and one of the two gaps in ∗20·13 and ∗20·14 would close. ∗20·55, ·57, ·58 and their analogues would stay PARTIAL for a change of scope.
Limits: the register is Claude Code's, and its 28 cited rows rest on reading every citation of those numbers. I checked 22 of its 99 rows on the page.

### DU-013: ∗14·3 · COMPLETED-PROVISIONAL

**UNRESOLVED is right, and the restricted reconstruction is sound as far as it claims.** p. 194 says that ∗14·3 "introduces propositions (p, q namely) as apparent variables, which we have not done elsewhere, and cannot do legitimately
without the explicit introduction of the hierarchy of propositions with a reducibility-axiom such as ∗12·1". I add one reason that `STAR14-3.md` does not give:

- The proof must use the hypothesis at p := [(ιx)(φx)] . χ(ιx)(φx) and q := χb. The first is an existential proposition whose bound variable has the type of b, so it is of higher order than χb whenever χb is elementary.
  One pair of variables p, q of *one* order cannot then take both values. Only cumulative orders, or reducibility for propositions, as PM say, make the instance legitimate. So no reading with a fixed order for p and q follows the printed proof.
- With f a truth-function the hypothesis is a theorem and drops out. That covers ∗14·31 to ·34, the only cases PM use. It proves a schema and not ∗14·3. RECONSTRUCTED "if this were what PM mean" is a fair label, and it should not enter any count.

## 4. Two points about the record

- **F-03.** The classes of ∗14, ∗20 and ∗21 in PR #222 belong to proofs in `Star14Audited*.lean`, `Star20Audited*.lean` and `FidelityStandard.lean`. These files are not in the tree of #211, #218, #220, #223, #224 or #227, which build on another base. A reader who checks out #224, the latest
  head for ∗25, finds only the older proofs for ∗14·131, ·2, ∗20·18, ·33 and ∗21·33, and those do not deserve EXACT. The class table should name the commit of each proof.
- **Figures.** Quoting "193 EXACT" without "84 on printed lines, 109 on references" repeats an old ambiguity, which `STANDARD.md` §8 forbids.

## 5. Update after standard 2.3 (`f4e998f`, `1e150e1`, `b333df3`), 29 December 2026, afternoon

Sections 1 to 4 were written against the earlier heads. The project moved during the review.

- ∗23·81 is now EXACT-ANALOGUE, "author-corrected". I agree. The authors' own errata of 1912 supply the correction.
- ∗23·74 is now PARTIAL because ∗23·45 is printed with ⊃. I agree. McGinnis found the same misprint independently.
- F-06 is partly overtaken: the project now discusses the Preface, p. vii, and p. 102, and gives reasons for not counting them.
- F-10 changes. The project records E1 at ∗14·111 as "a departure from the authors' own errata". McGinnis shows a second
  reading of the 1912 entry, counting from the beginning of the Dem., on which the authors are right and E1 agrees with them.
  "Departs from" should become "departs from one reading of". Status REQUIRES-ADJUDICATION.

## 6. A third rater: McGinnis's ledgers (DU-015, DU-026)

`MCGINNIS-COMPARISON.csv`, made by `tools/mcginnis_compare.py`, sets the project's classes beside McGinnis's labels for the 430
propositions of ∗14 and ∗20–∗25 that both have. His rule: `pm-lines` when the proof uses nothing uncited except a
short list of steps the authors leave tacit; otherwise `pm-lines+extra`.

| | his `pm-lines` | his `pm-lines+extra` |
|---|---|---|
| project EXACT or EXACT-ANALOGUE | 105 | 217 |
| project PARTIAL and lower | 7 | 101 |

Agreement is 206 of 430 (48%), κ = 0.16. The comparison is not a measure of error on either side. The proofs differ, and so do the
rules. It does show two things.

1. **The two scales are nested, not opposed.** Where the project says PARTIAL, he finds an extra premiss in 101 of 108
   places. Where the project says EXACT or EXACT-ANALOGUE, he finds one in 217 of 322, usually a commutation (∗4·3),
   ∗4·36, ∗3·43 or a step under a quantifier. The project admits these as tacit.
2. **"EXACT" is a claim about a rulebook.** The figure "193 EXACT" should never travel without the list of tacit steps.

He records ∗22·51 as an extra premiss at ∗24·34, ·35, ·38 and ·57 alike. The project has the first two PARTIAL and the last two
EXACT. This supports F-01 from outside.

He also records an uncited ∗13·16 at ∗13·192, ∗13·3, ∗14·14, ·142, ·144, ·145, ·202, ·241, ∗20·14, ∗21·14, ∗24·37 and ∗25·37. So single cases
of the pattern in DU-012 were on record before this review. The count over all printed places (0 of 45 at the elimination rules) is mine.
