# What PM say they leave out (DU-006, DU-007)

29 December 2026 · Duet (Claude, AI-assisted). Independent of Codex's review; not checked by a second person.
Pages are those of the first edition, 1910 (Michigan copy, leaf = page + 22), read as images unless marked.
The repository's own list is `handover/omissions/NOTICES.csv` (N01 to N30, PR #222, `e2cbade`).

**Status.** DU-006 INDEPENDENTLY-CHECKED. DU-007 COMPLETED-PROVISIONAL (see §5 for what the sweep cannot show).

## 1. Findings

1. **PM do state a general policy, and the repository's study of conventions misses it (Medium).** Preface, p. vii:

   > The proofs of the earliest propositions are given without the omission of any step, but as the work proceeds the
   > proofs are gradually compressed, retaining however sufficient detail to enable the reader by the help of the
   > references to reconstruct proofs in which no step is omitted.

   `CONVENTIONS.md` (PR #222) answers "Not as one general convention", and says that the Introduction was not
   searched; the Preface is not mentioned and is not in `NOTICES.csv`. Yet `handover/cc-126/CLASSIFICATION.md` line 30
   quotes the middle of that very sentence, "the proofs are gradually compressed" (Preface), as authority for T3.
2. **The sentence cuts both ways, and should be quoted whole.** Its first half permits compression without a list of
   names. Its second half promises that the *references* are enough. A step that needs a proposition nobody cites is
   then compression that breaks the promise. So the Preface gives no licence for an uncited ∗13·16 or ∗11·55. It gives
   a reason, in the authors' words, to call such a route incomplete.
3. **The four notices of DU-006 are of four different kinds** (§2). Only p. 221 is about leaving out a *reference*.
   p. 161 is about a proposition not *stated*, pp. 212 and 226 about proofs not *given*.
4. **I confirm the 30 notices.** Searching the second edition for "omitted" (13 hits), "tacit" (4) and "analogous" (63)
   brought up no further notice that names a reference. I add nine passages of other kinds (§3).
5. **No passage names ∗13·16, ∗11·55, or the commutative and associative laws ∗22·51·52·57·7.** I agree with the repository.

## 2. DU-006: pages 161, 212, 221, 226

| Page | Words | What is left out | Where it reaches | What it does not say |
|---|---|---|---|---|
| 161, after ∗11·27 | "All the propositions of ∗10 have analogues which hold for two or more variables. The more important of these are proved in what follows." | the *statement* of the less important analogues | the text says "all the propositions of ∗10" and "two or more variables" | that a proof may use an unstated one, and under which number |
| 212, summary of ∗21 | "The proofs of the propositions of this number are usually omitted, since they are exactly analogous to those of ∗20, merely substituting ∗12·11 for ∗12·1, and propositions in ∗11 for propositions in ∗10." | the *proofs* of ∗21 | ∗21; "usually" | that ∗11 has every proposition needed |
| 221, after ∗22·52 | "References to ∗22·33·34·35 and to ∗20·43 will in future often be omitted." | four *references* | from there on; "often" | anything about ∗21·43, ∗23·33·34·35, or the laws just proved in the same paragraph |
| 226, summary of ∗23 | "Proofs will be omitted in the present number, as they are precisely analogous to those of analogous propositions in ∗22." | the *proofs* of ∗23 | ∗23 | how the references of ∗22 are to be changed |

**How they fit together.** Page 226 sends the reader to the proofs of ∗22. Those proofs already leave out the four
references of p. 221, from ∗22·53 on, and use propositions of ∗10. To carry them over one puts (x, y) for x, which is
the substitution p. 212 describes. If ∗11 states the two-variable form, p. 212 names it. If ∗11 does not, p. 161 says
that the form holds. So the chain p. 226 → p. 212 → p. 161 supplies the *truth* of what is needed at each step. What
it does not supply is a *number to cite*.

**PM's practice closes most of that gap.** When ∗11 has no counterpart, PM cite the number of ∗10 itself for two variables:

| Place | Page | Cited, though the step is in x and y |
|---|---|---|
| ∗21·11 | 213 | ∗10·281 |
| ∗21·21 | 213 | ∗10·32 |
| ∗21·22 | 213 | ∗10·301 |
| ∗21·3 | 214 | ∗10·43, ∗10·35 |

In ∗21·11 they do so even though ∗11·341 is available. See `Fidelity/` for what this means for the five routes of ∗23 (DU-010).

## 3. Passages not in NOTICES.csv

| Id | Page | Words or content | Kind | Bears on |
|---|---|---|---|---|
| D01 | vii | "gradually compressed …", quoted above | general policy | every class; T3 |
| D02 | 133 | "the analogues of the propositions of ∗2–∗5 follow by merely repeating previous proofs … by merely repeating the process set forth in the present number, propositions of any order can be reached" | proofs not given, for higher orders | ∗9·1, ∗9·11 beyond elementary functions (DU-017) |
| D03 | 133 | "∗1·1 and ∗1·11 have to be assumed afresh for first-order propositions, and the analogues of ∗1·7·71·72 require a fresh treatment" | a limit on D02 | which primitives are repeated at each order |
| D04 | 135 | the passage from n to n + 1 apparent variables, "ten applications of the same proof" | proofs not given, for any assigned number | `Own`, stages (DU-018) |
| D05 | 136 | "The above definitions can be repeated for successive types, and thus reach propositions of any type." | definitions not given | scope of ∗9·01 to ·08 |
| D06 | 138 | when ∗1·2 to ·6 are proved for (x).φx and (∃x).φx, "the previous proofs of subsequent propositions in ∗2–∗5 become applicable" | proofs not given | T1 |
| D07 | 139 | after ∗9·2, "A similar method of using ∗9·1 is employed in most of the following proofs." | method announced | reading of ∗9·1 |
| D08 | 199, 209, 216 | ∗20·1 to ·43, and later ∗20 and ∗21, extended to classes of classes and to relations "by merely repeating" / "by mere repetition of the proofs" | proofs not given | types of ∗20, ∗21 |
| D09 | 233 | correlatives in ∗24 "often not given" | propositions not stated | ∗24, ∗25 |

`∗2·37·38` "are exactly analogous to that of ∗2·36" and several "[Proof as in …]" brackets are directions for a single
proof. They are not counted as conventions.

## 4. Consequences for the standard

- The Preface sentence should enter `NOTICES.csv`, and T3's authority should quote all of it.
- T3 (uncited quantifier steps) and T4 (named references) rest on different warrants. T3 has D01, N06, N07 and N09. T4 has
  N15 and its like. A reader who accepts D01 as a warrant for T3 must say why it does not also reach ∗13·16. The answer
  I would give is the second half of the sentence: a quantifier step is recoverable from the printed lines around it, by
  condition 1 of STANDARD §4. But then the same test, and not a list of names, ought to decide for ∗22·51 (DU-009).
- "Often" and "usually" do not date or bound an omission. No class should rest on the *absence* of a citation being an oversight.

## 5. Limits

- The word search ran on the OCR of the second edition as reprinted. ∗1 to ∗97 are nearly the same there. ∗9 differs and
  was read in the first edition only.
- A notice in other words could be missed. Volumes II and III were not searched.
- Several pages of N19 to N30 were seen in the second edition only.
