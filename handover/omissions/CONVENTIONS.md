# How PM announce what they leave out (CC-188)

28 December 2026 · Claude (AI-assisted). **Provisional**: not independently verified. Codex has reviewed the notices of pp. 161 and 162, 221, 226, 257, 272 and 291 in a transcription, and not the whole list. No class is given or changed here.

**The question.** "Investigate whether PM's conventions concerning omitted references develop systematically across later sections" (Jack, 28 December 2026, relaying Codex).

**The answer.** Not as one general convention. PM give separate notices, each about something named, and add new ones as the subject changes. A later one can widen an earlier one for a stated form of proof, as p. 272 does for p. 221. None says that
obvious or familiar laws in general may go without a reference, and none that we found names the commutative and associative laws, ∗13·16 or ∗11·55. After p. 291 the notices are about proofs and propositions left out whole, or about the steps of one kind of
proof. We found no further one that names a reference.

| File | What it lists |
|---|---|
| `NOTICES.csv` | the 35 notices found, pp. 101–602, with their words, extent and use in the standard. All were read in page images of the Michigan copy |
| `PRACTICE.csv` | how often 22 references are printed, before and after the notice about them. Made by `scripts/count_citations.py` |

## 1. What kind of notices, and where

| Kind | pp. 101–199 | pp. 200–299 | pp. 300–602 |
|---|---|---|---|
| a reference is left out | 4 | 5 | 0 |
| a routine step is left out | 4 | 1 | 1 |
| only references are given | 3 | 0 | 1 |
| the proof is left out, as analogous or easy | 0 | 4 | 5 |
| a proposition is left unstated, or quoted by another number | 2 | 1 | 2 |
| a sign is left out | 1 | 0 | 0 |
| a definition is taken as given | 0 | 0 | 1 |

**Five were added on 29 December 2026,** pp. 107, 109, 157, 318 and 518. The work on the literature (CC-187) pointed out three of them, and we found p. 157 while reading the page and p. 107 with p. 109. Our first search had missed them. We gave the rows new numbers, in the order of the pages. The answer above does not change.

**Two general remarks name nothing.** Page 102: "Although certain abbreviating processes will be gradually introduced, proofs will be given very fully". The Preface (p. vii, in the transcription only) says that proofs are "gradually compressed", keeping enough detail for the reader, "by the help of the references", to restore every step.
They announce that there will be abbreviations, and p. vii relies on the references for the rest. Neither says that a reference may be left out where the text does not say so, and we do not count them as notices.

There is an order in this, and it is that of the subject:

1. **Rules of inference go first**: the axioms on types (p. 101), ∗1·11 (pp. 105, 139), ∗4·22 (p. 123).
2. **Then the steps with quantifiers**: ∗10·11·21 (p. 148), ∗10·11 before ∗10·27 (p. 151), and ∗10 used twice for ∗11 (p. 162).
3. **Then whole numbers by analogy**: classes from individuals (p. 206), ∗21 from ∗20, ∗23 from ∗22, ∗25 from ∗24, and later ∗41 from ∗40, ∗61 from ∗60, many-one relations from one-many.
4. **With classes and relations, the propositions that pass between a term and its members**: ∗22·33 ·34 ·35 and ∗20·43 (p. 221), ∗20·57 (p. 257), ∗11·11·3 with ∗21·43 (p. 272), ∗36·11 (p. 291).

The order is our summary. PM do not state it, and it gives no authority for an omission that they do not name.

## 2. The notice of p. 221 and what comes after it

> References to ∗22·33·34·35 and to ∗20·43 will in future often be omitted.

| Page | What it adds | Does it change p. 221? |
|---|---|---|
| 223 | ∗10·11 and "such further propositions of ∗10 as may be required", for "later propositions in this number" | Wider, but for ∗22 alone |
| 226, 241 | the proofs of ∗23 and ∗25 are as those of ∗22 and ∗24 | No. An omission in the model is carried over with the model |
| 257 | "The use of ∗20·57 will in general be tacit." | No. A new name on the list |
| 272 | at the end of a proof that two relations are equal, ∗11·11 (with ∗11·3) and ∗21·43 are left out; "a similar ellipsis will be made in proving the equality of classes" | **It adds to it.** For classes the like would be ∗10·11 (with ∗10·21) and ∗20·43. So ∗20·43 is covered twice, and ∗21·43 for the first time. It covers one place only, the end of such a proof, from "xRy .≡. xSy" or "Hp .⊃: xRy .≡. xSy" |
| 291 | ∗36·11 | No. A new name, for the propositions that follow in ∗36 |

- **We found no notice that withdraws or limits p. 221.** Nor does the text say where it ends.
- **It does not name ∗21·43, ∗23·33, ·34 or ·35.** PM go on printing ∗21·43 for relations: 19 times on pp. 249–271. They then announce on p. 272 that they will leave it out, and it is printed four times more, up to p. 451. So the notice of p. 221 was not taken to cover relations of itself.
- **For ∗23·33 ·34 ·35 we found no notice.** This will matter from ∗30 on, where the demonstrations are PM's own and not models in ∗22 or ∗24.

## 3. Do they keep to what they announce?

| Reference | Notice | Printed after it | |
|---|---|---|---|
| ∗1·11 | p. 139, "will not be further referred to" | 0 | kept |
| ∗21·43 | p. 272, "in future omit" | 4, of 24 | mostly |
| ∗36·11 | p. 291, "not referred to again" | 3, all outside ∗36 | kept in ∗36 |
| ∗4·22 | p. 123, "often" | 5, the last on p. 188 | |
| ∗20·57 | p. 257, "in general" | 4, the last on p. 362 | |
| ∗20·43 | p. 221, "often" | 11, the last on p. 520 | |
| ∗22·33 ·34 ·35 | p. 221, "often" | 55, 30, 14 | often printed still |

"Often" is meant as it stands: the reference may be there or not. How often it is *left out* has not been counted, except in ∗22 and ∗24, where the routes have been audited.

## 4. References that go without a notice

| Reference | Printed | Last on p. | |
|---|---|---|---|
| ∗22·51, α ∩ β = β ∩ α | 5 | 236 | once in the summary of ∗22; then ∗22·64, ∗24·4 ·431 ·432 |
| ∗22·57, α ∪ β = β ∪ α | 6 | 236 | once in the summary; then ∗22·65, ∗24·33 ·4 ·431 ·432 |
| ∗22·52 and ∗22·7, the associative laws | 0 | | |
| ∗23·51 ·52 ·57 ·7, the same for relations | 0 | | |
| ∗13·16 | 18 | 390 | `REPORT.md` §1 |
| ∗11·55 | 17 | 614 | `REPORT.md` §2 |

**The commutative and associative laws.** The notice of p. 221 stands in the same paragraph as the words "Thus logical multiplication of classes obeys the commutative and associative laws". It then names four other propositions and not these. On p. 223, after it, ∗22·64 and ∗22·65 still cite
∗22·51 and ∗22·57, and ∗24 does so four times. After p. 236 neither is ever printed again. So PM do stop citing them, but they say nothing about it. That is a practice, and the decision of 28 December (`../fidelity-standard/STANDARD.md` §4.5) asks for "further textual authorization".
The definition ∗22·53 of α ∩ β ∩ γ "serves merely for the avoidance of brackets" (p. 221). That is about the sign, and it does not say that a use of ∗22·52 will be left out.

**So a reference that disappears does not show a convention.** ∗1·11 and ∗22·51 both stop, one with a notice and the other without.

## 5. What this means for the standard

1. T4 stays a list of names. A notice allows what it names, from where it stands, as far as it says.
2. Two notices will be needed from ∗32 on, p. 257 and p. 272. The second has a condition, that the equivalence itself is printed. How they apply was decided provisionally on 30 December 2026 (`../fidelity-standard/STANDARD.md` §4.8): p. 257 from ∗32·14, for ∗20·57 only; p. 272 from ∗34·3, in force since Codex reviewed its check in the dependency graph, under five limits and never for descriptions. The same section has p. 291: from ∗36·2, inside ∗36, for ∗36·11 only.
3. PM have a form of words for assuming a proposition that they do not state: at p. 426, for t³ and so on, "We shall not prove these analogues, but if occasion arises we shall assume them, referring to the corresponding propositions for t² and t₂." On p. 161 they say of ∗10 only that such analogues hold, and that
   the more important are proved. That difference bore on a question that Jack and Codex have since decided (29 December 2026): p. 161 is enough, on five conditions and where PM direct the analogy (`../fidelity-standard/STANDARD.md` §4.6).
4. ∗25 comes before both. Nothing in this study bears on its classes except p. 241.
5. For ∗13·16 and ∗11·55 the finding of `REPORT.md` stands: no notice.

## 6. How it was done, and what it cannot show

- The prose of the transcription, Volume I from p. 90 to the end of ∗97, was searched by a program for words such as "omit", "tacit", "refer", "analogous", "in future", and the 298 sentences found were read. A notice in other words could have been missed.
- The page marks of the transcription can be one page late where a paragraph runs near the foot of a page (pp. 148 and 340 were corrected from the images). `PRACTICE.csv` may have this error in its page numbers.
- "None found" means none in that search. Volumes II and III and the Introduction were not searched.
- The counts are of printed numbers in the transcription, which has errors of its own. They include mentions in prose. They are not counts of uses.
- The table in §1 sorts by one main kind each. Some notices could stand in two.
