# Audit of the 102 routes that PR #186 calls "exact"

26 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex and Jack.
Draft only, stacked on PR #193 at `af09d9c`. The classes are those of `../cc-126/CLASSIFICATION.md`,
which Jack and Codex have not yet approved. They are judgements, made by the author of the proofs,
and Lean does not check them. The records in `cc-116`, `cc-120` and `cc-126` are unchanged, and so is
every existing Lean file.

## 1. Result

| Class | ∗14 | ∗20 | ∗21 | All | of these, on an uncited quantifier step |
|---|---|---|---|---|---|
| EXACT | 29 | 28 | 17 | 74 | 39 |
| EXACT-ANALOGUE | 3 | 0 | 6 | 9 | 4 |
| RECONSTRUCTED | 2 | 2 | 3 | 7 | 1 |
| PARTIAL | 4 | 4 | 4 | 12 | (7, class unchanged) |
| ALTERNATIVE, UNRESOLVED | 0 | 0 | 0 | 0 | |
| | 38 | 34 | 30 | 102 | 44 |

**So 28 of the 102 are not EXACT.** Twelve are PARTIAL: something is used that PM do not cite, or a
citation has no use. The other sixteen follow the printed route, by analogy or with something emended.

**The 74 depend on an open question.** If uncited quantifier steps (T3 of `CLASSIFICATION.md` §3) do
not count as tacit, 44 more routes become PARTIAL: then 35 are EXACT, 5 EXACT-ANALOGUE,
6 RECONSTRUCTED and 56 PARTIAL. The columns "turns_on_T3" and "class_without_T3" of
`ROUTE-CLASSES.csv` give both answers for each route, so that the change is one of column.

## 2. Every reclassification out of "exact"

| No. | Now | Why |
|---|---|---|
| ∗14·142, ·145 | PARTIAL | ∗13·195 is for b = a, and the line has a = b. ∗13·16 turns it round and is not cited, though PM cite it for this in ∗14·13 |
| ∗14·202 | PARTIAL | the second half, "in the same way", has b = x, and needs ∗13·16 |
| ∗14·241 | PARTIAL | ∗13·191 is for x = y, and the line has y = x: ∗13·16 again |
| ∗20·13, ·14 | PARTIAL | §3 |
| ∗21·13, ·14 | PARTIAL | the same; ∗21·13 also does not cite ∗10·321, which ∗20·13 does |
| ∗20·631, ·632; ∗21·631, ·632 | PARTIAL | in words. In Lean they are statements about typing, shown directly; ∗20·151, ∗10·121 and ∗10·122 have no use |
| ∗14·112 | RECONSTRUCTED | "as in ∗14·111", with its misprint (E1) |
| ∗14·16 | RECONSTRUCTED | the last citation is emended (E7) |
| ∗20·63, ∗21·63 | RECONSTRUCTED | the second line does not follow from its citation (E8) |
| ∗21·111 | RECONSTRUCTED | the statement is emended (E2) |
| ∗20·62, ∗21·62 | RECONSTRUCTED | a rule, in words; the formula is ours (E9) |
| ∗14·33, ·331, ·332 | EXACT-ANALOGUE | "in precisely the same way as ∗14·31" |
| ∗21·21, ·22, ·3 | EXACT-ANALOGUE | ∗10·32, ·301 and ·43 are cited for two variables. P. 212 says to put propositions of ∗11 for those of ∗10 |
| ∗21·61, ·64, ·7 | EXACT-ANALOGUE | proved as in ∗20 |

## 3. What is new

**∗20·13 and ∗20·14: an uncited step.** The second use of ∗20·1 gives "(∃φ) : … : (∃θ) : …". PM print
"(∃φ, θ) : …". To bring (∃θ) to the front is ∗11·55, that is, ∗10·35. PM cite ∗11·55 for the same step
in ∗14·111, and ∗10·35 in ∗20·703, but nothing here. PR #186 passed over it, since its Lean proofs keep
the two quantifiers apart. `p20_13_1` proves the printed line and shows what it takes. ∗20·15 cites
these two and most of ∗20 rests on it, so the gap is passed on, though it does not change the class of
what cites them.

**Two more slips on the page** (E7, E8). ∗14·16 ends with "∗10·1·23", where ∗10·11·23 is wanted.
∗14·203 has "∗10·1·28" in the same way; it is "partial" in `cc-120`, was not among the 102, and is only noted. ∗20·63
prints "≡" on the strength of ∗10·12, which is an implication; ∗10·2 is the equivalence.

**One more slip in the transcription.** In line (1) of ∗14·27 the page has "φx .≡. x = b", without the
subscript that the Gutenberg text gives. PM are right: with the subscript a use of ∗10·1 would be
missing. The last line of ∗14·142 has φ for ψ there, and ∗14·15 (1) has "≡" for "=". Both are right on
the page.

## 4. Proofs that did not go as the citations say

For these PR #186's route was not the printed one, although the table said "exact". Each is now proved
again as printed, in `Star14Audited.lean` or `Star20AuditedB.lean`, so their class is that of the new proof.

| No. | Older proof | Now |
|---|---|---|
| ∗20·18, ·22, ·32, ·42, ·8 (and ∗21·18, ·22, ·32, ·42) | by ∗20·13 or ·14 alone | by ∗20·15 |
| ∗20·31, ·33 (and ∗21·31, ·33, ·43) | ∗20·31 from ∗20·33 | ∗20·33 from ∗20·31 |
| ∗20·35 | by ∗13·1·16 | by ∗13·11 |
| ∗20·64 (and ∗21·64) | ∗10·1 twice | by ∗10·14 |
| ∗20·112 (and ∗20·7, ∗21·112, ·7) | from the result back | forward from ∗12·1 |
| ∗14·22, ·23 | ∗14·122 and ∗10·5 not used | by them |

**What the printed route costs.** ∗14·22, taken through ∗14·122, needs ∗13·101 and ∗13·16. Taken
through ∗14·122, ∗14·23 needs them too. ∗14·2 needs ∗13·16, through ∗13·195.
∗20·18 and the others in the first row have one use of ∗12·1 or ∗13·101 more than before. The
propositions do not need these. The older proofs show it, and are kept for that: `cc-120` still gives
the least premisses.

**Cross-check.** The dependency graph (draft PR #199, `citation-status.csv` there) was compiled apart from
this audit, by another Claude session, and lists 109 citations of these routes that the older proofs do not
use under their number. The cases in the table above are among them, except ∗20·112, which this audit found, and
∗20·64 and ∗14·23, which it lists as citing a proposition formalized only in another calculus. The rest are ∗14·1·101·11 and ∗20·1, which are definitions written out in Lean; propositions of ∗13 used in
another form; and lines that the new files now state.

## 5. Line by line

`CONCORDANCE.csv` has 257 steps for the 102 routes: 220 as printed, 16 supplied where PM have only a
bracket, 13 that need something not cited or leave a citation unused, 8 emended. There are 102 new theorems (by chance the same number), most of
them lines that were steps inside a proof. Where the column "lean" names only the proposition, the line is still a step inside its proof.
Lean keeps the order φ!x ≡ ψx of ∗20·01 where PM print ψx ≡ φ!x, and names for real variables, as before.

The column "inherits" of `ROUTE-CLASSES.csv` lists what a route cites, at one remove or further back, that is not
EXACT or EXACT-ANALOGUE. A citation is used where it is cited, so this does not lower the class.

## 6. Editorial corrections

| | Place | Printed | Read as | Carried to |
|---|---|---|---|---|
| E7 | ∗14·16, last citation | ∗10·1·23 | ∗10·11·23 | nothing |
| E8 | ∗20·63, second line | ≡ by ∗10·12 | ≡ by ∗10·2 | ∗21·63 |
| E9 | ∗20·62, ∗21·62 | in words | a rule for names | |

E1 and E2 are inherited from `cc-126`. The numbers go on from there. All are in `EMENDATIONS.csv`.

The pages (∗14, pp. 184 to 195; ∗20, pp. 200 to 209 except 205; ∗21, pp. 212 to 216) were read by
Claude alone, in one copy, the Michigan scan on Wikimedia Commons. No one has checked these readings.

## 7. For review

1. Are uncited steps of ∗10 and ∗11 tacit (T3)? 44 classes here turn on it. "turns_on_T3" parts them:
   30 carry a cited proposition through a quantifier, 11 only generalize (∗10·11), and 3 only change the order
   of factors under one. One could allow some and not others.
2. Should T4 cover the turning round and joining of equations in ∗22? It was put by the work on ∗22
   (draft PR #198, `handover/cc-142-rest/ROUTES.md` §3 there): the notice after ∗22·52 names ∗20·43, and seven routes use it
   with ∗10·32, ·301 or ·413 where ∗20·21 or ·22 would be the near reference. None of the 102 turns on it.
3. Is ∗20·13·14 PARTIAL, or may ∗11·55 be left out as PM's own habit? This is a change of scope, which
   `CLASSIFICATION.md` §3 does not allow.
4. ∗20·63: is ∗10·12 the slip, or the sign "≡"? Either way the class is the same.
5. Are propositions stated in words, and typing in Lean (∗20·631, ·632), PARTIAL or UNRESOLVED?
