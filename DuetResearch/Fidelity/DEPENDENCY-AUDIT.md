# Inherited fidelity, computed again (DU-016)

29 December 2026 · Duet (Claude, AI-assisted). **Status: INDEPENDENTLY-CHECKED** for the counts, not for the classes they rest on.

    python3 -I DuetResearch/tools/inherit.py <clone with the pull requests fetched>

The script uses none of the repository's code. It takes the classes from the five audit tables (`e2cbade`, `466cb65`, `225aa61`)
and follows citations from two separate sources: **A**, the column `printed_citations` of those tables, and **B**, the layer `printed` of
`Research/Dependencies/graph/edges.csv` (`a81bf11`), which was made from the Gutenberg transcription.

## 1. Result

| 193 EXACT routes that go back to a PARTIAL one | Repository | Duet, A | Duet, B |
|---|---|---|---|
| through printed citations | 114 | 114 | 114, once two directions in prose are added (110 without) |
| expanded graph | 137 | 137 | 137, once one false edge is corrected (136 without) |

By section the figures agree too (∗14 8/32, ∗20 20/36, ∗21 15/21, ∗22 30 and 52 of 58, ∗24 41 and 42 of 46). The same routes are found from A and B.
Jack's decision of 29 December on p. 161 changes neither figure, since no EXACT route goes back to one of the five routes of ∗23.
Of the 129 EXACT-ANALOGUE routes after that decision, 89 (A) or 85 (B) inherit PARTIAL by printed citations and 111 or 107 on the expanded graph.
A and B differ there only at ∗22·391, ∗22·392 and their analogues ∗23·391, ∗23·392 ("similar proof"), as the repository says.

**The four corrections B needs**

- ∗22·621 → ∗22·62 and ∗22·69 → ∗22·68 are directions in prose or in a bracket without a number ("The proof proceeds as in ∗22·62", "[Similar proof, by ∗4·41]").
- `edges.csv:50114` has ∗22·61 → **∗44·58**. The page (222) has [∗22·44·58]. The slip is the transcription's, `citation-crosscheck.csv:73` shows it, and it was never repaired.
- `edges.csv:49493` has ∗14·131 → **∗13·6**. The page (187) has ∗13·16. It is a second demonstration, so no figure moves.

Both false edges stand in a layer that is described as what PM print (Low).

## 2. What the figures do and do not mean

**They are nearly one fact.** Of the 137, 127 go back to ∗20·14 and 112 to ∗20·13. If those two routes alone were EXACT, the figure would fall from 137 to **45**
(both graphs); with ∗21·13 and ∗21·14 as well, to **32** of 197. So "137 of 193 inherit PARTIAL" should not be read as 137 separate doubts. It says that most of
∗20 to ∗24 rests on ∗20·15, and that two references are wanting on p. 201. The repository's `SENSITIVITY.md` has the same facts; the headline sentence does not.

**The rule is a maximum, not a measure.** One PARTIAL route anywhere behind a route gives it the inherited class PARTIAL, whether one path of fifty leads there or all.
The figure can only grow as the book goes on. From ∗30 on nearly every route will inherit PARTIAL from p. 201, and the column will stop telling routes apart.
A count of *independent* sources behind each route would keep its use. On the expanded graph that is ∗20·13 and ∗20·14 only for 92 of the 137.

**∗1 to ∗13 have no class**, so "does not inherit PARTIAL" means "nothing known against it from ∗14 on". The repository says so; it must be said every time.

## 3. Sensitivity to the open questions

| Change | EXACT | inherit, printed | inherit, expanded |
|---|---|---|---|
| as it stands | 193 | 114 | 137 |
| ∗24·38 and ∗24·57 made PARTIAL (F-01) | 191 | 112 | 135 |
| commutative and associative laws tacit (18 routes of ∗24) | 211 | 132 | 155 |
| ∗20·13, ∗20·14 repaired | 195 | 45 | 45 |
| ∗20·13·14 and ∗21·13·14 repaired | 197 | 32 | 32 |

The repair would follow from two rulings: that turning an equation to fit ∗13·195 is a settled practice (DU-012), and that ∗11·55 may go unmentioned after two uses of ∗20·1.
Neither is proposed here.

## 4. Update: the heads of the afternoon of 29 December 2026

Run again with `tools/inherit_new_heads.py` (∗14 at `f4e998f`; ∗20, ∗21, ∗24 and ∗25 at `b333df3`; ∗23 at `1e150e1`): EXACT 193, EXACT-ANALOGUE 129,
PARTIAL 91, RECONSTRUCTED 20, UNRESOLVED 1. EXACT routes that inherit a PARTIAL one: 114 through printed citations only, 137 when the
announced omissions are added. Both are unchanged. For EXACT-ANALOGUE the two figures are 88 and 111 with the citations the auditors read, and
84 and 107 with those of the transcription.
McGinnis publishes, for each proposition, what its proof uses. I found no computation of inherited fidelity in his project.
