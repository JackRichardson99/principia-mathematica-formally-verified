# Cross-section dependency graph (CC-143)

Begun 27 December 2026 · Claude (AI-assisted) · provisional.
**State on 30 December 2026:** Codex has reviewed the graph and the audits section by section through ∗36, and supports them for provisional integration. **Of ∗37 it has reviewed the audit, and has accepted the ten classes that rest on pp. 272 and 308. In a last look it confirmed the corrections to ∗37 and examined the changed graph programs and tables with ∗37 at commit 1bb2f87b, without rebuilding the graph or running Lean, and it supports merging them as provisional work. It found weaknesses in the checks that are not mended yet; they are listed in §5.** Its corrections are in; where it found a check too weak in general and no record affected, the limit is stated below. A review is no independent verification, and **nothing here has been independently verified.**
 Covers the formalized material through ∗37, plural descriptive functions:
all propositions of ∗22 (72, PR #198), ∗23 (72, PR #211), ∗24 (70, PR #218), ∗25 (70, PR #224), ∗30 (31, PR #229), ∗31 (25, PR #232), ∗32 (38, PR #234), ∗33 (69, PR #237), ∗34 (53, PR #239), ∗35 (97, PR #241), ∗36 (23, PR #243) and ∗37 (132, PR #245) have Lean results. PM have no ∗26 to ∗29.

`GRAPH.md` gives the figures. This file says what they mean.

## 1. Seven layers, never mixed

**Historical** dependencies are in `printed`, `reading` and `instance`: what PM print, and what we read in the print. **Mathematical** ones are in `lean`, `assumption` and `strength`: what a proof
uses, states or cannot do without, by the compiled files. **Experimental** ones are in `extension`. No layer is made from another, and none is filled in from another where it is silent.


| `layer` in `edges.csv` | An edge from n says | Read from |
|---|---|---|
| `printed` | PM cite this number or name in the entry n. Two exceptions, marked in `role_or_place`: "in the transcription only, not in PM" is a slip of the transcription, and "as printed, corrected by PM in 1912" is a number that PM themselves replaced (∗21·35 at ∗31·16, where they have ∗23·35). Whoever uses `edges.csv` directly must leave both out | the transcription (`printed-citations.csv`) |
| `lean` | the elaborated Lean proof of a result for n uses the result or rule for that number | the compiled modules |
| `reading` | in our reading, the printed proof of n uses this number and does not cite it. The numbers come from a column of their own (`uncited_numbers`, from ∗33 on) or from a list entered by hand (`UNCITED`), and never from prose. What prose says besides, such as the place of a step or another way to take it, stays in `note` | the audits under the approved standard: `fidelity-standard/` for ∗14, ∗20 and ∗21, `cc-142-audit/` for ∗22, `cc-167/` for ∗23, `star24/` for ∗24, `star25/` for ∗25, `star30/` for ∗30, `star31/` for ∗31, `star32/` for ∗32, `star33/` for ∗33, `star34/` for ∗34, `star35/` for ∗35 and `star36/` for ∗36 (classes, `TACIT-STEPS.csv`, `T4-STEPS.csv`, `EXCHANGES.csv`). Only for the routes that have a class. `how` keeps apart what is used and not cited, a tacit step (T3), what PM say they leave out (T4, T4.1; authority, page and scope in `note`), an exchange of quantifiers that the analogy forces, one that is a gap, a step that only Lean needs, and a textually authorized, unnumbered analogue (below) |
| `assumption` | the *statement* of a result for n mentions a reconstruction assumption (`handover/cc-120/ASSUMPTION-REGISTER.csv`) or states a premiss | the compiled statement, definitions written out |
| `extension` | a result for n is stated for a calculus, or with an assumption, that goes beyond the text | the same, with the table `CALCULI` in `build_graph.py` |
| `strength` | n is not derivable in the calculus with ∗9·1 at elementary functions only, for elementary letters; the target says what ∗9·1 would have to allow. ∗9 to ∗11 only | `cc-135/STAR-9-10-11-DEPENDENCIES.csv`, checked against the statement of the Lean theorem it names |
| `instance` | the printed proof of n applies ∗9·1 or ∗9·11 here, itself or through the theorem in `through`, to a function of the kind in `how`. ∗9 to ∗11 only | the inventory of PR #212 as corrected in PR #221, `cc-177/STAR-9-1-USES-CORRECTED.csv`: a reading |

`citation-status.csv` sets `printed` and `lean` side by side. That is a comparison, not a further layer.

**Classes: `fidelity.csv`.** One row for each of the 902 routes that have been audited one by one under the standard that Jack approved
with amendments (`handover/fidelity-standard/STANDARD.md`, version 2.3; the column `standard` says under which version a class was given, and one given under 2.1 or 2.2 stands under 2.3 unless it turned on a missing counterpart in ∗11). The class is *local*: it is about the route's own demonstration, and `basis` says whether it was
compared by lines, by references or as an analogue. What the route inherits stands in columns of its own and never replaces it:

- `inherited_class`: the weakest local class that the printed citations go back to, as the audit gives it; "none" if nothing behind the route has a class.
- `inherited_class_with_omitted`: the same with the references that PM say they leave out. For a route of ∗23 or ∗25 these are the omissions of its printed model. It differs in ∗22 to ∗25, and at ∗35·22 ·23, ∗36·24 ·241 and ∗37·33 ·39 ·65.
  **Both figures are to be quoted, each with its scope: `INHERITED-FIGURES.md`** (CC-171).
- `computed_inherited`, `computed_with_omitted`: both again, from `printed-citations.csv`. `decided_by` names the routes that decide.
- `behind_it_without_a_class`: numbers of ∗14 and later behind the route that have no class. They count for nothing in the class, so they are named.
  None is left: every proposition from ∗14 to ∗37 (PM have no ∗15 to ∗19 and no ∗26 to ∗29) has been audited. ∗1 to ∗13 have no classes; `earlier_sections_behind_it` counts them.
- Eight classes are UNRESOLVED, those of ∗14·3, ∗33·103, ∗35·101 ·102 ·103 and ∗35·472 ·473 ·474: the text does not settle them. They count neither as PARTIAL nor as cleared. Nothing goes back to ∗14·3 or ∗35·472, and only ∗36·26 to ∗35·473 ·474. ∗33·5 and ·51 go back to ∗33·103, and 53 routes of ∗35, 19 of ∗36 and ten of ∗37 to ∗35·101 ·102 ·103 (`IMPACT.md` lists them).
- **"Inherits PARTIAL" and "goes back to a PARTIAL route" are two things.** The inherited class is the weakest one behind the route, and UNRESOLVED is the weakest of all. So ∗33·51, which is EXACT and has both behind it, inherits UNRESOLVED. `INHERITED-FIGURES.md`
  counts both and says which is to be quoted; `IMPACT.md` and `SENSITIVITY.md` are about going back. Until ∗33 the two agreed at every route, and one was given out for the other (Codex, review of ∗33, 2.5).

**Five readings of what stands behind a route: `inheritance-readings.csv`.** `printed`, `with_omitted`, `substituted`, `substituted_with_omitted` and `combined`. They differ for the routes of ∗23 and ∗25, which have a model
and no printed reference, and for whatever cites those. `INHERITED-FIGURES.md` defines them. The first four are fields of the audits. `combined` follows the printed model *and* the omissions carried over to the relation route;
it is for impact analysis (`impact-*.csv`, `sensitivity-*.csv`) and is never the inherited class of a route. Compare a list of sources only with one of the same reading. Up to 29 December 2026 `impact-routes.csv` called its combined lists
"with omitted"; at 57 routes (22 of ∗23, 35 of ∗25) they name ∗21·13 and ∗21·14, which the audits' field of that name rightly does not. No class differs.
A later section computes its fields with `apart(TREE, [*AUDITED, "handover/…"])` in `build_graph.py`, once its tables are laid in the tree.

Audit and index differ at three numbers, and at two more in ∗23. At ∗20·631 the audit follows ∗20·151, which PM name in the sentence and not as a citation. At ∗22·391 and ·392 PM print
"similar proof", and only the audit takes ∗22·39 for its model. None of these touches a local class. A fourth, ∗21·633, was a slip of the audit that PR #213 corrects.

**What a repair would change: `IMPACT.md`,** with `impact-partial.csv` (the PARTIAL routes, ranked), `impact-routes.csv` (what stands behind each audited route) and
`impact-unaudited.csv`. Three rules hold there. A route is freed only when every PARTIAL route behind it is repaired; so overlaps are never counted twice. An unaudited number is
never taken as cleared, and is never added to the PARTIAL ones: `standing` says which of the two stands behind a route. EXACT routes compared on printed lines and EXACT routes that
have references alone are counted apart. The page also counts by omission: which uncited reference is behind the inherited PARTIAL classes. The figures there agree with the inherited classes of the audits at every route.

**How the figures come about: `SENSITIVITY.md`** (CC-150), with `sensitivity-*.csv`. It tells apart direct and transitive dependence, overlaps, and the sets that are jointly necessary, and
names the single citations and classes on which most hangs. "Necessary" is about the inherited class there. Whether a *proposition* needs the PARTIAL number is another question: the table of pairs says
for each whether some Lean proof does without it. A step listed beside the proof that uses it is not counted as a proof of its own; it had been until ∗36, and 118 of the 3,178 pairs in the table before said wrongly that a proof does without the number. The rule goes by use: a complete proof that another complete proof uses is left out too, so "every Lean proof uses it" may be said too often. No class is changed by any of this.

**∗23 has no printed reference.** PM say on p. 226 that its proofs are "precisely analogous" to those of ∗22. So each entry of ∗23 has one `printed` edge, "general analogy", to
the entry of ∗22 with the same number, and `inherited_class` goes back through it. No route of ∗23 is EXACT, since there is nothing printed to compare: the best is EXACT-ANALOGUE. What
takes the place of each citation is in `cc-167/SUBSTITUTIONS.csv`, and what each proposition needs in `cc-167/DEPENDENCIES.csv`. ∗23·81 is proved in an emended form, since the printed
one is false. PM themselves make the same correction in the errata of 1912, and so it is EXACT-ANALOGUE since 29 December 2026: a provisional choice of the project's coordinator, not of Codex. At ∗23·391 and ·392 audit and index differ as they do at their models.

**Textually authorized, unnumbered analogues.** Seven routes want a proposition of ∗10 for two variables that PM never state: ∗21·13 (∗10·321), ∗21·14 (∗10·322), ∗23·351 (∗10·251), ∗23·45 ·59 (∗10·413) and ∗23·551 ·73 (∗10·411).
Codex ruled on 29 December 2026 that p. 161 with p. 226 authorizes such a form in ∗23 on five conditions (`fidelity-standard/STANDARD.md` §4.6). That p. 212 does the same for ∗21 was the project's application of the ruling, which Codex has since supported in its review of CC-190. Each is one `reading` edge whose `how` is "textually authorized, unnumbered analogue".
It leads to the proposition of ∗10, and the note says that the route uses the analogue and not that proposition. No number of ∗11 is invented, and no edge is `printed`. The tables are the two files `UNNUMBERED-ANALOGUES.csv`;
`build_graph.py` stops if a condition there is not met. Earlier classes of the five in ∗23: EXACT-ANALOGUE (PR #211), PARTIAL from 28 December 2026, EXACT-ANALOGUE again since 29 December. ∗21·13 ·14 stay PARTIAL on ∗11·55 and ∗13·16.

**∗24.** The audit computed what its routes inherit from the graph of PR #214 and its own citations. The graph, computed again from the transcription, agrees at all 70. The transcription has two slips there: ∗24·42 cites
∗24·411 where the page has ∗24·41, and ∗24·51 is headed "∗24∗51".

**Slips of the transcription.** At ∗22·61 it has ∗44·58 for ∗22·44·58, at ∗24·42 it has ∗24·411 for ∗24·41, and at ∗22·59 it lacks ∗10·22. Everything is reckoned from the page. The two wrong citations stay in `printed-citations.csv` and as `printed` edges whose `role_or_place` is
"in the transcription only, not in PM". Until 29 December 2026 they were followed together with the right ones. So ∗24·411 stood behind ∗24·42 and ∗25·42, and four figures were one too low: repairing ∗20·13 and ∗20·14 frees 70 EXACT routes (93 with the omitted references), not 69 (92); and if uncited ∗11·55 and ∗13·16 were
allowed, 91 (114) would be freed, not 90 (113). 114 and 137 of 193 did not change. The error was found by Codex. Earlier reports keep the old figures.

**Figures for ∗23.** Quote those of the audit: 33 and 55 of the 61 EXACT-ANALOGUE routes inherit PARTIAL. The index of the transcription alone (`computed_inherited`) gives 31 and 53, for the reason given above for ∗23·391 and ·392.

**The substituted classes.** For ∗23 and ∗25 the audits also say what a route inherits when each citation of the model is replaced by its counterpart, without and with the omitted references. The two differ at 26 routes, 24 of ∗23 and 2 of ∗25. `build_graph.py` works both out again from the class tables and stops if a class or a list of sources differs.

**∗25 has no printed reference either.** "Proofs will not be given, as they proceed precisely as in ∗24" (p. 241). It is treated as ∗23 is, with ∗24 for its model. What takes the place of each
citation is in `star25/SUBSTITUTIONS.csv` of PR #224. ∗25·37 and ∗25·412 are proved as PM correct them in the errata of 1912; as printed they are false. The audit computed what its
routes inherit from this graph and its own citations, and the graph computes it again.

**∗30 has demonstrations of its own.** So it has no model and no edge of the kind "general analogy". Its audit (PR #229) gives the same printed citations as the transcription at each of its 31 propositions. None of them goes back to ∗23 or ∗25 and none leaves out a reference, so all
five readings agree there. With ∗30 there are 218 EXACT routes and not 193 (220 before Codex's review, when ∗30·22 and ∗30·37 became PARTIAL): every figure about EXACT routes needs its range.

**∗31 goes back to ∗23 and ∗25.** It is the first section after ∗25 to do so: ∗31·16 cites ∗23·35, and ∗31·21 to ·24 and ·5 cite ∗25. So the readings can part there. They give the same class at all 25 routes, but not always the same PARTIAL routes
behind it: at ∗31·23 ·24 ·5 `printed` and `with_omitted` have ∗20·13 ·14, `substituted` has ∗20·14 and ∗21·13 ·14, and `combined` has all four. `INHERITED-FIGURES.md` names the EXACT routes among them.
At ∗31·15 ·22 ·24 PM print only "Similar proof". The audit (PR #232) takes the proposition just before for the model, and the edge to it is the audit's and not PM's.
At ∗31·16 the page of 1910 has ∗21·35 in the 2nd and the 4th line, and PM's errata of 1912 put ∗23·35 for both (page image of p. 253; "Additional errata to Volume I" in Vol. II). The transcription corrects only the 2nd.
The graph follows ∗23·35 and keeps ∗21·35 under its own name (`CORRECTED`, `SUPERSEDED`). With ∗31 there are 227 EXACT routes; 136 inherit PARTIAL by the printed citations and 159 by the expanded graph, of which ∗31 has 7 of its 9 in both.

**∗32 is the first section that uses the notice of p. 257.** Eight routes leave out ∗20·57 under it (∗32·18 ·181 ·3 to ·35), each with its identity, property and lemma in `T4-STEPS.csv`. All eight are PARTIAL on other grounds, so no local class rests on the notice.
∗20·57 is itself PARTIAL and stands behind them in the readings with omissions. How the notice applies is a provisional choice of the project's coordinator, which Jack has not adopted in Jack's own words.
At ∗32·31 to ·35 PM print no reference. The note after ∗32·35 (p. 259) says that the proofs are similar to that of "∗32·2", and PM's errata of 1912 have ∗32·3. The transcription has ∗32·3 without a mark; the page was read on its image. The graph follows ∗32·3 (`IN_A_NOTE`).
With ∗32 there are 233 EXACT routes; 142 inherit PARTIAL by the printed citations and 165 by the expanded graph, of which ∗32 has all of its 6 in both. At ∗32·24 and ·241 the audit says "∗20·59 for a relation", which has no number in ∗21; `edges.csv` and `IMPACT.md` count it under ∗20·59.

**∗33 has the most PARTIAL routes of any section:** 48 of 69. ∗20·57 is wanting at 27 of them and ∗20·59 at seven. PM assert a property of the class DʻR, ᗡʻR or CʻR with no identity cited, and the notice of p. 257 is not applied to that.
It is used at four numbers only, ∗33·28 ·42 ·47 ·48, two steps each, all PARTIAL on other grounds. Two wider readings of it stand in the standard (§4.8), and neither is adopted.
At thirteen numbers PM print nothing. At twelve the audit takes the model from the note of p. 262, "The proofs of propositions concerning ᗡ and C are usually similar to those for D, and are therefore often omitted". The edges to these models are the audit's and not PM's.
The note does not name F. So ∗33·103 is UNRESOLVED since Codex's review of ∗33: the model that we had chosen, ∗33·1, is kept as a conjecture (layer `reading`, `CONJECTURED`) and is not followed. Until then it was PARTIAL, and the figures were 149 and 172.
Codex also found that places named in the prose of the audit had become steps "used, not cited" at seven routes (∗33·271 ·28 ·34 ·352 ·42 ·45 ·46), and that a field beginning "as in" was skipped whole. The same was so at ∗20·57, ∗21·57, ∗23·74 and ∗25·47, and at eight routes of ∗31 and ∗32. No class turned on it.
PM's errata of 1912 correct ∗33·16 (∗22·34 for ∗20·34) and ∗33·26 (∗23·34 for ∗21·34); the transcription has the corrected numbers without a mark. ∗33·125 cites ∗32·123, which PM do not have (`NOT_IN_PM`). The graph follows what is printed there and at ∗33·25 (∗21·33) and ·263 (∗23·1);
the audit's emendations stand in its own table. At ∗33·263 the transcription has "∗10∗28∗27" for ∗10·28·27, and both are read from the page (`ON_THE_PAGE`). Pages 262, 263 and 265 were read on their images (Michigan copy; one reader, Claude).
The readings part at ∗33·32 ·33 ·34 (and at ∗34·73, which goes back to ∗25·24) as at ∗31·23, since ∗33·32 cites ∗23·33 and ∗25·15; all three are PARTIAL.
With ∗33 there are 240 EXACT routes; 148 inherit PARTIAL by the printed citations and 171 by the expanded graph, of which ∗33 has 6 of its 7 in both. The seventh, ∗33·51, inherits UNRESOLVED.

**∗34, the relative product:** 15 EXACT, 2 EXACT-ANALOGUE, 4 RECONSTRUCTED, 32 PARTIAL. The commonest gap is again ∗20·57, at 13 routes; then ∗21·43 at eight, ∗21·21 at six and ∗21·22 at five. PM cite ∗21·43 at the end of ∗34·2 ·202 ·21, so its omission elsewhere is no rule of theirs.
The notice of p. 272 holds from ∗34·3 on. No class of ∗34 turns on it: the one ending of that kind, ∗34·63, wants ∗21·57 besides. The audit has it in a file of its own, `P272-ENDINGS.csv`, which the graph does not read. P. 257 is used twice, at ∗34·83, which is PARTIAL on other grounds.
At ∗34·2 the page (270) has ∗31·11 and the transcription ∗34·11 (`ON_THE_PAGE`). PM's errata of 1912 have one entry here, at ∗34·6; it changes a letter and no number. ∗34·34 (∗10·41) and ∗34·37 (∗33·161) are followed as printed; the audit's emendations stand in its own table. Pages 270, 271 and part of 275 were read on their images (Michigan copy; one reader, Claude).
**A fault that ∗34 brought out.** Where the class table says "as in", every number in the text after the proposition was taken for the model. After "[Similar proof]" at ∗34·26 PM remark on "the associative law (∗34·21)", and that became a dependency. Now a number in the text counts only if the audit names it as the model (`models_in_the_text`). The same had happened at ∗14·112 with ∗14·03, a definition. No class and no quoted figure changes.
That alone would hide a model which the audit fails to name (Codex, review of ∗34, 5). So `prose_references` lists every number in running text at an audited route in `prose-references.csv`. Where the text could name the model, a number that the audit does not name must stand in `REMARKS` with what PM say there, or the build stops. Where PM print references besides, the text is not examined: 123 numbers through ∗35. A further direction printed beside an ordinary demonstration would be missed there. So the table finds a model that an audit forgets, and does not show that all of PM's text is accounted for.
`EXCHANGES.csv` of ∗34 lists every exchange of quantifiers, and not only those that an analogy forces. Those with a cited proposition have no edge of their own, and ∗34·27 ·28 ·55 are marked as gaps (`exchange`); the first version of this graph called all eight "forced".
Until Codex's review of ∗35 (6.4) an empty or unknown word in that table passed as "forced", every edge went to ∗11·2, and a gap held for the whole route. Now unknown words stop the build. From ∗35 on each exchange has a row with the proposition that makes it and its authority (`occurrence`, `exchanged_by`, `authority`), and both are checked against the audit's lists. Until Codex's review of ∗36 (6.5) a directed analogy passed at a route that has no model, and a citation "in the model" at the wrong one. Now the model must be one that the route itself cites and follows "as in", the proposition must be one of those that exchange quantifiers, and every gap needs a row for its occurrence, whether or not the section has the table. A proposition about (x) is refused for an exchange of (∃x). Where a route cites more than one number, the graph takes the audit's word for which is the model.
An omission that has no number was lost where others beside it have one, at ∗35·26 (Codex, 6.5). From ∗35 on it has a column, `uncited_other`, and is a ground of its own in `IMPACT.md`.
With ∗34 there are 255 EXACT routes; 159 inherit PARTIAL by the printed citations and 182 by the expanded graph, of which ∗34 has 11 of its 15 in both. The other four (∗34·1 ·5 ·51 ·54) inherit EXACT-ANALOGUE. ∗33·103 is behind no route of ∗34.

**∗35, relations with limited domains and converse domains:** 20 EXACT, 13 EXACT-ANALOGUE, 58 PARTIAL, 6 UNRESOLVED. The commonest gap is ∗21·43, at 25 routes; then ∗20·57 at 22, ∗20·22 at ten and ∗21·22 at nine.
**The notice of p. 272 decides classes here for the first time.** Seventeen routes use it and 16 classes rest on it (`notice-routes.csv`): nine EXACT and seven EXACT-ANALOGUE. Codex has reviewed them one by one and accepts all, and the coordinator has so decided, provisionally. Without the notice these 16 are PARTIAL, and ∗35 has 11 EXACT, 6 EXACT-ANALOGUE and 74 PARTIAL. ∗35·834 uses it too and is PARTIAL on other grounds. No route of ∗35 uses p. 257.
At ∗35·16 ·17 ·354 PM's statement has no brackets round "α↿S" or "S↾β". At ∗35·354 the last line has them; at ·16 and ·17 the reading is the audit's, and Codex accepts it.
Nothing is printed at ∗35·101 ·102 ·103 and ·472 ·473 ·474, so their classes are UNRESOLVED. The first three are behind 53 routes of ∗35, more than half. Codex would keep all six UNRESOLVED. `INHERITED-FIGURES.md` says how the EXACT routes would stand if the first three had the proof of ∗35·1. That gives them ∗21·3 behind them; without it ∗35·87 seemed to inherit EXACT.
With ∗35 there are 275 EXACT routes; 161 inherit PARTIAL by the printed citations and 185 by the expanded graph, and 13 inherit UNRESOLVED in both. Of the 20 of ∗35, two inherit PARTIAL by the printed citations (∗35·13 ·471), three by the expanded graph (∗35·22 besides), and 12 inherit UNRESOLVED. So the low figure for PARTIAL is no sign that ∗35 stands better: 170 and 196 of the 275 go back to a PARTIAL route.
∗35·05 is a rule about brackets and has no Lean definition ("none" in the audit's table). The readings part at ∗35·471 as at ∗33·32. PM's errata of 1912 have one entry here, at ∗35·89; it changes a letter and no number. Pages 280, 281 and 284 were read on their images for this graph (Michigan copy; one reader, Claude).

**∗36, relations with limited fields:** 12 EXACT and 11 PARTIAL. Wanting are above all ∗21·22 (six routes) and the putting of equals within "⥏", "↿" and "↾" (six routes), for which PM have no proposition.
**A third notice: p. 291** (N25). After ∗36·13 PM say that ∗36·11 "is not referred to again". So a route of ∗36 from ·2 on may leave out ∗36·11, and nothing else, and no other number may. Twelve routes use it, nine of them EXACT, and Codex accepts them by number (review of ∗36, 3; `REVIEWED_291`); any other route that claims it stops the build. **No class rests on it.** The two sides of ∗36·01 are one formula (`dis36_01`), so T2 of the standard, the writing out of a definition, carries the step whether PM announce the omission or not. That is the coordinator's provisional decision after Codex's review (4). The first version of this section said that nine classes rested on the notice.
If neither T2 nor the notice were allowed, the nine would be PARTIAL, and 161 and 185 of 278 EXACT routes would inherit PARTIAL. If only the edges to ∗36·11 were taken out, it would be 161 and 185 of 287: the notice records what PM left out, so the edges stay, and the figure is 187.
With ∗36 there are 287 EXACT routes; 161 inherit PARTIAL by the printed citations and 187 by the expanded graph, and 23 inherit UNRESOLVED in both. Of the 12 of ∗36 ten inherit UNRESOLVED, from ∗35·101 ·102 ·103. The other two, ·24 and ·241, inherit EXACT-ANALOGUE, and PARTIAL with omissions, since ∗36·11 is itself PARTIAL. 180 and 208 of the 287 go back to a PARTIAL route.
Pages 291 and 292 were read on their images for this graph: the notice, and every reference of ∗36, stand as the audit has them (Michigan copy; one reader, Claude). No route of ∗36 uses p. 257 or p. 272, and none has an exchange of quantifiers.

**∗37, plural descriptive functions:** 35 EXACT, 28 EXACT-ANALOGUE and 69 PARTIAL. ∗20·57 is wanting at 42 routes and ∗20·59 at 22. ∗37·171 has an exchange of quantifiers that PM do not cite (∗11·2).
**A citation in running text: p. 308.** Before ∗37·7 PM say that the hypothesis E!! R⃗“β or E!! R⃖“β "is always verified, in virtue of ∗32·12·121. Hence the following applications of ∗37·6 ff." Ten of the propositions that follow need one of the two and print neither (∗37·702 ·703 ·706 to ·713). The graph follows the sentence there as a printed citation (`IN_THE_TEXT`), with a place of its own, "running text, before the entry". The audit's `P308-CITATIONS.csv` must have the same routes, references and classes, or the build stops. **Eight EXACT-ANALOGUE classes rest on this** (`text-citations.csv`); ·71 and ·711 are PARTIAL either way. The reading is the coordinator's and provisional (`fidelity-standard/STANDARD.md` §4.9); Codex supports it and accepts each of the ten uses (review of ∗37, 3). Against it: PM print the reference at ∗37·7 ·701 ·704 ·705 ·79 ·791 all the same. The verdicts are in `REVIEWED_TEXT`, and a class that rests on a refused reading stops the build.
**P. 272 at ∗37·8 and ·81.** Both classes, EXACT and EXACT-ANALOGUE, rest on the notice, and Codex accepts both (review of ∗37, 4). At ·81 PM print no line; the audit has turned that of ·8. To check them the graph writes R“β out by ∗37·01 and by nothing else, so "S̆" stays where it is: that xS̆y is ySx is ∗31·11, a proposition. The first record of ·8 had used it, and the audit has corrected that.
Without p. 308 ∗37 would have 20 EXACT-ANALOGUE routes for 28, and without p. 272 34 and 27 for 35 and 28. P. 257 is used at ∗37·43 and ·431, both PARTIAL on other grounds.
"Similar proof" stands without a number at eight routes; the model is taken to be the demonstration next before (`KNOWN_DIFFERENCES`), which Codex finds reasonable at each (2.3). On p. 305 a remark after the proof of ∗37·52 names ∗37·05 and ·7, and is no part of it (`REMARKS`).
With ∗37 there are 322 EXACT routes; 185 inherit PARTIAL by the printed citations and 214 by the expanded graph, and 25 inherit UNRESOLVED in both. Of the 35 of ∗37 these are 24, 27 and two (∗37·41 ·8). 205 and 237 of the 322 go back to a PARTIAL route.
For this graph the sentence of p. 308, the last lines of that page and ∗37·74 to ·772 on p. 310 were read on their images (Michigan copy; one reader, Claude). The rest of pp. 293 to 310 was read by the audit and by a second Claude, on the same copy.

**Second proofs.** Where PM add another proof to an entry, its references are "second demonstration" and do not count for what the route inherits. Until PR #214 those of ∗14·131 (p. 187, "may also be proved as follows") were
counted with the first proof. It had no class then, so no figure was wrong; the first proof goes back to nothing PARTIAL.

**A citation that a definition makes empty** has a status of its own in `citation-status.csv`, "discharged by definition (T2)". It is not counted as a use. If a Lean proof
names the number all the same, the status says that too.

## 2. How the Lean layer is read

- **From the proofs, not from the sources.** Comments and names of files count for nothing. Constants that Lean
  makes for itself are looked through.
- **To a number, through any number of unnumbered lemmas.** `how` says whether the use is direct, `through`
  names the Lean result that was met.
- **It stops at two kinds of theorem**, and `proof_stops_at` in `declarations.csv` records it.
  `completeness`: the derivation comes from truth in all models, so it is built from no earlier proposition.
  `transfer`: a theorem proved by induction on derivations names every rule of a calculus, once for each case.
  Counting that as use would make everything depend on everything.
- **Rules of a calculus carry PM's numbers** (`RULES`): detachment is ∗1·1, ∗1·11 and ∗9·12 at once.
- **One theorem can serve several numbers**: ∗20 and ∗21 share most of theirs, and `six`, `seven` and `twelve`
  state several propositions of ∗13 together. `note` says so.

## 3. What it cannot show

1. "Not used under its number" does not mean that the step is missing or that the route is wrong. The Lean proof may
   prove the step again in an unnumbered lemma. It marks a place to look at. Whether a route follows PM is a
   judgement. The classes of CC-126 (`class_cc126`, the local class) cover 902 routes: the 25 of PR #189, the
   102 that PR #186 called exact, the 72 of ∗22, the 72 of ∗23, the 70 of ∗24, the 70 of ∗25, the 31 of ∗30, the 25 of ∗31, the 38 of ∗32, the 69 of ∗33, the 53 of ∗34, the 97 of ∗35, the 23 of ∗36, the 132 of ∗37, ∗14·111 and ∗20·6 (PR #213), and 21 others of ∗14, ∗20 and ∗21 (PR #216). The other words, in `route_older_wording`, are older and looser and are
   not classes. Where the audit of PR #200 proved a route again as printed, the new proof is the "printed route" and the
   older one is only a "proof".
2. A number used by Lean need not be *needed*. For necessity see `handover/cc-120/MINIMAL-DEPENDENCIES.csv`.
3. M2 (∗9 to ∗11) and M3 (∗12 to ∗37) are separate object languages. A theorem of one is not a premiss in the other,
   so where ∗14 cites ∗10·35 there can be no Lean edge, and the status says so.
4. M3 takes detachment and ∗1·2 to ∗1·6 as rules, and tautologies are proved in one step. A cited proposition of ∗2 to ∗5
   then has no trace: "propositional step, not under its number".
5. The class `broad` for `Trace` says that the calculus *allows* ∗9·1 at a matrix with quantifiers. Which results use it
   there is the subject of CC-134: the layer `strength` and `restricted-star9.csv`. A verdict is about the calculus `Hist`
   as defined in Lean. Whether `Hist` is what PM intend is a matter of reading: p. 134 states the convention that single letters are
   elementary, p. 136 introduces ∗9·1 as the passage from elementary to first-order propositions, and line (3) of ∗9·21, p. 139, goes beyond both.
   So `Hist` is called the elementary-restriction reconstruction, and not the historical calculus. `Prac` is a separate reconstruction of the practice that PM's printed proofs show.
   How the calculi compare in strength is not in the graph: see `handover/cc-155/COMPARISON.md` of PR #209.
6. The transcription is Project Gutenberg no. 78050, not page images. It has PM's own errata of all three volumes worked in, without a mark. In ∗1 to ∗34 this
   touches five citations and a note: ∗31·16, ∗33·16, ∗33·26 and the note after ∗32·35, described above; ∗5·11 cites ∗2·5 and ∗5·12 cites ∗2·51, where the page of 1910 has ∗2·51 and ∗2·52 according to the errata. These edges say so in `note` (PR #225, §8).
   A family name such as *Transp* is kept as a
   name, with its members beside it; PM do not say which is meant. "Comment" takes in remarks on later sections.
7. The premisses are those listed in `PREMISSES` and the register. A condition of another kind, such as a typing
   condition, is not an edge.

## 4. Files

| File | |
|---|---|
| `sources.json` | the commits put together; no branch is merged or changed |
| `assemble.py` | lays them over one another in a scratch directory, compiles, extracts |
| `ExtractDeps.lean` | reads types and proof terms from the compiled modules |
| `printed_citations.py`, `printed-citations.csv` | index of the printed citations of ∗1 to ∗14, ∗20 to ∗25 and ∗30 to ∗37 |
| `build_graph.py` | builds the tables below, and runs the checks of §5 |
| `nodes.csv`, `edges.csv`, `declarations.csv`, `citation-status.csv` | the graph |
| `prose-references.csv` | the numbers in running text at audited routes, and what each is taken for |
| `notice-routes.csv` | the routes that use p. 257, p. 272 or p. 291, and whether a class rests on it |
| `text-citations.csv` | the routes at which a citation in PM's running text is followed (p. 308), and whether a class rests on it |
| `fidelity.csv` | local and inherited class of each audited route |
| `inherited.py`, `INHERITED-FIGURES.md` | the two figures for inherited PARTIAL, and the scope of each; the five readings; how far each notice of PM reaches |
| `inheritance-readings.csv` | for each route and each of the five readings: the inherited class, the routes that decide it, the PARTIAL routes behind it |
| `audit-steps.csv` | every tacit or left-out step of the audits, read from their tables without the code that makes the edges |
| `impact.py`, `IMPACT.md`, `impact-*.csv` | what stands on the PARTIAL routes and on the unaudited numbers |
| `sensitivity.py`, `SENSITIVITY.md`, `sensitivity-*.csv` | direct, transitive, overlapping and jointly necessary dependence on the PARTIAL routes |
| `restricted-star9.csv` | one row for each of the 130 verdicts of CC-134, with the printed route followed twice, and what PR #203 adds: `HistX`, `Hist911`, a lower bound for the repetitions of ∗9; and what PR #212 adds: `Prac` |
| `citation-crosscheck.csv` | where the hand-made citation tables differ from the transcription |
| `GRAPH.md` | figures |

## 5. Checks

- Every axiom report recorded in `handover/*/VERIFIED-DECLARATIONS.csv` for this stack (not those of the older CL programme, on other branches) is recomputed from the graph and compared. This
  tests the extraction: one missed use of an axiom would show.
- It stops if a declaration is an axiom, if a name in a table is not declared, and if a numbered result is stated for a
  calculus that is not classified.
- It stops if a class is not one of the six, and if the tables of PR #196, #203 and #212 disagree with one another or, for `Hist911` and `Prac`, with their Lean theorems.
- It stops if a verdict of CC-134 and the statement of its Lean theorem disagree: which calculus is named, and whether it is denied.
- Every inherited class of the audits, under each of the four readings that they have, and every list of routes that decides it are worked out again from the class tables. It stops at any difference, and also if
  `INHERITED-FIDELITY.csv` and `ROUTE-CLASSES.csv` of one section disagree. This checks the audits against their own citations. It does not check the citations against the page.
- Where two readings name different routes behind a number, the difference must come from a route with a model (∗23, ∗25) that the number goes back to, and from what that route is given in the one reading and not in the other (`check_sources`).
  The routes that decide the class are compared as well as the PARTIAL ones. Codex found, 30 December 2026, that a changed list of deciding routes at a number with no model behind it had passed the check made for ∗31.
- Every tacit or left-out step of the audits is counted by source, target, rule, whose it is and lemma, and as often as it occurs (`audit-steps.csv`), and compared with the edges. So a lost edge is seen even where another step has the same target.
- Every left-out reference must have a notice of PM that reaches it: its place, its targets and the pages named in the record (`NOTICES` in `inherited.py`). The analogies of pp. 226 and 241 carry the notice of p. 221 to ∗23 and ∗25 and no further.
  Pages are read as numbers and short ranges. What ∗23 or ∗25 leaves out must be left out in the model as well, and as often, and the record must name that model (`not_carried`).
  How the two later notices apply is the provisional choice of the project's coordinator, on 30 December 2026, after Codex's reading. Both were read on the page images as well (Michigan copy, pp. 257 and 272; one reader, Claude).
  - **P. 257, applied:** from ∗32·14, for ∗20·57 and nothing else, where a descriptive expression has been shown identical with a class and a property of the class is asserted of the expression. `T4-STEPS.csv` must name the `identity`, the `property_transferred` and the lemma, and `identity_between` must say "classes". The build refuses a bare capital letter or Cnvʻ on either side, and stops if the lemma is no theorem that a Lean proof of the number uses. That the lemma proves this identity, and that both sides are classes, only the audit can say. It covers no change of scope, no turning round of an identity and no assumption of existence. ∗32 is the first section to use it.
  - **P. 272, switched on since Codex's review of ∗34 (4.4), provisionally:** from ∗34·3 inclusive, for ∗11·11, ∗21·43 and, under a hypothesis, ∗11·3; for classes ∗10·11, ∗20·43 and ∗10·21. `T4-STEPS.csv` must give the `last_line` and the `proposition`, with PM's dots. `equality_ending` reads the scope from the dots and refuses what they do not settle: "p .⊃. xRy :≡: xSy" is another formula than "p .⊃: xRy .≡. xSy". The hypothesis must be written out in the proposition, so that the argument letters can be looked for in it. A malformed line is refused: a bracket closed by another kind or before it is opened, an empty bracket, a sign with nothing on one side (`well_formed`, which states the grammar). `ending_checked` must be "yes": the audit has compared the line with the page, and seen that the letters are of the kinds taken and the argument letters have the right types and are not free in the hypothesis. `ending_form` is "as printed" or "normalized", and with the second `ending_as_printed` has PM's words. `ending_obligations` must be "none". These fields have fixed words, and nothing is read from prose. Each side must be a `term`, a relation or a class as the line asks for, so that "(P=Q)=S" is refused. A description is written with "℩" or "ʻ" and in no other way; the upright iota, with which "(ια)(fα)" had passed, is no letter here (Codex, review of ∗33, 7). A description on either side is refused whatever the record says, for two descriptions that describe nothing hold of the same arguments and are not equal. The body of an abstract must be a `formula`, so that "ẑ(12)" is refused, and so is any digit (Codex, review of ∗34, 4.3).
    "x(ẑŵ(zRw))y" is refused for its brackets though it is good: it is entered with braces, "x{ẑŵ(zRw)}y", as normalized. **To pass is necessary and never sufficient.** The check sees signs, dots, brackets and kinds, and not what a formula says, nor whether PM's own words in `ending_as_printed` say the same.
    `notice-routes.csv` and `GRAPH.md` list every route that uses p. 257, p. 272 or p. 291 and whether its class rests on it. The first ones that rest on p. 272 were to be reviewed one by one (`REVIEWED_ENDINGS`). They are 16 routes of ∗35, and Codex has accepted each (review of ∗35, 3), as it has the two of ∗37. `REVIEWED_ENDINGS` has the verdict, "accepted" or "refused", and a class that rests on a refused use stops the build. While a use waits for review, `INHERITED-FIGURES.md` says how the figures would stand without it (`without`).
    **Since that review a description is refused in the hypothesis too,** and not only in the two sides: "ᗡʻP ⊂ α .⊃. P | α↿R = P | R" (∗35·48) had passed, against the standard's own rule. This is the coordinator's provisional decision. Codex thinks that the notice could safely reach an unchanged hypothesis with a description, and then ∗35·48 would be EXACT and ·481 EXACT-ANALOGUE. A letter bound twice at one place, as in "ûû(uRu)", is refused as well.
    Where PM's line has "↿", "↾" or "↑", the audit writes it out by ∗35·01 to ·04. `written_out` does the same from PM's words in `ending_as_printed` and compares; two sides that are wrong in the same way had agreed with each other.
    Until Codex's review of ∗36 (6.1) it took "S | R↾β" for S | (R↾β), though by PM's own rule for brackets, ∗35·25, it is (S | R)↾β; and it could catch a free letter. Now ∗35·24 ·25 ·27 are followed, bound letters are compared by what they bind (`canonical`), and a hypothesis is taken off and compared, where all endings with one had been refused. A grouping for which PM have no rule is refused, and so is "∸S | R↾β" without a bracket at the complement. None of the 16 accepted endings was affected.
    **For ∗37, not yet reviewed by Codex:** "“" is written out by ∗37·01, R“β = x̂((∃y).y∈β.xRy). It is refused beside "↿", "↾", "↑" or "⥏" unless PM's grouping is plain: "α↑S̆“β" is good, "R“α↑β" needs its bracket. The letter under "(∃y)." is compared by what it binds, where the quantifier begins the bracket and only single dots follow; elsewhere it must be the same letter.
    This check is a narrow one. Where the quoted words have none of the signs it has nothing to do and passes; and whether a line turned by us follows from the line of the model it cannot see.
  - The evidence stands at the end of `note` as JSON. Until Codex's review of ∗32 (8.2 A) the fields were joined by " | ", which is also PM's relative product, so that "R = S | T" came back as "R = S" and was let through. No route used that notice.
  - A route that leaves out a reference under either keeps its local class and still inherits, in the readings with omissions, what stands behind that reference. ∗20·57 is itself PARTIAL.
- The printed citations of every audit whose routes have demonstrations of their own (∗14, ∗20 to ∗22, ∗24, ∗30 to ∗37) are compared with the index, number by number (`audited_citations`). It stops at any difference but those in `KNOWN_DIFFERENCES`, each with its reason.
  For ∗24 and ∗30 to ∗37 names such as *Comm* are compared as well. ∗30 has no difference in numbers. ∗31 has five: a definition that the audit names and PM do not (∗31·14 ·16), and the model of a "similar proof" (∗31·15 ·22 ·24). ∗32 has seven, all of the second kind (∗32·15 ·241 ·31 to ·35). ∗33 has 20, all at a "similar proof" or where nothing is printed. ∗34 has five, all at a "similar proof" (∗34·203 ·24 ·26 ·28 ·703). ∗35 has nine, all of that kind (∗35·452 ·453 ·454 ·461 ·462 ·481 ·672 ·86 ·882), ∗36 none, and ∗37 eight, all "Similar proof" (∗37·201 ·211 ·221 ·301 ·311 ·401 ·502 ·52). From ∗33 on the list by lines has a column `printed_here`, which must hold what the page has, numbers and names ("none" where the route follows a model, since the lines there are ours), and nothing is taken from its prose (Codex, review of ∗33, 6.1). The list by lines of ∗24 leaves out a printed *Transp*, *Exp* or *Imp* at five numbers (`NAMES_NOT_LISTED`); these are propositional steps, and no class turns on them.
  From ∗30 on an audit must also have `citations_as_printed`, which must be what the index has, numbers and names, with PM's own later corrections undone. Until ∗31 it was compared with the other two columns of the audit only. The stronger comparison found that the column of ∗30 leaves out a printed *Comm*, *Imp* and *Ass* at ∗30·341 ·36 ·37 ; the audit has added them since, so `NAMES_NOT_IN_FULL` is empty.
  `citation-crosscheck.csv` is the older comparison, with the hand-made tables of ∗10 to ∗22.
- Every audit must have the inherited fields that its kind of proof calls for (`check_columns`). Until 29 December 2026 a field was compared only if it was there; Codex found it, and that the notice of p. 223 was entered as p. 222. No figure changed.
- `Tests/test_dependency_graph.py` has the negative controls.

### Known limits, found by Codex on 30 December 2026 and not mended

Codex checked the evidence now in the tables and found none that relies on these faults. They limit what the checks can vouch for in later chapters, so they should be mended before the checks are used for new endings. Details are in [its last look](../../../reviews/codex/16-star37-last-look.md).

- **`canonical` (`inherited.py`) can take two different expressions for one.** It changes the letters inside the fixed relation names `sg` and `gs` as if they were bound letters. It can also refuse a correct renaming that keeps `sg`. This is the most important one.
- **`written_out` does not compare the two sides of the quoted proposition** where a turned line is given as well. An inconsistent record can pass.
- **The check of the p. 308 table (`text_citations`)** lets through a contradictory duplicate row, an empty or a better class "without the sentence", and a second, wrong reference after a right one. The list of reviewed numbers is made from the table, so a later entry would count as reviewed without having been.
- **`exchange` does not check `order_after`,** neither its kind of quantifier nor that it is the exchange that was needed.
- **`operand` is strict about redundant brackets** and can refuse a correct record. That authorizes nothing false.
- **`whole_proofs` is a rule of thumb** for telling which demonstrations are complete.
- **PR #192 is read from GitHub** at a fixed commit. Its contents cannot change unnoticed, but if GitHub stopped serving it, the graph could not be rebuilt. A lasting copy would be better.

## 6. Reproduction

Lean 4.35.0 and Python 3.10 or later, from the repository root, with the commits of `sources.json` fetched:

```sh
git fetch origin refs/pull/192/head                                      # the one external input, see below
python3 Research/Dependencies/graph/assemble.py /tmp/graph-tree          # about 5 minutes on 4 cores
python3 Research/Dependencies/graph/build_graph.py --root /tmp/graph-tree --raw /tmp/graph-tree/raw.txt --check
python3 -m unittest Tests.test_dependency_graph
```

**One external input.** Every commit of `sources.json` but one is in the history of the pull requests that go into `main`. `ad5fc30f`, PR #192, stays out of the merge and is marked `external`. GitHub
keeps it under `refs/pull/192/head`, also when its branch is deleted, and the workflow fetches it from there. It alone has `Research/M2/TracePerm.lean` and `Research/M3/CaseRuleForms.lean`; the handover
inventory (`scripts/round_inventory.py`) reads it too. No numbered result, edge or class of the graph comes from these two files: they count among the compiled modules and the 18 axiom reports of `cc-137` only.

`printed-citations.csv` is made by `printed_citations.py` from
<https://www.gutenberg.org/cache/epub/78050/pg78050-images.html>; the copy used has SHA-256
`080479efccf705a165c5c7699ea1c66d239c7d639db0a6c12e8a2087ebf44ec9`.
