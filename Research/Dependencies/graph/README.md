# Cross-section dependency graph (CC-143)

26 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Covers the formalized material through ∗22,
which PR #198 completes: all 72 propositions of ∗22 have Lean results.

`GRAPH.md` gives the figures. This file says what they mean.

## 1. Six layers, never mixed

| `layer` in `edges.csv` | An edge from n says | Read from |
|---|---|---|
| `printed` | PM cite this number or name in the entry n | the transcription (`printed-citations.csv`) |
| `lean` | the elaborated Lean proof of a result for n uses the result or rule for that number | the compiled modules |
| `reading` | in our reading, the printed proof of n uses this number and does not cite it | hand-made tables: `cc-126/ROUTE-CLASSES.csv`, `audit-186/ROUTE-CLASSES.csv`, `cc-142/STAR-22-INVENTORY.csv`, and from ∗22·54 on `cc-142-rest/STAR-22-REST-ROUTES.csv`, which replaces the forecasts of the inventory. Only for the routes that have a class |
| `assumption` | the *statement* of a result for n mentions a reconstruction assumption (`handover/cc-120/ASSUMPTION-REGISTER.csv`) or states a premiss | the compiled statement, definitions written out |
| `extension` | a result for n is stated for a calculus, or with an assumption, that goes beyond the text | the same, with the table `CALCULI` in `build_graph.py` |
| `strength` | n is not derivable in the calculus with ∗9·1 at elementary functions only, for elementary letters; the target says what ∗9·1 would have to allow. ∗9 to ∗11 only | `cc-135/STAR-9-10-11-DEPENDENCIES.csv`, checked against the statement of the Lean theorem it names |

`citation-status.csv` sets `printed` and `lean` side by side. That is a comparison, not a further layer.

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
   judgement. The classes of CC-126 (`class_cc126`) cover 199 routes: the 25 of PR #189, the
   102 that PR #186 called exact, and the 72 of ∗22. The other words, in `route_older_wording`, are older and looser and are
   not classes. Where the audit of PR #200 proved a route again as printed, the new proof is the "printed route" and the
   older one is only a "proof".
2. A number used by Lean need not be *needed*. For necessity see `handover/cc-120/MINIMAL-DEPENDENCIES.csv`.
3. M2 (∗9 to ∗11) and M3 (∗12 to ∗22) are separate object languages. A theorem of one is not a premiss in the other,
   so where ∗14 cites ∗10·35 there can be no Lean edge, and the status says so.
4. M3 takes detachment and ∗1·2 to ∗1·6 as rules, and tautologies are proved in one step. A cited proposition of ∗2 to ∗5
   then has no trace: "propositional step, not under its number".
5. The class `broad` for `Trace` says that the calculus *allows* ∗9·1 at a matrix with quantifiers. Which results use it
   there is the subject of CC-134: the layer `strength` and `restricted-star9.csv`. A verdict is about the calculus `Hist`
   as defined in Lean. Whether `Hist` is what PM intend is a matter of reading: p. 134 states the convention that single letters are
   elementary, p. 136 introduces ∗9·1 as the passage from elementary to first-order propositions, and line (3) of ∗9·21, p. 139, goes beyond both.
6. The transcription is Project Gutenberg no. 78050, not page images. A family name such as *Transp* is kept as a
   name, with its members beside it; PM do not say which is meant. "Comment" takes in remarks on later sections.
7. The premisses are those listed in `PREMISSES` and the register. A condition of another kind, such as a typing
   condition, is not an edge.

## 4. Files

| File | |
|---|---|
| `sources.json` | the commits put together; no branch is merged or changed |
| `assemble.py` | lays them over one another in a scratch directory, compiles, extracts |
| `ExtractDeps.lean` | reads types and proof terms from the compiled modules |
| `printed_citations.py`, `printed-citations.csv` | index of the printed citations of ∗1 to ∗14 and ∗20 to ∗22 |
| `build_graph.py` | builds the tables below, and runs the checks of §5 |
| `nodes.csv`, `edges.csv`, `declarations.csv`, `citation-status.csv` | the graph |
| `restricted-star9.csv` | one row for each of the 130 verdicts of CC-134, with the printed route followed twice |
| `citation-crosscheck.csv` | where the hand-made citation tables differ from the transcription |
| `GRAPH.md` | figures |

## 5. Checks

- Every axiom report recorded in `handover/*/VERIFIED-DECLARATIONS.csv` for this stack (not those of the older CL programme, on other branches) is recomputed from the graph and compared. This
  tests the extraction: one missed use of an axiom would show.
- It stops if a declaration is an axiom, if a name in a table is not declared, and if a numbered result is stated for a
  calculus that is not classified.
- It stops if a verdict of CC-134 and the statement of its Lean theorem disagree: which calculus is named, and whether it is denied.
- `Tests/test_dependency_graph.py` has the negative controls.

## 6. Reproduction

Lean 4.35.0 and Python 3.10 or later, from the repository root, with the commits of `sources.json` fetched:

```sh
python3 Research/Dependencies/graph/assemble.py /tmp/graph-tree          # about 4 minutes on 4 cores
python3 Research/Dependencies/graph/build_graph.py --root /tmp/graph-tree --raw /tmp/graph-tree/raw.txt --check
python3 -m unittest Tests.test_dependency_graph
```

`printed-citations.csv` is made by `printed_citations.py` from
<https://www.gutenberg.org/cache/epub/78050/pg78050-images.html>; the copy used has SHA-256
`080479efccf705a165c5c7699ea1c66d239c7d639db0a6c12e8a2087ebf44ec9`.
