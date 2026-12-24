# Literature and other formalizations (CC-088)

24 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Continues `handover/cc-065/LITERATURE-REVIEW.md`. **No claim of priority or novelty.**

## 1. What was examined

| Source | State |
|---|---|
| L. Elkind, [*The Principia Rewrite*](https://logicalatomist.github.io/principia/), Coq, [source](https://github.com/logicalatomist/principia) at `3f3bfc0` | **source code examined** |
| A. Naguib, PM in Lean 4, [source](https://github.com/ndrwnaguib/principia) at `3e3da30` | **source code examined** |
| *Stanford Encyclopedia*, [Notation in PM](https://plato.stanford.edu/entries/pm-notation/) §7; [*Principia Mathematica*](https://plato.stanford.edu/entries/principia-mathematica/) | read, in the parts used |
| M. R. Holmes 2011; E. Palmgren, arXiv 1704.06812 | read in part (CC-063) |
| A. Church 1976 | public extract only |
| A. Peressini, ["Cumulative versus Noncumulative Ramified Types"](https://projecteuclid.org/euclid.ndjfl/1039700745), *NDJFL* 38 (1997), 385–397 | **unread**; a [review](https://portal.mardi4nfdi.de/wiki/Item:Q1130235) seen through a search summary |
| E. Mares, ["The Fact Semantics for Ramified Type Theory and the Axiom of Reducibility"](https://projecteuclid.org/euclid.ndjfl/1179323266), *NDJFL* 48 (2007), 237–251 | **unread**; opening of the abstract, through a search summary |
| G. Landini, *Russell's Hidden Substitutional Theory* (1998) | **unread**; through the *Stanford Encyclopedia* and Wahl 2011 |
| J. Myhill 1974; F. P. Ramsey 1925 | **unread**; at second hand |

Project Euclid answered with a check for browsers. It was not bypassed.

## 2. Three formalizations of PM

| | Elkind, Coq | Naguib, Lean 4 | This project |
|---|---|---|---|
| Range found | ∗1–∗5; 200 theorems | ∗1 to ∗2·6; 55 theorems | ∗1–∗5; ∗9–∗14 in several calculi |
| Embedding | shallow: PM's propositions are Coq's `Prop` | shallow: Lean's `Prop` | Section A shallow; from ∗9 **deep**: formulas, derivations and models are objects |
| PM's primitive propositions | proved in Coq from classical logic and propositional extensionality | theorems of Lean | rules of an inductively defined derivation |
| Types and orders | none found | none found | ramified types with orders |
| ∗12 | none found | none found | assumption of each theorem; never a Lean axiom |
| Gaps in proofs | no `Admitted` found | no `sorry` found | none, checked in CI |

"None found" describes the commits named. A shallow embedding cannot say that something
is *not* derivable in PM's system. That is why ours is deep from ∗9 on, not a merit in
the propositional part, where theirs keep closer to PM's printed proofs.

## 3. Claim by claim

| Our statement (about our calculi) | Nearest thing found | Relation |
|---|---|---|
| Bind predicative function variables only; ∗12·1 at expressions | Landini 1998 **as the *Encyclopedia* reports it**: only predicative functions are values of bound variables; other letters are schematic and replaceable by formulas | the same two choices. He should be read before anything is said of them |
| "Predicative": matrix or order | *Encyclopedia*, Notation §7: reconciling ∗12's statement with the Introduction's "is a problem for scholars" | **the problem is known.** We add exact conditions under which the readings agree |
| With ∗12·1 and ∗12·11 the readings part at three arguments (`expressions_separate`) | nothing in what was read | not met |
| ∗12·11 gives ∗12·1 for expressions, not letters (`descend`, `letter_chain`) | nothing in what was read | not met |
| Reducibility is not derivable without the axiom | Ramsey (through Wahl); Hilbert (through Dean and Walsh); Myhill (through Linsky) | the point is old; the models are ours |
| ∗13·101 is weaker than ∗12·1 | Linsky 1990, p. 137: ∗12·1 is "possibly a stronger principle than is needed" | makes the remark exact for our calculus |
| Exact matching of types; no cumulation | Peressini 1997, by its review: noncumulative theories do as well with the paradoxes; cumulation does not remove the need for reducibility; without it one must give up circumflexion or restrict to predicative functions | neighbouring question. **Unread, and it bears on CC-060** |
| Functions of functions need not be extensional (`ext_not_derivable_M3`) | PM itself, Introduction ch. III and ∗20 | PM's own view; ours is a proof of underivability |
| Second semantics, not extensional (`Structures.lean`) | Mares 2007 gives a semantics of facts for ramified types, by its abstract | **unread; no comparison possible** |
| No ∗12·1 needed in ∗14 (`star14_17_without_reducibility`) | nothing in what was read | not met |
| ∗14 as elimination of incomplete symbols | standard since PM; many treatments | nothing distinctive claimed |
| Types can be inferred mechanically | Holmes 2011, a type checker | his; we have none |
| Constructive reducibility | Palmgren | outside our work |

"Not met" describes our reading, which has large gaps. A search for machine-checked work on
the metatheory of ramified types found none; that proves nothing.
