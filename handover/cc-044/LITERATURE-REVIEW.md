# Literature: ramification and reducibility (CC-028)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Continues `handover/cc-027/CONTRACTION-LITERATURE-REVIEW.md`. **No novelty is
claimed for anything in this project.** Pages are those of the source, seen in the
source, unless the entry says "as reported by"; for PM, those of the transcription.

## 1. Read

| Work | Read | What it settles here |
|---|---|---|
| A. N. Whitehead, B. Russell, *Principia Mathematica* I (1910), Gutenberg 78050 | Introduction ch. II §§ on orders and reducibility, pp. 51–65 in part; ∗12, pp. 168–175; ∗13, pp. 176–180 | the text formalized |
| B. Russell, *Introduction to Mathematical Philosophy* (1919), [Gutenberg 41654](https://www.gutenberg.org/ebooks/41654) | ch. XVII, pp. 189–192 | Russell's later view of the axiom |
| B. Linsky, "Was the axiom of reducibility a principle of logic?", *Russell* n.s. 10 (1990), 125–140, [McMaster](https://mulpress.mcmaster.ca/russelljournal/article/view/1775) | all | Church's system (p. 126 n. 2); identity and reducibility (pp. 136–137) |
| R. Wahl, "The Axiom of Reducibility", *Russell* n.s. 31 (2011), 45–62, [McMaster](https://mulpress.mcmaster.ca/russelljournal/article/view/2205) | all | formulations compared (pp. 46–47); Ramsey's counterexample (p. 58) |
| A. Urquhart, "Russell's zigzag path to the ramified theory of types", *Russell* n.s. 8 (1988), 82–91, [McMaster](https://mulpress.mcmaster.ca/russelljournal/article/view/1735) | pp. 88–90 | the 1906 forerunner; Chwistek, Copi, Myhill |
| D. J. O'Leary, "The Propositional Logic of *Principia Mathematica* and Some of Its Forerunners", *Russell* n.s. 8 (1988), 92–115, [McMaster](https://mulpress.mcmaster.ca/russelljournal/article/view/1717) | parts, by search for the primitives | ∗1·5 is the redundant primitive (p. 96) |
| *Stanford Encyclopedia*: ["Alonzo Church", suppl. F](https://plato.stanford.edu/entries/church/supplementF.html); ["Type Theory"](https://plato.stanford.edu/entries/type-theory/); ["The Notation in *Principia Mathematica*"](https://plato.stanford.edu/entries/pm-notation/); ["*Principia Mathematica*"](https://plato.stanford.edu/entries/principia-mathematica/) | the sections on ramification | a second account of Church (1976) |

## 2. Known only through others

| Work | Reported by |
|---|---|
| A. Church, "Comparison of Russell's Resolution of the Semantical Antinomies with That of Tarski", *J. Symbolic Logic* 41 (1976), 747–760 | Linsky 1990, p. 126 n. 2; SEP "Church", §4.3 and suppl. F |
| F. P. Ramsey, "The Foundations of Mathematics" (1925), in the collection of that name (1931), p. 57 | quoted by Wahl 2011, p. 58 |
| J. Myhill, "The Undefinability of the Set of Natural Numbers in the Ramified *Principia*" (1974) | Linsky 1990, p. 133 n. 11; Urquhart 1988, p. 89; SEP "Type Theory" |
| K. Gödel (1944), on reducibility as a comprehension principle | Linsky 1990, p. 135 |
| G. Landini (1998); E. Mares, *Notre Dame J. Formal Logic* 48 (2007), 237–251 | Wahl 2011, pp. 46–47 |
| P. Bernays, *Math. Zeitschrift* 25 (1926), 305–320 | O'Leary 1988, pp. 92, 96 |

## 3. Found, not reached

- **PhilArchive** answers automated requests with a check that needs a browser.
  That is an access control and was not worked around. It holds Zach's
  translation of Bernays 1926 and his 1999 paper.
- Refused by this environment's network rules: Cambridge (Church 1976; Myhill,
  "Report on some investigations concerning the consistency of the axiom of
  reducibility"), M. R. Holmes's pages (type checking for the ramified theory),
  E. Palmgren's pages and arXiv (an intuitionistic ramified theory in which a
  form of reducibility holds), the FOM archive.
- F. Kamareddine, T. Laan and R. Nederpelt's formal account of PM's ramified
  types: known from search results only.

The Kyoto repository could be reached and was not searched.

## 4. Findings that bear on the calculus

1. **The order convention agrees with Church's as reported.** Our stored number
   is his *order*, not his *level*. Both accounts make
   level 1 the predicative one. Details: `RAMIFIED-CALCULUS-SPECIFICATION.md` §3.
2. **Church's typing is cumulative**: an argument may be of type β "or directly
   lower" (Linsky, p. 126 n. 2). SEP says the same of the types of 1976 "in
   general". Our baseline is exact by decision; `CHas` is the cumulative variant.
3. **Church binds function variables of all orders; Landini only predicative
   ones** (Wahl, pp. 46–47). PM p. 173 supports Landini here. Our language is
   Church's.
4. **Reducibility as a schema.** On Wahl's account (p. 47) Landini treats the axiom
   as a schema and as the *only* comprehension principle. We separate
   comprehension from reducibility, as Church does. What theories B and D become
   without separate comprehension has not been studied.
5. **Identity.** Linsky (p. 137) remarks that reducibility may be stronger than
   ∗13·101 needs. `star13_101_not_reducibility` is a proof of that for this
   calculus.
6. **Counterexamples.** Ramsey's world, quoted by Wahl (p. 58), has an individual a
   such that for each atomic function some other individual agrees with a in all
   the rest; then (φ).φ!x ≡ φ!a has no elementary equivalent. The model `Ram` is
   of this kind, with a = 0.
7. **Russell's own judgement.** PM p. 63 rests the axiom on its consequences and
   says that it may prove "deducible from some other more fundamental and more
   evident axiom". By 1919 he sees no reason to believe it "logically necessary"
   and calls its admission "a defect" (*IMP*, p. 192). He adds that it "could
   perfectly well be stated as an hypothesis whenever it is used" (p. 190), which
   is how theories A to D treat it.
8. **PM considers a weaker form** (p. 61): any fixed order would do in place of
   the lowest. Not formalized.
9. **What is lost without the axiom.** SEP and Urquhart report Myhill's theorem
   that the natural numbers cannot be defined in the ramified system without
   reducibility. Nothing here reproduces it.

## 5. Contraction (CC-026)

O'Leary (p. 96) names ∗1·5 as the primitive that Bernays showed derivable. That
closes one gap of the earlier register. O'Leary's text was searched, not read
through, for the use of ∗1·2; no classification of the theorems of ∗2–∗5 by that
primitive was seen. Bernays's own text remains unread.

## 6. Still needed

1. Church 1976, pp. 747–760, against §3 of the specification.
2. Ramsey 1925, p. 57, in the original.
3. Myhill 1974, before anything is said about arithmetic.
4. Kamareddine–Laan–Nederpelt and Holmes, before calling this formalization
   anything but one among several.
