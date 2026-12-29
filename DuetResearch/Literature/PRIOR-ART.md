# Prior art (DU-025, DU-026, DU-027)

Duet, 29 December 2026. What I read, and how much of it, is in the note field of `BIBLIOGRAPHY.bib`.

## 1. The main result

**The nearest prior work is not Elkind or Naguib. It is Will McGinnis's Lean project, and it reaches much further than the
repository says.** (F-13, F-14, F-16.)

At commit `dc79b18` (27 December 2026, release 16.5.0) its README claims 3,090 of the 3,235 numbered assertions of Volume I, and
eight chapters of Volume II. I read sources and documents and compiled nothing, so the counts are the author's.

| Subject here | What McGinnis has | Where in his project | Cited in this repository? |
|---|---|---|---|
| Deep embedding of the calculus with a ledger of each printed demonstration | ∗2–∗5, ∗9, ∗11–∗25 and most later chapters; labels `pm-lines`, `pm-lines+extra`, with reasons, unused citations and "glue" | `docs/FIDELITY.md`, `data/star*_ledger.json` | in part (cc-135, cc-142, cc-145, cc-170, #210), at `2cb3fd4` |
| ∗9 by its own method | four readings of the scope definitions, the flaw of ∗9·31, ∗1·2–∗1·6 for every proposition of ∗9, agreement with ∗10 | `PM/Found9/`, `docs/STAR9_*.md` | no |
| Predicative by order against predicative by matrix | four styles; equal with reducibility, no two equal without | `PM/StylesEquiv.lean`, `PM/StylesDiffer.lean`, 3 December | no |
| Which propositions need reducibility, and equivalence with ∗13·101 | 14 of ∗13 and ∗14 proved equivalent to ∗13·101 over comprehension of the lowest order; nine more fail | `docs/PM_RAMIFIED.md`, `docs/REDUCIBILITY_MAP.md`, 22 December | no |
| Classes give reducibility (p. 60) | proved, with four variants where it fails | `docs/CLASSES_GIVE_REDUCIBILITY.md`, 24 December | no |
| Misprints and false lines | 42 false formulas in Volume I, sorted by who corrects them | `docs/FIDELITY.md` | no |
| The authors' statements about their own system | a table of claims with a status for each | `docs/PM_CLAIMS.md` | no |

The dates are those of his own changelog. The first commit of the present repository is of 16 December 2026, and its
`FirstOrderM2.lean` and `Star13Strength.lean` are of 23 December. I say nothing about who influenced whom. I found no sign
of copying in either direction, and the encodings are different.

His survey of other projects (`docs/FORMALIZATION_COMPARISON.md`) also lists **l-pommeret/Principia-Mathematica**, a deep
embedding with per-proposition records from ∗2 to ∗97. I did not read it. It has to be read before anything is claimed.

## 2. DU-026: the other formalizations, from their source

| | This project | McGinnis | Neo-Principia | Elkind | Naguib |
|---|---|---|---|---|---|
| Commit read | `b333df3`, `6c63e1f` | `dc79b18` | `e8a4653` | `3f3bfc0` | `3e3da30` |
| Prover | Lean 4 | Lean 4 | Rocq | Coq | Lean 4 with Mathlib |
| Embedding | deep | deep | shallow | shallow | shallow |
| Meaning of "proved" | derivable in the calculus | derivable in the calculus | true in Rocq, given admitted constants | true in classical Coq with propositional extensionality | true in Lean |
| Range | ∗9–∗25 and calculi | ∗1–∗62 and on, Vol. II in part | ∗1–∗5, ∗9–∗14, ∗20 in part | ∗1–∗5 | ∗1 and part of ∗2 |
| Types and orders | yes | yes | "we didn't type the propositions" | none needed | none |
| Fidelity recorded per proposition | five classes with a standard | two labels, extras and glue | no, a narrative audit | by a criterion in the article | comments |
| Inherited fidelity | **yes** | not found | no | no | no |
| Non-derivability results | yes | yes | no | no | no |

Three points from the source.

- **Elkind.** ∗1·01 is a theorem by propositional extensionality, `(P → Q) = (¬P ∨ Q)`. The primitive propositions are proved from Coq's logic.
  So his file cannot show what follows from the primitive propositions. It shows that the citations suffice as rewriting steps.
- **Neo-Principia.** Its rules of generalization and all of ∗9's rules are `Admitted`. McGinnis reports that four of these
  constants each imply `False`. For `n9_13`, φ Y → ∀ x, φ x, I checked it on paper: take φ x := x and Y := True. Its audit is candid, and it reports a repeated variable at ∗10·23.
- **Naguib.** ∗1·2 is proved by `simp_all`. It is a transcription into Lean, not a study of the calculus.

The search in cc-120, LITERATURE-COMPARISON.md §3 ("a search for others returned nothing else") missed Neo-Principia, McGinnis and
l-pommeret. The later handovers cite the last two. The sentence should be corrected where it stands.

## 3. DU-025: the literature on the logic

- **Church 1976** (through the *Stanford Encyclopedia*): ramified types with a system of levels. The project's use is
  consistent with that report. The article itself still has to be opened.
- **Landini 2000** (abstract): "A flaw in the system of *9 is discovered, but it is shown that with a minor repair the system is
  semantically complete". This anticipates any claim to have shown ∗9 complete.
- **Landini 1998, Peressini 1997**: not obtained.
- **Mares 2007** (abstract): a semantics by facts under which reducibility holds in natural conditions.
- **Dean and Walsh**: reversals in the history of second-order arithmetic. The method "prove the axiom back from the theorem" is
  old, and the project does well not to claim it.

Blocked: JSTOR, Project Euclid, Taylor and Francis, McMaster and the PhilSci archive could not be read from here. Nothing was done to get
round them. Landini 2000 is the first to get.

## 4. DU-027: formalization as a historical method

- **Elkind 2022** states a criterion of faithfulness: a formal proof is faithful when it "cites every theorem mentioned in the recipe
  and nothing beyond the development given earlier in *Principia*" (p. 19). He records omissions, a wrong citation at ∗5·23 (p. 20), that several
  faithful proofs may exist (n. 36), that a formalization "presupposes a specific interpretation of the argument" (p. 8), and that
  faithfulness cannot be checked by machine (p. 15).
- **Fuenmayor and Benzmüller 2019** describe formalization and interpretation correcting each other in a cycle, by analogy with the hermeneutic
  circle and reflective equilibrium.
- **Oppenheimer and Zalta 2011** and **Benzmüller and Woltzenlogel Paleo 2016** are cases in which a machine derivation changed the reading of
  a historical argument.
- **Avigad, Dean and Mumma** rebuild Euclid's proofs in a system meant to respect their form.
- **Weatherall and Wolfson 2026** discuss what a formal proof establishes when the match between the formal and the informal statement is in question.
