# What a formal verification of *Principia* verifies

Duet, 29 December 2026. Part of the special assignment. An analysis for Jack to use or reject. It is not a draft in his name.

## 1. The thesis

> Interpretive judgements determine what is verified, while formal derivations supply evidence capable of revising those judgements.

It has two parts. The first is a claim about content: "∗13·195 is verified" has no truth value until someone has fixed what "=", "predicative"
and "(∃y)" are. The second is a claim about evidence: the derivation is not only downstream of the reading. It can count against it.

As a general thesis it is not new (see `Literature/NOVELTY-ASSESSMENT.md`). The question here is what this project adds to it.

## 2. Four things that are easily run together

| | Question | What settles it | Can the kernel settle it? |
|---|---|---|---|
| Correctness | Does the formula follow in the calculus? | the proof checker | yes |
| Textual accuracy | Is this what is printed? | the page | no |
| Historical fidelity | Is this proof the printed proof? | the page, a standard, a reader | no |
| Interpretive justification | Is this calculus a fair reading of the book? | argument from the text | no |

The project keeps them apart better than any other I examined. The places where it slips are places where a word from one row is used
in another. "EXACT" sounds like a word of the third row and is defined by a rulebook that contains judgements of the fourth.

## 3. How a derivation bears on a reading: cases

1. **It refutes a text.** ∗23·81 is false as printed. A small model shows it. The authors' errata of 1912 confirm it. Here the formal
   evidence was right and could be checked against a document. This is the strongest case in the project.
2. **It shows a gap and does not choose the repair.** The last line at ∗14·111 is false as printed. The statement fixes the mended
   formula, but not whether the authors' erratum gives it. That depends on how one counts "second".
3. **It shows a reading to be too weak.** On the absolute reading of ∗9, propositions that the authors use cannot be derived. That is evidence
   against the absolute reading, on the premiss that the authors used what they were entitled to. The premiss is interpretive.
   A defender may say that the authors slipped, and for ∗9·31 Landini says just that.
4. **It separates two readings.** By p. 56 and by p. 172 the predicative functions differ, and models tell the theories apart. The
   derivation makes the choice matter. It does not make the choice.
5. **It shows a silence.** The authors never cite ∗13·16 at the elimination rules. The formal proof needs it. That is evidence about their
   habits: they treated "=" as symmetrical without thinking of it as a step.
6. **It was evidence for nothing.** Several theorems said to show soundness or underivability had a hypothesis that no
   derivation meets. They were accepted by the kernel. The error was found by reading, not by proving.

Case 6 matters most for the thesis. A derivation is evidence about a reading only if someone has judged that its
statement says what it is taken to say. So the second part of the thesis presupposes the first *at every step*. The two do not
alternate as equal partners. **Derivations constrain interpretation only through interpreted statements.**

## 4. Is it circular?

The objection: if the reading fixes what is verified, the verification cannot test the reading.

The reply is that a reading is not one choice. It is a set of choices made at different places and for different reasons. The definition of
"predicative" is fixed on pp. 56 and 172. Its consequences come out at ∗13·101 and ∗20. The authors say independently what they expect there.
A mismatch at the far end is evidence against the choice at the near end. The test is holistic, as in the empirical sciences, and it has the same
weakness: a mismatch does not say which choice is to blame. Case 3 shows this.

What would make it circular is a standard adjusted after each result until the classes come out well. The standard here has gone from 1.0 to 2.3 in a few days.
The versions are recorded and the classes were changed in both directions (∗23·74 down, ∗23·81 up). That is a sign of
health, and it is also the point a critic will press.

## 5. What the counts show

- Two readers with one rulebook agreed on 87 of 100 routes (κ = 0.80). The rulebook can be applied.
- Two rulebooks on 430 propositions agreed on 48% (κ = 0.16). **The rulebook makes most of the difference.**
- 137 of 193 routes that match the page depend on one that does not. Fidelity of parts does not add up to fidelity of the whole.

The third point is the best philosophical result in the project. Correctness is inherited: if each step is right, so is the whole. Fidelity
to the page, as defined, is not. So "verified" and "faithful" have different logics, and a claim about a corpus must say which it means.
A caution: 137 counts any path, however long, and much of it runs through two routes on one page.

## 6. A narrower thesis which the evidence supports

> Fidelity to a historical proof is a relation to a rulebook. It is not inherited along citations as correctness is. Formal derivation bears on
> interpretation in at least the six ways above, and in each the bearing passes through a judgement about what the formal statement says.

I did not find this in the literature I could read. I would claim it only with that limit stated.
