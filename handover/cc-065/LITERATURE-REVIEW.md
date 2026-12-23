# Literature (CC-063)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Continues `handover/cc-044/LITERATURE-REVIEW.md`. **No novelty is claimed.** Three
kinds of statement are kept apart: *primary* (the author's own text, read),
*secondary* (someone's account of it) and *ours* (reconstruction).

## 1. Read since CC-044

| Work | Read | Kind |
|---|---|---|
| A. N. Whitehead, B. Russell, *Principia Mathematica* I (1910), Gutenberg 78050 | Preface, pp. vii–viii | primary, transcription |
| A. Church, "Comparison of Russell's Resolution of the Semantical Antinomies with That of Tarski", *J. Symbolic Logic* 41 (1976), 747–760, [publisher's page](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/comparison-of-russells-resolution-of-the-semantical-antinomies-with-that-of-tarski/0E1F24F9F14EB30A01C164B536EDC5DE) | **the public extract only**; the paper is for sale and was not obtained | primary, in part |
| M. R. Holmes, "Polymorphic type-checking for the ramified theory of types of *Principia Mathematica*" (2 September 2011), [author's copy](https://randall-holmes.github.io/Papers/rttfinal.pdf) | pp. 1–5, 27–28, 38 | primary for his system, secondary for PM |
| E. Palmgren, "A constructive examination of a Russell-style ramified type theory", [arXiv 1704.06812](https://arxiv.org/abs/1704.06812) | introduction, §5 in part | primary for his system |
| W. Dean, S. Walsh, "The Prehistory of the Subsystems of Second-Order Arithmetic", [arXiv 1612.06219](https://arxiv.org/abs/1612.06219) | §3.1, pp. 13–15 | secondary, on Hilbert and Bernays |

## 2. What they settle

1. **∗12 governs PM's types** (primary, Preface p. viii). The Introduction's account
   "differs slightly from that given in ∗12"; ∗12's "is stricter and is that which
   is assumed throughout the rest of the book". Our calculus follows the
   Introduction on "predicative".
2. **PM allows for other forms of the doctrine** (primary, Preface p. vii): the one
   given "is not logically indispensable".
3. **Church's r-types** (primary, extract). They are (β₁, …, βₘ)/n with "level n,
   n ≧ 1"; one r-type is "directly lower" than another when the arguments are the
   same and its level is smaller. This confirms our conversion of levels and the
   relation `Below`. He says that his version is "still slightly different" from
   PM's two. His definition of order and his comprehension condition come after
   the extract: **for those we still rely on Linsky and the *Stanford
   Encyclopedia***.
4. **Predicative components.** Holmes (pp. 4, 27–28) reads PM as admitting only types
   whose components are predicative and no apparent variable of another type, as
   we do in `HTrace`. He adds that reducibility cannot be typed under the
   restriction unless function letters of unassigned order are allowed, which PM
   does, and that work without reducibility "would require the lifting of this
   restriction". Our `unrestricted_proves_more` is one exact instance of a loss;
   the general remark is his.
5. **PM is nowhere completely formal about types** (Holmes, p. 1): "nowhere given a
   complete formal description which is up to modern standards of rigor".
6. **Vacuous binders.** Holmes (p. 3) requires a quantified variable to occur in its
   scope. M2 does the same; M3 does not.
7. **Reducibility may fail** (Hilbert's lectures, as quoted by Dean and Walsh,
   p. 14): for arbitrary primitive relations "one cannot in general be sure that
   the Axiom of Reducibility is satisfied". The *possibility* of failure is
   therefore old. What we add is models with stated properties, checked by
   machine.
8. **A constructive version.** Palmgren studies an intuitionistic ramified theory in
   which a form of reducibility is valid in Martin-Löf type theory; with
   excluded middle it gives full reducibility.

## 3. Other formalizations, known from search results only

- L. Elkind, [*The Principia Rewrite*](https://logicalatomist.github.io/principia/),
  proofs of PM in Coq.
- A. Naguib, [*Formalizing Whitehead & Russell's Principia Mathematica Using
  Lean4*](https://ndrwnaguib.github.io/principia/), aimed at Volume I.

Neither site could be opened here. **They must be read before anything is said
about how this project compares.** A search for machine-checked metatheory of
ramified types returned none; one search proves nothing.

## 4. Still unread, and why

| Work | State |
|---|---|
| Church 1976, body of the paper | for sale; not bypassed |
| F. P. Ramsey 1925 | through Wahl 2011, p. 58 |
| G. Landini, *Russell's Hidden Substitutional Theory* (1998), including its appendix on axioms, theorems and definitions | through Wahl 2011, pp. 46–47 |
| R. Wahl 2011 | read for CC-028 |
| E. Mares, *Notre Dame J. Formal Logic* 48 (2007); A. Peressini, "Cumulative versus noncumulative ramified types", the same 38 (1997), 385–397 | Project Euclid answers with a check for browsers; not bypassed. Peressini bears directly on CC-060 |
| F. Kamareddine, T. Laan, R. Nederpelt, *Bull. Symbolic Logic* 8 (2002) | through Holmes and Palmgren |
| J. Myhill 1974 and his report on the consistency of reducibility | through Linsky, Urquhart |

## 5. Which results have we seen elsewhere?

| Result | Seen in what was read | Not seen in what was read |
|---|---|---|
| comprehension without reducibility leaves ∗13·101 unproved | the point is PM's own (p. 177) and Linsky's (p. 137) | the exact classes of ∗13 |
| reducibility can fail | Ramsey, through Wahl; Hilbert, through Dean and Walsh | failure at arity k+1 with all lower arities true |
| ∗12·11 gives ∗12·1 | no | the result, and its dependence on p. 173 |
| first-order conservativity | completeness methods are standard | the statement for these systems |

"Not seen" describes our reading. It is not a claim that a result is new.
