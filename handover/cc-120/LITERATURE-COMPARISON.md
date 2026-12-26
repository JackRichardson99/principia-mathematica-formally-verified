# Literature and other formalizations (CC-118)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Continues `handover/cc-090/LITERATURE-COMPARISON.md`, which stands. **No claim of priority
or novelty.** The review is still unfinished: the works that matter most are unread.

## 1. What was examined

| Source | State |
|---|---|
| M. R. Holmes, [*A realization of the system of Principia Mathematica*](https://randall-holmes.github.io/Drafts/pm-no-compromise.pdf), draft dated 8/3/2018 | **new; §§2, 5–7 read**, the rest searched. A draft: he lists gaps to be filled |
| L. Elkind, Coq, [source](https://github.com/logicalatomist/principia) at `3f3bfc0`; A. Naguib, Lean 4, [source](https://github.com/ndrwnaguib/principia) at `3e3da30` | source code examined (CC-088) |
| *Stanford Encyclopedia*, [Notation in PM](https://plato.stanford.edu/entries/pm-notation/); [*Principia Mathematica*](https://plato.stanford.edu/entries/principia-mathematica/) | read, in the parts used |
| K. Klement, ["The Functions of Russell's No Class Theory"](https://www.cambridge.org/core/journals/review-of-symbolic-logic/article/functions-of-russells-no-class-theory/A7B235FB8AA164F30685FAFE20C07CD2), *RSL* 3 (2010), 633–664 | **unread**; through Holmes and a search summary |
| A. Peressini, ["Cumulative versus Noncumulative Ramified Types"](https://projecteuclid.org/euclid.ndjfl/1039700745), *NDJFL* 38 (1997), 385–397 | **unread**; abstract, through a search summary |
| E. Mares, ["The Fact Semantics for Ramified Type Theory and the Axiom of Reducibility"](https://projecteuclid.org/euclid.ndjfl/1179323266), *NDJFL* 48 (2007), 237–251 | **unread**; abstract, through a search summary |
| A. Church, ["Comparison of Russell's Resolution…"](https://plato.stanford.edu/entries/church/supplementF.html), *JSL* 41 (1976), 747–760 | **unread** beyond the public extract; through the *Encyclopedia*'s supplement |
| G. Landini, *Russell's Hidden Substitutional Theory* (1998) | **unread**; cited by the *Encyclopedia* |
| J. Myhill 1974; F. P. Ramsey 1925; S. Soames on the no-class theory; P. Giaretta 2014 | **unread** |

Search summaries are weak evidence, even of what an abstract says. No restricted text was
obtained and no access control was passed.

## 2. Holmes's draft and the theory of classes

It is the nearest thing found to CC-107…CC-116.

| Holmes | Here |
|---|---|
| Gives ∗20·01 and ∗21·01 with the smallest scope, and says that the effect is to make each function symbol respect coextensive arguments "in the minimal way" (§7.2.2) | the same definitions, eliminated by a function on formulas; derivability is studied, not one structure |
| With descriptions, a default object removes "any considerations of scope" (§7.2.1). He proposes it as a formal possibility only | not adopted: no total description operator is used, by instruction |
| The no-class theory "is about extensionality", not about ontology (§5.2): it interprets an extensional theory in a non-extensional one | agrees with `class_scope_matters`, which needs a function that is not extensional. His ontological thesis is not a subject here |
| PM without reducibility has models where all functions are extensional and reducibility fails; reducibility holds when there are finitely many individuals and only the elementary equalities are given (§6) | compatible with our countermodels. He gives no proof there |
| "x ∈ α" is read as φ(x) for a class *variable* | for variables this is ∗20·3 at ẑ(φ!z), where ∗12·1 is trivial. For ẑ(ψz) we find ∗12·1 at ψ exact (`m_3_iff`) |
| Uses the types of the Introduction, and ∗10 rather than ∗9 | both are kept, as separate calculi |
| Finds two senses of "predicative" in PM: p. 167 (no bound variables) and p. 53 (least order), and takes the second | the same two. We keep the first as the provisional historical baseline |

The last row shows again that the two readings are **known**. What is added here is their
exact relation in one calculus (`matrix_conservative_all`, `order_conservative_all`).

## 3. Machine-checked work

No mechanized ∗20 or ∗21 was found, nor a mechanized elimination of PM's class symbols.
Elkind's and Naguib's commits examined stop before ∗9. A search for others returned nothing
else. This describes the search; it proves nothing.

## 4. New statements of this instruction against what was read

| Our statement (about our calculi) | Nearest thing found |
|---|---|
| ∗20·2 at ψ is equivalent to ∗12·1 at ψ; ∗20·3 at ψ likewise when ψ is satisfied | PM p. 202 itself says that classes need the axiom. The equivalence was not met |
| ∗21·3 uses ∗12·11 only | explicit in PM's citation; confirmed |
| Several proofs of ∗20 use ∗12·1 where they need not | not met |
| ∗14·3 and ∗14·32 need only "x = y . y = x .⊃. χx ⊃ χy" | not met |
| Unrestricted order comprehension is conservative over the predicative-bound language | Peressini and Church treat neighbouring questions; **unread** |
| ∗1·2 at ∀…∃… matrices from its elementary case and the scope definitions | search for the matter in contraction-free logic found nothing on this point. Herbrand's theorem is the obvious neighbour and should be compared by a specialist |

## 5. To be read first

1. Landini 1998, before anything is said of schematic letters and of ∗12·1 at expressions.
2. Klement 2010 and Church 1976, before anything is said of classes and comprehension.
3. Peressini 1997 and Mares 2007, before anything is said of cumulation or models.
