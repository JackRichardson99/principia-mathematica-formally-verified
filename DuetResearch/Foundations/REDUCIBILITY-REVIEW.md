# Predicativity, reducibility and the strength of ∗13 (DU-021, DU-022, DU-023)

Duet, 29 December 2026. Pages of the first edition, read on the images of the Michigan copy.

## 1. DU-021: two definitions of "predicative" · COMPLETED-PROVISIONAL

| | Text | Page |
|---|---|---|
| By order | "We will define a function of one variable as *predicative* when it is of the next order above that of its argument, i.e. of the lowest order compatible with its having that argument" | 56 |
| By order | first-order functions include (y) . ψ(x, y), and "φ!x̂" stands for any first-order function | 54 |
| By matrix, or by totality | "functions that have individuals as arguments and contain no functions as apparent variables. These are the *predicative* functions of individuals" | 57 |
| By matrix | "A function is said to be *predicative* when it is a matrix" | 172 |
| By matrix | a predicative function "contains no apparent variables, i.e. is a matrix" | 175 |
| Which governs | ∗12 gives the version which "is stricter and is that which is assumed throughout" | viii |

The project's table cites the Introduction as "ch. II" with no page. The pages above can be put there.

(y) . ψ(x, y) is predicative by p. 56 and not by p. 172. The two definitions cannot be made equivalent by choosing a reading of
either. The Preface settles which is official. It does not settle which the Introduction argues from: the argument on
p. 56 that two arguments are enough holds only on the reading by order.

**This conflict is known.** It is in the *Stanford Encyclopedia* article on the notation of *Principia* (§7, "a problem
for scholars") and in Holmes's draft. McGinnis has formalized four "styles" of predicativity, proved that they agree with
reducibility and that no two agree without it (`styles_equiv`, `styles_not_equiv`, release 2.3.0 of 3 December 2026).
The project's `matrix_not_order`, `order_not_matrix`, `matrix_strict` and `strict_with_reducibility` prove closely
related facts in another encoding. The repository does not cite his. It should.

One wording is still to be corrected: #184's statement was corrected in #208, and the same sentence in #185 was not.

## 2. DU-022: the hierarchy of theories · COMPLETED-PROVISIONAL

What the files prove, with the qualifications that must travel with it:

- A0 < A < B < C = D, where the letters of the schemes are expressions. If letters range over variables only, B and C are
  not comparable. Every citation of the chain must say "for expressions".
- The strict and the wider reading agree when reducibility is assumed **for every number of arguments**. With ∗12·1 and
  ∗12·11 alone, that is one and two arguments, the agreement is not proved. The authors stop at two because of the
  argument on p. 56, which holds on the other reading. I regard this as the most interesting point in the block, and I
  found it in no other source.
- Bound variables: the results concern the outermost order of a function. Whether the condition should be hereditary
  (each part predicative too) is open, and the repository says so.

I did not find an error in this chain. The counter-models are finite, and the scan shows no added axiom.

## 3. DU-023: the 25 propositions of ∗13

I tested each proposition in 276 structures (domains of one to three members, every family P of admitted functions;
two members only for ∗13·21·22), and compared the pattern with the project's table.

| Strength over the theory A (no comprehension) | Propositions |
|---|---|
| provable | 1, 15, 17, 18, 19, 3 |
| symmetry (∗13·16) | 11, 16, 171, 172, 181, 182, 183 |
| ∗13·101 | 101, 12, 13, 14, 191, 193, 194, 195, 196, 21, 22 |
| x = y . y = x .⊃. ψx ⊃ ψy | **192** |

24 of 25 agree with the project.

**F-12 (Medium).** MINIMAL-DEPENDENCIES.csv (cc-120) and STAR-13-HISTORICAL.csv give ∗13·101 with ∗13·16 as the least
premiss of ∗13·192 and of ∗14·242. Both need less.

*Refutation.* Two individuals 0 and 1, and one admitted function, true of 1 only. Then 0 = 1 holds and 1 = 0 fails.
∗13·192 and ∗14·242 hold for every ψ. ∗13·101 fails.

*Proof that the smaller premiss is enough and is needed.* In ∗13·192, (∃c) : x = b .≡ₓ. x = c : ψc, put b and then c
for x. This gives b = c and c = b, so ψc gives ψb. In the other direction take c = b. Conversely, assume ∗13·192 for
every ψ and let x = y and y = x. By ∗13·17 the two have the same terms identical with them, so ψx gives (∃c), hence ψy.

The project found the same thing at ∗14·3·32·331·332 (CC-102) and missed these two. **Checked in Lean**:
`lean/Star13_192.lean`, theorems `s192_iff` and `s242_iff` (no axioms) and `weaker` (`propext`), branch `duet/lean-probes` at `f34fa22`, run 52597414452.
The statements are semantic: they hold in every structure with a family of admitted functions. A derivation inside the project's
own calculus over A is still to be written.

**The theory below must be named.** McGinnis has the equivalence of fourteen of these propositions with ∗13·101,
∗13·192 among them (`docs/PM_RAMIFIED.md`, 22 December 2026). There is no contradiction. His base theory has
comprehension for formulas of the lowest order, which gives symmetry. Over that base the last row of my table
joins the row above it. The project's table is over A, where it does not. "Least premiss" has no meaning without the base.

**Equivalences in both directions.** For the eleven propositions in the third row the repository proves both directions, in part over
A only. The headers of `Star13Strength.lean` and the cc-065 table say this. The tables of cc-090 and cc-120 do not.
