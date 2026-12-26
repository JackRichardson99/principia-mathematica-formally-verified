# ∗14: descriptions (CC-081 to CC-086)

24 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `Descriptions.lean`, `Star14.lean`, `Star14Routes.lean`, `Star14Strength.lean`.
Table: `STAR-14-INVENTORY.csv` (4 definitions, 47 propositions, printed citations).

**State.** All 47 propositions have a derivation of their translation in the historical
calculus, for any types and any theory with the premiss named. One, ∗14·3, is a schema rather
than PM's own form (§6). Most derivations are *not* PM's demonstrations: for 13 of the 47
the printed route is followed in Lean, in full or in part.

## 1. Representation (CC-082)

PM defines no object "(ιx)(φx)". ∗14·01 defines propositions in which it occurs, and
does so relative to a scope. So the language `DF` has **no term** for a description. It
adds two forms of formula:

| Form | Reads | Replaced by |
|---|---|---|
| `scope a φ ψ` | [(ιx)(φx)] . ψ(ιx)(φx) | ∗14·01: (∃b) : φx .≡ₓ. x = b : ψb |
| `E a φ` | E!(ιx)(φx) | ∗14·02: (∃b) : φx .≡ₓ. x = b |

∗14·03 and ∗14·04 are nested scopes, in the order printed. Nothing is assumed about
existence, and there is no description operator, no choice and no default value.
Significance does not depend on whether anything is described.

PM's convention that an omitted scope is the smallest possible is a way of writing. We
write the scope always.

## 2. Elimination (CC-084)

`elim` replaces both forms, inside out. Proved:

- it commutes with substitution: **no capture** (`elim_apply`);
- it yields formulas of the historical calculus (`elim_typed`);
- it is correct: truth is kept in every structure (`elim_true`).

`DThm` means that the eliminated formula is **derivable**. `d_sound` passes from
derivability to truth. `d_valid` passes back by completeness, and only for structures of
the theory in question.

## 3. Scope (CC-083)

| Fact | Lean |
|---|---|
| Primary and secondary occurrence of ∼ are different formulas with different truth conditions | `primary_secondary_differ` |
| Nothing described: ∼{χ(ιx)(φx)} does not give {∼χ}(ιx)(φx) | `nonexistence` |
| Two things described: likewise | `nonuniqueness` |
| "[(ιx)(φx)] . χ ∨ ∼χ" is not a theorem | `no_excluded_middle` |
| ∗14·32, as printed: the two occurrences agree **exactly when** E!(ιx)(φx) | `star14_32` |

## 4. What each proposition needs (CC-086)

| Needs | Propositions |
|---|---|
| **nothing beyond the rules** (25) | ·1 ·101 ·11 ·111 ·112 ·113 ·121 ·14 ·142 ·144 ·18 ·2 ·201 ·204 ·21 ·22 ·23 ·24 ·241 ·271 ·272 ·28 ·31 ·33 ·34 |
| **∗13·16** (8) | ·12 ·13 ·131 ·145 ·16 ·202 ·205 ·27 |
| **∗13·101 at the condition concerned, with ∗13·16** (12) | ·122 ·123 ·124 ·15 ·203 ·242 ·25 ·26 ·3 ·32 ·331 ·332 |
| **∗13·16, and (∃ψ).ψ!b** (2) | ·17 ·171 |
| ∗12·1 itself | none |

∗13·101 is weaker than ∗12·1 (`subs_not_reducibility`) but not a theorem of A. So the
twelve do depend on an assumption beyond comprehension, unless the condition is a
matrix of lowest order.

*Necessity.* For the second row `need_symm`: each gives ∗13·16 back. For ·122, ·15, ·203,
·242, ·25, ·32, ·331, ·332 `need_subs`: each gives ∗13·101 back, with ∗13·16. For ·123,
·124, ·26 and ·3 only sufficiency is shown; the first half of ·26 needs ∗13·16 only
(`star14_26a`). For ·17 and ·171 `need_17`.

**∗14·17 and ∗14·171 cite ∗12·1 and do not need it.** PM uses it to know that "x = b" has
a predicative equivalent. In the calculus they follow from ∗13·16 and the existence of
*some* predicative function true of b. Strict comprehension gives both, so they are
theorems of A (`star14_17_without_reducibility`). The first premiss alone is not
enough (`subs_not_17`). Our derivation goes through completeness. PM's own route, with
∗12·1 at that instance, is `route_17`.

**With the letter form** of ∗12·1, ∗14·15 fails at χ(x̂) = f(x̂, c) (`letters_not_15`).

## 5. Printed citations stronger than needed

| | Cited | Enough |
|---|---|---|
| ·14 | ∗13·13, which rests on ∗12·1 | ∗13·17 |
| ·204, ·241 | ∗14·202 | the rules |
| ·205 | ∗14·202·1 | ∗13·16 |
| ·16 | ∗14·15 | ∗13·16 |

A dependency of a printed proof is not evidence that the theorem needs it.

## 6. Points for page images and review

- ∗14·111: the last printed line has "φx ≡ x = c". The context asks for b.
- ∗14·131: the second proof cites "∗13·6", which does not exist. We take ∗13·16.
- ∗14·32: the transcription has "≡" after E!(ιx)(φx). We prove that. An earlier commit on
  this branch proved the weaker implication, on our mistaken guess at a misprint.
- ∗14·3 binds propositions p, q. PM itself says that this would need a hierarchy of
  propositions. It is proved here as a schema, for functions that respect equivalence.
- ∗14·124 and ∗14·123 are proved for two variables of any types.
