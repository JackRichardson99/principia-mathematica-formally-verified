# ∗20 and ∗21: classes and relations without classes (CC-107 to CC-116)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Tables: `STAR-20-INVENTORY.csv`, `STAR-21-INVENTORY.csv`. Text used: the transcription of
the first edition. Page images have not been seen for ∗20 and ∗21.

## 1. Result

| | ∗20 | ∗21 |
|---|---|---|
| definitions | 11 | 10 |
| propositions | 55 | 48 |
| proved, for some reading and with stated premisses | 55 | 48 |
| printed route followed exactly | 34 | 30 |
| … in part, the departure being stated | 8 | 6 |
| … not reconstructed | 13 | 12 |

One Lean theorem usually serves both numbers: "as" is the list of argument types, with one
member for a class and two for a relation. PM say the same (p. 212): the proofs of ∗21 come
from those of ∗20 by substituting ∗12·11 for ∗12·1 and ∗11 for ∗10.

∗20·631, ·632, ·633 and their ∗21 analogues are statements about significance or about
what holds "whatever" an argument may be. They are proved of the typing judgment and of
derivability (`g_631`, `g_632`, `g_633`), which is a reading.

"Exact" has the meaning given in `STAR-14.md`, section 1. Tautologies are again one step.
"Printed" in the column "reducibility_on_printed_route" includes what a cited proposition
needs in its turn.

## 2. Specification (CC-109, CC-110, CC-114)

There is no term, no type and no primitive for a class. `CF` is a language of
abbreviations with one form for them:

    cls as ψ f      f{ẑ(ψz)},   ψ binding the arguments, f binding one function variable

`celim` replaces it everywhere by ∗20·01 (∗21·01):

    (∃φ) : φ!x .≡ₓ. ψx : f(φ!ẑ)

and `elim` then removes descriptions. What is derivable is always the formula without
abbreviations, `cel c`, in the calculus of CC-066 to CC-090. Hence nothing is added to that
calculus: no comprehension, no extensionality, no powerset.

| Proved | Lean |
|---|---|
| ∗20·01, ·02, ∗21·01, ·02 are identities of formulas | `star20_01`, `star21_01`, `star20_02`, `star21_02` |
| elimination gives a well-typed formula | `cel_typed` |
| it commutes with every substitution, so nothing is captured | `cel_apply` |
| inner classes may be eliminated first | `cel_inside` |
| truth of `c` is truth of its elimination | `cel_true` |

**The type of a class.** The variable φ is predicative: its order is the least above the
arguments (`cl as`). So a class has the type its members give it, as PM say on p. 202.

**Scope.** PM's convention (p. 197) gives a class symbol the smallest scope, and
in ẑ(ψz) = ẑ(χz) the first the larger (p. 201). The constructor "cls" of `CF` states the scope, so that a formula
of this file has one meaning only. PM also say that, unlike a description, the condition
of existence is always met, by ∗12·1. It is; but scope still matters. For a function f of
functions that is not extensional, f{ẑ(ψz)} and ∼f{ẑ(ψz)} may both be true when the class
has the larger scope in the second. A model shows that no theory here, all comprehension
and reducibility included, excludes this (`class_scope_matters`).

**Classes of classes.** ∗20·08 is `cls2`. There is no separate development of ∗20·1 to ·43
for them. That they are had by "merely repeating the proofs" (p. 199) is not checked here.

## 3. Premisses (CC-113)

Three premisses, each at given argument types or at a given function.

| Name | Says | Comes from |
|---|---|---|
| `RedAt as ψ` | ∗12·1 (∗12·11) at ψ | reducibility for expressions; for letters or for matrices, where ψ is one |
| `Leib as` | identical predicative functions are true of the same arguments | `Mem` |
| `Mem as` | "φ!x" and "∼φ!x" are predicative functions of φ | strict comprehension, or ∗12·1 for expressions |

| Least premisses proved | Propositions of ∗20 (∗21 likewise, where printed) |
|---|---|
| none | ·1 ·11 ·111 ·34 ·6 ·61 ·62 ·63 ·631 ·632 ·633 ·64 |
| Leib | ·14 ·18 ·21 ·22 ·23 ·24 ·57 ·59 |
| RedAt ψ | ·12 ·13 ·151 ·16 ·17 ·2 ·3 ·32 ·42 ·5 ·58 |
| RedAt ψ, Leib | ·15 ·25 ·33 ·53 ·54 ·55 ·56; ·31 and ·43 at both functions |
| RedAt ψ, Mem | ·19 ·191 ·71 |
| RedAt f | ·112 ·7 (∗12·1); ·701 ·702 ·703 (∗12·11) |
| RedAt "(∃φ).α = ẑ(φ!z)" | ·4; with RedAt ψ, ·41 |
| ∗13·16 | ·35 |
| those of ∗14·17 | ·51 ·52 |
| RedAt "φx ∨ ∼φx" | ·8 ·81 |

"Least" means least *proved*. Necessity is proved only here:

| Proposition gives back | Lean |
|---|---|
| ∗20·12 ·13 ·15 ·151 ·2 at ψ: RedAt ψ | `need_red`, `g_2` |
| ∗20·14, ∗20·18: Leib | `need_leib`, `need_leib_18` |
| ∗20·3 at ψ: RedAt ψ, if anything satisfies ψ | `m_3_iff` |
| ∗20·35: ∗13·16 | `star20_35_needs` |

These say what a closed theory of this calculus must have if it has the proposition. For the
other rows it is open whether less would do.

**All premisses together.** `premisses_1`: ∗12·1 for expressions gives everything ∗20 needs
at one argument type, comprehension being optional. `premisses_2`: ∗12·1 and ∗12·11 do so
for ∗21. `premisses_2_strict`: with strict comprehension ∗12·11 suffices for ∗21.

**Not derivable.** (`Star20Strength`)

| | Lean |
|---|---|
| without reducibility for k+1 arguments, reflexivity ẑ(ψz) = ẑ(ψz) fails for k+1 arguments. So ∗20·2 is not derivable without ∗12·1, nor ∗21·2 with ∗12·1 but without ∗12·11 | `reflexivity_not_free` |
| the same for ∗20·3 and ∗21·3 (at ψ and ∼ψ, not both) | `membership_not_free` |
| ∗20·14 fails with neither comprehension nor reducibility | `identity_not_extensional` |

These hold for every comprehension mode treated and for ψ a letter of order 2 or more. They
are about this calculus and rest on models for it.

## 4. The pilots (CC-111, CC-115)

`p20_3` and `p21_3` give the printed lines separately (`Lines3`):

| Line | Printed reference | Reducibility |
|---|---|---|
| x ∈ ẑ(ψz) .≡ : (∃φ) : ψy ≡ φ!y : φ!x | ∗20·1, (∗20·02) | no |
| … ≡ : (∃φ) : ψy ≡ φ!y : ψx | ∗10·43 | no |
| … ≡ : (∃φ) : ψy ≡ φ!y :. ψx | ∗10·35 | no |
| … ≡ ψx | ∗12·1; for ∗21·3, ∗12·11 | **yes, here only** |

So ∗12·1 is used once, for "(∃φ) : ψy .≡_y. φ!y", at ψ itself. Without it the third line still
holds, and ∗20·3 fails exactly where ψ is satisfied and has no predicative equivalent.

In ∗21·3 only ∗12·11 is used. ∗12·1 is not.

**Letters and expressions.** If ∗12·1 is read for function letters, ∗20·3 follows for ẑ(φz)
with φ a letter of any order (`star20_3_letters`). For ẑ(ψz) with ψ an expression, for
example ẑ(z = x) or ẑ(φz ∨ χz), the letter reading does not by itself give the instance
used. PM apply ∗20·3 to such expressions constantly. That is evidence for the expression
reading, and it is an inference from use: PM do not state the rule.

∗20·01 prints φ!x .≡ₓ. ψx, and the proofs of ·13, ·14 and ·3 write ψx .≡ₓ. φ!x. ∗12·1 has the
second order. The step is ∗10·32 and is not cited.

## 5. Where PM use more than is needed

1. ∗20·19 is proved through ∗20·112, that is, ∗12·1 for functions of functions. `Mem`
   suffices, and strict comprehension gives `Mem` with no reducibility.
2. ∗20·21 to ·24 are proved through ∗20·15, so through ∗12·1. `Leib` suffices.
3. ∗20·81 is proved through ∗20·24 with a third class, x̂(x = a .∨. x ≠ a). Reducibility at
   the first function suffices.
4. In ∗20·25 and ·53 "∗10·1" is applied to ẑ(φz) with φ not predicative. That is ∗20·17
   (p. 206 says so in general), which rests on ∗12·1.
5. ∗13·195 in ∗20·14 is applied to "ψx .≡ₓ. φ!x" as a function of φ. This is an instance of
   ∗13·101 for functions of functions, which needs a premiss of its own (`leib_subs`).
6. ∗20·32 through ∗20·15 reduces "x ∈ ẑ(φz)"; `m_32` reduces φ.

Points 1 to 3 separate two dependencies: *historical*, that of the printed proof, and
*mathematical*, that of the best proof known here. The CSV files keep them in two columns.

## 6. Relations and arity (CC-114)

* Existence of a relation (∗21·2, ·3, ·151) needs ∗12·11.
* Functions *of* relations have one argument. So for ∗21·112 and ∗21·7 it is ∗12·1, as PM
  say on p. 214. ∗21·19 as printed therefore uses both axioms.
* ∗21·701 to ·705 are ∗12·11, for a function of two arguments, whatever these are.

## 7. Obstructions and open points

1. Printed routes not reconstructed: ∗20·4, ·41, ·51, ·52, ·55 to ·59, ·633, ·701, ·702,
   ·703, and those of ∗21 with the same decimals where printed. No obstacle of principle is
   known; they are not done. All are proved otherwise.
2. "Cls" and "Rel" (∗20·03, ∗21·03) are classes of classes, and "α ∈ Cls" needs ∗12·1 at
   "(∃φ).α = ẑ(φ!z)". PM cite only ∗20·3 and the definition.
3. ∗20·04, ·05, ·06 are abbreviations and are not used here.
4. Readings to be checked against page images: ∗21·111 (p. 213, g{φ!(x,y)} without
   circumflexes), ∗21·702 (p. 216, "g!(R, x)" for f(x, R)), ∗20·03 (pp. 198, 199, ẑ!(φ!z) or
   ẑ(φ!z)).
5. The ambiguous letters α, β are read as ẑ(φ!z) with φ a variable, by ∗20·07. PM also use
   them for any ẑ(ψz) (p. 203). ∗20·31, ·33 and ·43 are proved for any ẑ(ψz).

No new primitive was needed for any proposition of ∗20 or ∗21.
