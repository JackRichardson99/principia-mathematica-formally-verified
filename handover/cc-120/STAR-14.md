# ∗14: the printed demonstrations (CC-098 to CC-106)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Table of all 47 propositions: `STAR-14-ROUTES.csv`. The table and the memorandum of CC-090
are unchanged; where this page differs from them, this page is the later one.

## 1. Result

| | CC-090 | now |
|---|---|---|
| printed route followed | 13, some in part | 47 |
| … exactly | not separated | 38 |
| … in part, the departure being stated | not separated | 9 |
| … not reconstructed | 34 | 0 |
| derived by another proof as well | 47 | 47 |
| necessity of the premisses open | 4 | 0 |

**What "exact" means.** The printed lines occur in the printed order and each cited
proposition of ∗10, ∗11, ∗12, ∗13 or ∗14 is used where it is cited. Three things are
different throughout and are not counted as departures:

1. Citations of ∗2 to ∗5 are replaced by the tautology theorem of the calculus.
2. ∗14·01 and ∗14·02 are identities, since a description is not a term here.
3. ∗13·16 is used where PM write a = x for x = a and do not cite it. The column
   `uncited_or_note` says where.

"Exact" is a statement about lines and citations. It is not a claim that PM's own
system is the calculus used here.

The proofs in `Star14.lean` go through the completeness theorem. The ones here do not:
they are built from ∗10·1, ∗10·11, ∗10·23, ∗10·24 and tautologies.
Files: `PrintedLines` (rules), `Star14Printed`, `Star14PrintedB`, `Star14PrintedPairs`,
`Star14PrintedTwo`, `Star14PrintedScope`, `Star14Complete`.

## 2. The nine partial routes

| No. | Departure |
|---|---|
| ·111 | The proof ends with (∃c,b), the proposition has (∃b,c). ∗11·23 is needed and is not cited. |
| ·123, ·124 | Lines as printed; some quantifier steps by ∗11·1·3·35 in place of ∗11·31·32·34·341·45. |
| ·131 | First proof: ∗11·6 is taken as ∗14·113 at "b = c". Second: see section 4. |
| ·14 | ∗13·13, the only citation, gives it from b = a. ∗13·16 is needed. |
| ·144 | ∗11·54·42 replaced by ∗10·23 twice. |
| ·203 | ∗10·28·35 replaced by ∗10·23 in line (3). |
| ·3 | Lines as printed, for truth-functions. See section 6. |
| ·32 | The citations give ⊃. The printed ≡ needs ∗14·21, not cited. |

## 3. What the routes use, and what the propositions need

∗13·191, ·192 and ·195 are cited at expressions that are not matrices, such as
φx .≡ₓ. x = ẑ and ẑ = (ιx)(φx). They need ∗13·101 there. This is *not* a use of
reducibility: at these expressions ∗13·101 follows from ∗13·16 (`isThe_subs`, `Ez_subs`).

The routes of ·14, ·142, ·144, ·204 and ·241 use ∗13·16; the propositions do not need it
(`star14_14` and so on). So here the printed route costs more than the proposition.

**Necessity (CC-102).** "Necessary" means: a closed theory of this calculus that has the
proposition as a schema has the premiss.

| No. | Sufficient | Necessary | Lean |
|---|---|---|---|
| ·122, ·123, ·26 | ∗13·16 and ∗13·101 | both | `need_122`, `need_123`, `need_26`, `of_rsub` |
| ·124 | the same | both; ∗13·101 given ∗13·16, which one instance gives | `need_124_symm`, `need_124_subs` |
| ·3, ·32, ·331, ·332 | x = y . y = x .⊃. χx ⊃ χy | the same | `star14_3_mutual`, `scope_mutual`, `need_3`, `need_scope` |

**Correction to CC-090.** For ·3, ·32, ·331 and ·332 the premiss given there, ∗13·101 with
∗13·16, is sufficient but too strong. The weaker premiss does not give ∗13·16
(`three_not_symm`, in a structure where one thing is identical with another and not
conversely). The theorem `need_subs` is right; it assumes ∗13·16.

## 4. ∗14·17 (CC-101)

The five lines of p. 188 are the five fields of `Lines17`.

| Line | Printed | Uses |
|---|---|---|
| (1) | (ιx)(φx) = b .⊃: ψ!(ιx)(φx) .≡_ψ. ψ!b | ∗14·15 |
| (2) | χ!x .≡ₓ. x = b : ψ!(ιx)(φx) .≡_ψ. ψ!b :⊃: (ιx)(φx) = b | ∗10·1, ∗13·15 |
| (3) | (∃χ) : χ!x .≡ₓ. x = b :⊃: … | ∗10·23 |
| (4) | (∃χ) : χ!x .≡ₓ. x = b | **∗12·1 at the expression "x = b"** (`line4`) |
| (5) | the converse of (1) | (3), (4) |

`printed_14_17` is the equivalence in the historical calculus with ∗12·1 for expressions of
one argument, under any comprehension, including none. ∗14·171 likewise.

Kept apart: `star14_17` has another proof, from ∗13·16 and (∃ψ).ψ!b, and
`star14_17_without_reducibility` derives it from strict comprehension alone. The page
uses ∗12·1; the proposition does not need it. The page image of p. 188 was read by
Codex, not by us.

## 5. Readings (CC-103)

Diplomatic text is that of the Project Gutenberg transcription (no. 78050); an error may be
the transcriber's or the printer's. Page images of pp. 184, 187, 188 and 194 decide.

| No. | Page | Transcription | Reconstructed | Reason | Lean |
|---|---|---|---|---|---|
| ·111 | 184 | last line: φx .≡ₓ. x = **c** : ψx .≡ₓ. x = c | φx .≡ₓ. x = **b** | the line before it and the proposition have b; with c the proof fails to reach the proposition | `p14_111` |
| ·131 | 187 | second proof cites ∗**13·6** | ∗13·16 | there is no ∗13·6; "b = c" becomes "c = b" at this step | `p14_131'` |
| ·32 | 194 | E!(ιx)(φx) .**≡** : … | as printed | true with ≡ and with ⊃; the citations give ⊃ only. The sentence after it ("fails when ∼E!") says the converse | `p14_32` |
| ·15 | 188 | line (1): x **≡** b | x = b | types; the proposition ∗14·15 has = | `p14_15` |

No reading has been altered silently: the statements in Lean are the reconstructed ones,
and for ·32 the printed one.

## 6. ∗14·3 (CC-106)

PM bind propositions p and q, and say (p. 194) that this needs "the explicit introduction of
the hierarchy of propositions with a reducibility-axiom such as ∗12·1". The types of M3
contain that hierarchy: a function of no arguments is a proposition of a given order.

| f is | "p ≡ q .⊃. f(p) ≡ f(q)" | ∗14·3 | Lean |
|---|---|---|---|
| a formula with a place for a proposition, quantifiers allowed | a theorem | holds without it | `ext_put_all`, `star14_3_put` |
| a letter F, F{X} being (∃p) . p ≡ X . F(p) | not derivable, whatever is assumed | holds without it | `extP_not_derivable`, `star14_3_letter` |

So in neither reading does the scope result use the printed hypothesis. It is used for
something else: that F{r} is F(r) (`holds_var`), and, with (∃p) . p ≡ X, that the existential
and universal readings of F{X} agree (`holds_all`). That axiom, for propositions, is ∗12·1 for
no arguments (`prop_reducible`), in agreement with PM's remark.

The reading of F{X} is **ours**, copied from what PM do for classes. PM do not say how a
formula is put for p when f is a variable. Is a more faithful version possible? For
formulas f, yes, and it is stronger than the earlier schema. For letters it depends on
this reading.

## 7. Elimination (CC-104) and tests (CC-105)

`DescriptionMeta`: descriptions may be removed one at a time, also inside the condition of
another. Every order ends (`step_wf`) and all orders end in the *same formula*
(`steps_unique`). Types are kept (`step_typed`). Equivalent parts may be exchanged in every
context (`deqv_*`, `deqv_iff`). Names may be changed (`dthm_rename`). Without displacement of
variables a capture occurs (`capture`).

`ScopeTests`: 7 formulas that are theorems and 6 that are not, with 3 more in
`Descriptions`. The negative ones hold for every choice of comprehension and reducibility.
Cases: primary and secondary occurrence, nothing with φ, two things with φ, ∨, ⊃, ∀, nested
descriptions, negation once and twice.
