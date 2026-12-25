# ∗22: specification (CC-141)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Formal part: `Star22.lean` §§1–3, §9 and
`Star22Premisses.lean` in `Research/M3`.

## 1. Relation to the class calculus of ∗20

**No new primitive, no new kind of expression.** A class is still not an object. In CC-107 to CC-116
"f{ẑ(ψz)}" abbreviates a formula in which ψ occurs, and the letters α, β, γ of ∗22 stand for ẑ(ψz),
ẑ(χz), ẑ(θz) with any significant ψ, χ, θ (p. 217). So an operation on classes is an operation on the
functions that determine them.

| PM | In Lean | Which is |
|---|---|---|
| x ∈ α | `inC` | ∗20·01 with ∗20·02, the class having the smallest scope |
| ∗22·01 α ⊂ β | `SubC` | (x) : x ∈ α .⊃. x ∈ β |
| ∗22·02 α ∩ β | `capM` | ẑ of "x ∈ α . x ∈ β" |
| ∗22·03 α ∪ β | `cupM` | ẑ of "x ∈ α .∨. x ∈ β" |
| ∗22·04 − α | `negM` | ẑ of "x ∼∈ α" |
| ∗22·05 α − β | `difM` | α ∩ − β |
| ∗22·53 α ∩ β ∩ γ | `cap3` | (α ∩ β) ∩ γ |

The definitions are checked against the language with class symbols: f{α ∩ β}, written out with ẑ and
∈ and then freed of classes, is the formula used here (`star22_02`, `star22_03`, `star22_04`), and
likewise for ⊂ (`star22_01`).

Three things follow from the reading.

1. **∗22·2, ·3 and ·31 have one formula on both sides**, so they only assert that these classes equal
   themselves. That is a fact about the reading. In PM they are what makes ∩, ∪ and − usable.
2. **α ∩ β is not ẑ(φz . ψz) by definition.** It is ẑ(z ∈ ẑ(φz) . z ∈ ẑ(ψz)); that the two are equal is
   ∗22·39, and has premisses.
3. **One theorem serves ∗22 and ∗23.** "as" is the list of argument types, with one member for classes
   and two for relations, as for ∗20 and ∗21.

A real variable x is bound: "⊢ . φx" is stated "⊢ . (x) . φx". `at_x` and `at_xy` give the name back.

## 2. Infrastructure added

| | Lean | Note |
|---|---|---|
| ∗10·22, ·251, ·271, ·29, ·3, ·31, ·39, ·413 for lists of arguments | `n10_22` … `n10_413` | derived; ∗10·271 and ·413 as rules |
| ∗20·3 as a premiss | `Three` | proved for one argument and for two (`three_1`, `three_2`) |
| ∗20·2, ∗20·43 in the form ∗22 cites | `c20_2`, `c20_43` | from the earlier routes |
| the premisses from the theory | `env22_1`, `env22_2` | ∗12·1 for classes, ∗12·1 and ∗12·11 for relations |

## 3. Premisses

No assumption of PM's is made stronger. Every theorem names the functions at which it uses ∗12·1.

**What PM's route uses.** ∗22·33 comes from ∗20·3 at "x ∈ α . x ∈ β", so from ∗12·1 there. PM do not say
so. ∗22·34 and ·35 are alike. Whatever cites them inherits it. The equations also use ∗13·101 for
classes (`Leib`), through ∗20·15.

**What is enough.** Less. Suppose only that predicative functions are closed under ∼ and ∧ (`BoolAt`).
That comes from strict comprehension without any axiom of reducibility (`bool_strict`). Then
"x ∈ α . x ∈ β", "x ∈ α ∨ x ∈ β" and "x ∼∈ α" are coextensive with predicative functions **for any α and β
whatever** (`red_cap`, `red_cup`, `red_neg`). The reason: if no predicative function has the extension of
ψ, then x ∈ ẑ(ψz) is false for every x.

| | ∗12·1 on PM's route | needed, given `BoolAt` | Lean |
|---|---|---|---|
| ∗22·1, ·4, ·42, ·44, ·441, ·46 | none | none | `p22_1` and so on |
| ∗22·33, ·34, ·35, ·43, ·48, ·49 | at the products, sums, negations | **none** | `s22_33` … `s22_49` |
| ∗22·51, ·52 | the same, and `Leib` | `Leib` only | `s22_51`, `s22_52` |
| ∗22·5 | also at α | **∗12·1 at α, exactly** (with `Leib`) | `s22_5_iff` |

∗22·5 is thus different in kind from the commutative and associative laws. α ∩ α = α gives ∗12·1 at
the function of α back (`need_22_5`), and it fails without reducibility for a function of order 2 or more
(`star22_5_not_free`). The commutative law holds in strict comprehension alone (`star22_strict`).

These shorter ways are ours. They go through the completeness theorem, are classed ALTERNATIVE, and
are kept in a file of their own. "Enough" is not "least": necessity is shown for ∗22·5 only.

## 4. What the rest of ∗22 will need

By our reading of the citations; none of it is proved.

| Kind | Numbers | Needed |
|---|---|---|
| as in the pilot | 26 propositions, from ·56 to ·93; also the definition ·71 | nothing new |
| under equality | ·551, ·73 | ∗10·411 for lists |
| one class for another beside ⊂ | ·54, ·55, ·632, ·64, ·65, ·811 | ∗20·18 for a formula like "α ⊂ γ" |
| equations combined | ·633, ·85, ·87, ·92 | ∗20·21, ∗20·22, which are there |
| a misprint | ·84, ·85 | ∪ for ∨; so RECONSTRUCTED at best |
| a class as apparent variable | ·6, ·94, ·95 | ∗20·07, ·071, ·17, ·6, which are there |

Two warnings.

- **∗20·18 beside ⊂.** ∗20·18 gives the class the whole formula for its scope. In "α ⊂ γ" its scope is
  "x ∈ α". To pass from one to the other needs ∗12·1 and is a change of scope, which CC-126 does not
  count as tacit. So ·54 and ·55 may turn out PARTIAL by PM's own route. There is a way round, by ∗20·43
  and ∗10·413, but it is not the printed one.
- **∗22·6, ·94, ·95.** The variable class is ẑ(φ!z), so predicative. ∗10·1 at α ∪ β or at − α is then not a
  case of ∗10·1 but ∗20·17, as PM explain on p. 206, and has ∗12·1 at the function in question.

Suggested order: ∗22·54 to ·74, then ·8 to ·93, then ·6, ·94, ·95.
