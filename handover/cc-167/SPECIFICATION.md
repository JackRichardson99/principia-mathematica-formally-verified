# ∗23: specification, types, scope, elimination and premisses (CC-160, 161, 162, 166, 167)

26 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**Nothing here has been independently verified.** Lean files are in `Research/M3`.

## 1. The calculus (CC-160)

**No new primitive, and no new kind of expression.** A relation is not an object. "f{x̂ŷψ(x,y)}" abbreviates a formula in which ψ occurs (∗21·01),
and R, S, T stand for x̂ŷψ(x,y), x̂ŷχ(x,y), x̂ŷθ(x,y) with any significant ψ, χ, θ. The language with class and relation symbols of `Classes` has a list of argument
types in each symbol; ∗23 is the case of two.

| PM | In Lean | Which is | Checked by |
|---|---|---|---|
| xRy | `inR` | ∗21·02, the relation having the smallest scope | `star23_xRy` |
| ∗23·01 R ⋐ S | `SubR` | (x,y) : xRy .⊃. xSy | `star23_01`, `star23_01_read` |
| ∗23·02 R ∩̇ S | `capR` | x̂ŷ of "xRy . xSy" | `star23_02` |
| ∗23·03 R ⊍ S | `cupR` | x̂ŷ of "xRy .∨. xSy" | `star23_03` |
| ∗23·04 ∸R | `negR` | x̂ŷ of "∼(xRy)" | `star23_04` |
| ∗23·05 R ∸ S | `difR` | R ∩̇ ∸S | `star23_05` |
| ∗23·53, ·71 | `cap3R`, `cup3R` | (R ∩̇ S) ∩̇ T, (R ⊍ S) ⊍ T | `star23_53`, `star23_71` |

Each check says that the printed definiens, written with x̂ŷ and freed of relations by ∗21·01, is the formula used here.

As in ∗22, ∗23·2 ·3 ·31 have one formula on both sides; and R ∩̇ S is not x̂ŷ(φ(x,y) . ψ(x,y)) by definition. That is ∗23·39, which has a premiss.

## 2. Types and scope (CC-161)

**Types.** x is of one type and y of another, or of the same. PM's x̂ŷψ(x,y) needs only that ψ(x,y) be significant.

| Question | Answer | Lean |
|---|---|---|
| When is "f{x̂ŷψ(x,y)}" significant? | Exactly when ψ is, for x and y of predicative types a and b, and f is for a relation of type (a, b) | `rel_typed_iff`, `rel_elim_typed` |
| Is anything lost in the elimination? | No. From "xRy" written out one gets back the type of ψ | `untype`, `xRy_typed_iff` |
| Must R and S have the same types in R ⋐ S, R ∩̇ S, R ⊍ S? | Yes. Otherwise the formula is not significant | `same_types` |
| Types of higher order? | The order of ψ is free. The relation itself counts as the lowest order for its arguments, through φ! | `cl` in `Classes` |

**Restriction.** Arguments that are themselves functions must be predicative. This is the restriction of ∗20 and ∗21 in this reconstruction, and nothing is added to it for ∗23.

**Order of the arguments.** x̂ is the first and ŷ the second. "xRy" at names x, y is (∃φ) : ψ(x,y) ≡ₓ,ᵧ φ!(x,y) : φ!(x,y), x being the first argument (`xRy_at`). `turn` exchanges the two; doing so twice changes nothing
(`turn_turn`), and once exchanges the types (`turn_typed`). PM's sign for the converse of R comes only in ∗31 and is not used.

**Binding.** A real variable x is bound: "⊢ . φ(x,y)" is stated "⊢ . (x,y) . φ(x,y)" (∗11·11). `at_xy` gives the names back. Relations R, S, T stay real, as schematic letters, save in ∗23·6 ·94 ·95, where the variable is
φ in x̂ŷφ!(x,y).

**Scope.** In xRy, R ⋐ S and the operations a relation has the smallest scope, as p. 197 has it for classes. In R = S and in "f R" of ∗23·54 ·55 ·94 ·95 it has the scope that ∗21·01 and ∗13·01 give. Passing from one scope to the other under ∼
needs ∗12·11 or its equivalent, and is not a law (`rel_scope_matters`). ∗23·54, ·55, ·6 and ·94 need such a passage, which PM do not mention. For this they are PARTIAL (`ROUTES.md`).

## 3. Elimination (CC-162)

No extension of the elimination was necessary. For two arguments, written out, it is proved that

- it **keeps types**, in both directions (§2);
- it **commutes with every substitution**, for the arguments, for the names in ψ and in f, and so no variable is captured (`rel_subst`, and `xRy_subst`, `sub_subst`, `ops_subst` for the signs of ∗23). ψ passes three binders in "xRy": φ, and the two of ≡ₓ,ᵧ;
- relations **inside** ψ or f may be eliminated first (`rel_inside`);
- **two symbols** in one formula, two relations or a class and a relation, may be eliminated in either order, with equivalent results (`two_symbols`).

## 4. What each result depends on (CC-166)

`DEPENDENCIES.csv` has a line for each proposition.

**On PM's route** ∗12·11 is used in 66 of the 72, at the functions named in `ROUTE-CLASSES.csv`. ∗23·1 ·4 ·42 ·44 ·441 ·46 use nothing beyond ∗10 and ∗11.
∗12·1 comes in at two places only, both about a function of a relation: in ∗13·101 for relations, which every law of equality uses, and at "(∃φ) . R = x̂ŷφ!(x,y)" for ∗23·36 ·37 ·38.
No description is used. Identity is used where "=" stands in the statement or in the route.

**What is enough**

| Assumed, beyond ∗10 and ∗11 | Obtained | Lean |
|---|---|---|
| nothing | 6 | `p23_1` and so on |
| strict comprehension, no reducibility | **58** (with those 6) | `star23_strict` |
| strict comprehension and ∗12·11 | **72** | `star23_binary` |
| ∗12·1 and ∗12·11, any comprehension or none | **72** | `star23` |

**What is needed.** The other 14 are ∗23·39 ·391 ·392 ·41 ·5 ·56 ·62 ·621 ·63 ·631 ·8 ·83 ·831 ·92.

- Given strict comprehension each of them is **as strong as ∗12·11**: from it, for R and the same R, one gets ∗12·11 at the function of R (`star23_need`).
- So they fail for a relation given by a function of order 2 or more, whatever the comprehension, and with ∗12·1 assumed (`star23_not_free`).
- **∗12·1 is needed for none of the 72 if comprehension is strict.** Without comprehension it is not idle: ∗12·11 alone does not give ∗23·41 (`binary_not_enough`).

These statements are about derivability in the reconstruction `Hist`, with ∗12·1 and ∗12·11 for expressions. They say nothing about what PM meant. The proofs from comprehension are ours and not PM's; they are
kept apart as ALTERNATIVE.

*Not shown.* Whether each of the 52 that follow from comprehension alone needs some premiss when comprehension is dropped, and which. Of these only their derivability is proved.

**New for ∗22.** The same proofs, for one argument, answer what PR #201 leaves "not studied": ∗22·351 and ·481 need no ∗12·1 given strict comprehension (`s22_351`, `s22_481`), nor do ∗22·36 ·37 ·38 (`red_isCls`); ∗22·39 ·391 ·392 ·41 do (`need_22_39` and the next three).

## 5. What must not be derivable (CC-167)

All but the last three rows hold for every comprehension and every reducibility in `Hist`. They are countermodels, kept in `Star23Negative.lean`.

| Wrong form | Result | Lean |
|---|---|---|
| xRy .⊃. yRx, for names and under (x,y) | not derivable | `reversed_at`, `reversed_all` |
| "yRx" where x and y have different types | not significant | `reversed_typed` |
| [R] . ∼fR .⊃. ∼{[R] . fR} | not derivable | `rel_scope_matters` |
| ∗21·01 with a variable of ψ captured | proves what is properly not derivable | `captured_is_wrong` |
| φ(x,y) ≡ₓ,ᵧ ψ(x,y) .⊃. F(φ) ≡ F(ψ), for any F | not derivable | `rel_not_extensional` |
| ∗23·81 as printed | not derivable | `star23_81_printed` |
| the denial of ∗23·81 as printed, for one R and S | derivable, from strict comprehension | `star23_81_refuted` |
| φ(x,y) ≡ₓ,ᵧ ψ(x,y) .⊃. x̂ŷφ(x,y) = x̂ŷψ(x,y), without ∗12·11 | not derivable, ∗12·1 included | `coextensive_not_equal` |
| ∗23·41 from ∗12·11 alone | not derivable | `binary_not_enough` |

`scripts/ramified_regression.py` has two new controls. Each changes the definition of the elimination and checks that the change would be noticed: the arguments φ!(y,x) for φ!(x,y), and ψ moved past one variable, as is right for classes, and not two.
