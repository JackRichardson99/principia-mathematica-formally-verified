# Countermodels (CC-078)

24 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
**All by one author. The second constructions are not independent external
verification.** They share the author, the formal language and Lean.

## 1. Two semantics

| | First (CC-024 on) | Second (`Structures.lean`) |
|---|---|---|
| Objects | functions over a set, with a class of them for each ramified type | any set D with an operation "apply" and a set of truths |
| Coextensive functions | equal | may differ |
| Truth, substitution, soundness | `sat`, `sat_apply`, `r_sound` | `Str.tru`, `tru_apply`, `s_sound`, proved anew |
| Completeness | — | `complete`, `derives_iff` |

By `hist_iff`, a formula is derivable in a historical theory exactly when it holds in all
structures of the second kind in which the axioms hold. **Validity is used only through
this theorem or soundness, never in place of derivation.**

## 2. New models

| Model | Domains | Separates | Lean |
|---|---|---|---|
| Lines | numbers; eventually constant sets | strict from order at one argument, letters | `letters_separate` |
| Marks | pairs of numbers; finitely many properties of the members | ∗12·1 from ∗12·11, expressions | `E_B_not_binary` |
| Graphs | numbers and codes of pairs; finitely many properties and functions | strict from order at two, with ∗12·1 | `one_separate` |
| Pairs | numbers, lists, triples; finitely many two-place relations | strict from order at three; no ternary axiom | `expressions_separate`, `E_D_not_ternary` |
| EqM | numbers; equality patterns | `launder` from strict comprehension | `launder_not_historical` |
| Twins | two individuals not told apart by properties | letters from ∗13·101 at f(x̂, c) | `letters_not_subs` |
| Tagged (second semantics) | an extension with a mark | functions of functions are not extensional | `ext_not_derivable`, `ext_not_derivable_M3` |
| description models (second semantics) | chosen extensions | scope, nonexistence, nonuniqueness | `nonexistence`, `nonuniqueness`, `no_excluded_middle` |

## 3. Separations with two constructions

| Claim | First | Second |
|---|---|---|
| no ∗12·11 from ∗12·1 | `B_not_binary`, `B_not_binary'` | Marks (`E_B_not_binary`) |
| no ternary axiom from both | `arity_strict` | Pairs |
| comprehension does not give ∗12·1 | `A_not_unary` | `A_not_unary_high` (CC-055) |

The others have one construction each.

## 4. Side conditions

| Condition | How it is met |
|---|---|
| nonempty domains at every type | `fm_default`, `eq_default`, `tagged_inhabited` |
| an assignment with the names required exists | `fm_assign`, `tagged_assign`, `full_model` |
| domains closed under what comprehension demands | `fm_mat`; for tagged `tagged_all` |
| substitution lemma | `sat_apply`; `tru_apply` |
| the axioms hold, not only are assumed | each model's own theorem, used inside the separation |
| the formula separated is in the fragment | conjunct of the theorem |

`s_sound` holds even with empty domains; `complete` asks for names of every type that is
bound (`Rich`).

## 5. Extensionality (question 7 of CC-065)

Closed. (x) : fx ≡ gx .⊃. Ff ≡ Fg is not derivable in any of the theories, nor in M3 with
comprehension at every order and reducibility at every arity (`ext_not_derivable_M3`).
