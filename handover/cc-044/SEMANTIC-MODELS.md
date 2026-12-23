# Models of the four theories (CC-037)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
A model gives each ramified type a set of admissible values. `Holds S G u` means:
u is true under every assignment that gives each name of G a value in its domain.
Soundness (`r_sound`) needs only that the added axioms hold.

**Non-vacuity.** A universal claim over assignments is worthless if there are
none. `mon_assign` (partition models) and `full_model` (full domains) build an
assignment for *every* context, with any allowed value at a chosen name. The
context conditions `WFC` and `Rich` hold together at `GR` (`GR_ok`).

| Model | Individuals | Functions of order 1 | ∗12·1 | ∗12·11 | Satisfies | Used for |
|---|---|---|---|---|---|---|
| full, `Full` | any non-empty set | all | true | true | A, B, C, D | consistency |
| one individual | 1 | all, automatically | true (individuals) | not studied separately | A | no content (`singleton_automatic`) |
| finite, separated by predicates | finite | all, by comprehension | true (individuals) | not studied | A | no content (`finite_automatic`) |
| two individuals, `K'` | 2 | those that do not separate them | false | false | A | `A_not_unary`, `A_not_binary` |
| the same, all binary functions allowed | 2 | the same, for one argument | false | true | unary comprehension and ∗12·11 | `binary_needs_comp2` |
| rectangles, `Rect` | ℕ | one place: all; two places: finite unions of rectangles | true | false | A, B | `B_not_binary` |
| Ramsey's world, `Ram` | ℕ | depend on finitely many "being k", k ≥ 1 | false | — | A and ∗13·101 | `order_two_not_reduced`, `star13_101_not_reducibility` |
| monotone, `Up` | 2 | f(0) ⊃ f(1) | — | — | the baseline without comprehension | `star13_16_needs_comprehension` |

"—": not determined here.

**Automatic or substantive?** ∗12·1 is *automatic* in full domains, over one
individual, and over finitely many separated individuals: orders make no
difference there. Truth in such a model is no argument for the axiom. It is
*substantive* in `Rect`: every one-place function of a number is admitted while
two-place functions are restricted, and the axiom holds at one place and fails at
two.

**Predicative closure.** All partition models are closed under restricted
comprehension for one and two arguments at every type (`mon_base`).

**Limits.** In every model, functions are sets of values, so coextensive functions
are interchangeable. The models cannot show that a principle of extensionality is
underivable. They restrict only functions of order 1.
