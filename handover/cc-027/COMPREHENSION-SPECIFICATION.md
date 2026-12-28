# Restricted comprehension (CC-020, CC-021, CC-023)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean: `Research/M3/RamifiedCalculus.lean` (separate from M2),
`Research/M2/Star12Boundary.lean`.

**Result.** Comprehension at an expression's own order is sound and does not
give reducibility. The model that shows this has two individuals.

## The obstruction in M2

`Star12Boundary` shows that (∃f)(x)(φx ≡ f x) at a compound φ is true but not
derivable. The reason: ∗9·1 introduces ∃f only from a *name* or term of function
type, and no M2 term stands for ∼P(x) as a function of x. The syntax can state
the claim and the semantics makes it true, but no rule supplies the witness.

## Five principles kept apart

| | Principle | Statement | M2 syntax | M2 rules | M3 |
|---|---|---|---|---|---|
| A | Instantiation of an existing function variable | (x).φx ⊃ φy; φy ⊃ (∃x).φx, y a name of any type | yes | yes | in `RTrace` with no added axioms |
| B | Representation of a compound formula | (∃f)(x)(p ≡ f x), f of an order admitting p | yes, without orders | no | `Comp` |
| C | Predicative comprehension | B with f predicative; so p has order at most that of the argument plus one | orders not expressible | no | `PredComp` |
| D | Impredicative comprehension | B with no bound on the order of p | yes | no | `ImpredComp`, never assumed |
| E | Reducibility | every function φ, of any order, has a coextensive predicative f | orders not expressible | no | `Red`, never assumed |

**What is known about strength.**

- C ⊆ B ⊆ D as schemata (`predComp_sub`, `comp_sub`).
- A does not give C: `base_not_comp`.
- B does not give E: `comp_not_red`.
- B does not give D: `leib_not_reduced`, at an instance with no free function
  variable.
- E does not give C: `red_not_comp`, for E at functions of individuals.
- B with E gives D at typed matrices, in every model: `comp_red_semantic`. This
  is semantic; no derivation in the calculus was written.

**The weakest principle for the first use of ∗12.** That use is ∗13·101, where
∗12·1 replaces a function ψ of unspecified order by a predicative one. The
answer depends on what ψ is:

| ψ is | Enough | Evidence |
|---|---|---|
| a predicative function variable | A | `pm121_level_one_base` |
| an expression of order at most 1, for an individual argument | C | `comp_notP` |
| a function variable of higher order | not B; an instance of E is enough | `pm121_level_two` |
| an expression of higher order | not B; the corresponding instance of D, or B with E | `leib_not_reduced` |

That B is not enough in the last two rows is proved. That E is the *weakest*
principle there is not claimed.

## The schema

> **Comp.** For a type a, a level n and a matrix p:  (∃f)(x)(p ≡ f x), with x of
> type a and f of type (a) and level n.

It may be used only under all of these conditions (`Admissible`):

| Condition | Rule | Control |
|---|---|---|
| Predicate expression | p is any typed formula: atoms, ∼, ∨, quantifiers over any well-formed type | — |
| Bound and free variables | x is the only loose variable of p | typing |
| Parameters | names of the context, of any type, individuals or functions | `parameter_order_ok` |
| Order of p | at most n: free variables of order ≤ n, bound variables of order < n | `leib_not_admissible`, `parameter_order` rejected |
| Argument type | of order below n | `argument_order` rejected |
| Freshness | f does not occur in p; p is lifted past f | `capture_false`: without this the instance is false in every model with an individual |
| Quantifiers inside p | allowed, over types of order below n | `leib_at_three` accepted at 3, rejected at 1 and 2 |
| Predicativity of f | **not** implied. f is predicative only when n is one more than the order of a | `parameter_order_ok`: accepted, witness not predicative |

**Representing and reducing are different.** Let p be "every function of level 2
that holds of c holds of x". Its order is 3.

- `leib_at_three`: comprehension gives an f of level 3 coextensive with p.
- `leib_not_reduced`: it does not give one of level 1.

**Source of the order rule.** It is Church's condition (JSL 41, 1976) as
recalled in CL-021. The paper has not been opened from this workspace. The rule
agrees with PM p. 175 and with PM's examples on p. 171 (`pm_page_171`).
Codex should check it against Church.

## Semantics

A model gives, for each ramified type, a *part* of the simple domain that
variables of that type range over. Soundness (`r_sound`) holds for every such
choice in which the added axioms are true. Closure of the parts under definable
functions is exactly the truth of Comp (`comp_sat`).

| Domains | Comprehension | Reducibility |
|---|---|---|
| Full function spaces | all, even D (`full_impred`) | **true** (`full_red`) |
| Any domains that ignore the level | not implied | **true** (`level_blind_red`) |
| K: order-sensitive | B at every type and level (`K_comp`) | **false** (`comp_not_red`) |
| topS: predicates of individuals only "true" | fails for ∼Px | true at functions of individuals |

**Full domains validate reducibility without being asked to.** They do not see
levels, so truth in them, and in the M2 semantics, is no evidence that a formula
follows from restricted comprehension.

**The model K.** Two individuals. A function of level 0 or 1 must be constant in
its arguments; from level 2 on, every function is allowed. A matrix of order at
most 1 cannot tell the individuals apart (`rel_form`), so K is closed under B. A
level-2 name can denote "is true", which no level-1 function matches.

**Non-vacuity.** Each separating result names an assignment that satisfies every
hypothesis: `σ2_K`, `σ1_K`, `σ1_top`. `all_consistent` shows that even D with E
does not collapse.

**Limit.** K separates at an expression of order 3 and at a function variable of
level 2. Whether reducibility can fail for a *closed* matrix of order 2, such as
PM's φ!x .⊃_φ. φ!a, is not settled. K does not refute it.

## Not done

- No abstraction terms, as decided. Nothing so far needed them.
- Comp is for one argument. Several arguments are needed for ∗12·11.
- No unrestricted comprehension is an axiom of any calculus used elsewhere.
