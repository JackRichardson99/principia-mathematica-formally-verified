# The standard of historical fidelity (CC-126), version 2.0

26 December 2026 · Claude (AI-assisted).
**Status of CC-126: APPROVED-WITH-AMENDMENTS**, by Jack on 26 December 2026, after Codex's review of
PR #193. This page takes in the amendments. The wording here is Claude's and has not itself been
reviewed. Every route classified under it is provisional until its audit has been reviewed.

Version 1 is `../cc-126/CLASSIFICATION.md`. It is unchanged, and so are the classes given under it.
A table says in its column "standard" which version it uses: `2.0`.

## 1. What is classified

One demonstration in PM together with the Lean proof said to follow it. The class is about the
relation between the two, and not about whether the proposition is proved, on what premisses, or who
has reviewed it. It is a judgement. Lean checks the proofs and not the class.

## 2. The six classes

EXACT, EXACT-ANALOGUE, RECONSTRUCTED, PARTIAL, ALTERNATIVE, UNRESOLVED, as in version 1 §2, with "the
tacit steps of §3" now meaning §3 below. **Precedence** is as before. Where more than one fits, the first of
these is given: UNRESOLVED, ALTERNATIVE, PARTIAL, RECONSTRUCTED, EXACT-ANALOGUE, EXACT.

## 3. Tacit steps

| | Step | |
|---|---|---|
| T1 | tautologies, ∗1 to ∗5, and detachment | as in version 1 |
| T2 | putting definiens for definiendum | as in version 1, with §5 below |
| T3 | an uncited quantifier step | only on the conditions of §4 |
| T4 | a proposition that PM have said, earlier in the text, they will leave out of references | as in version 1 |

## 4. T3: when an uncited quantifier step keeps a route EXACT

All five must hold for each step, and each step has a row in `TACIT-STEPS.csv`.

1. **The print determines it.** The printed expressions before and after it leave no other
   transformation. The row gives both.
2. **Side conditions.** Typing, substitution, scope and freshness hold. The lemmas in the table have
   them as hypotheses, so that Lean checks them at each use.
3. **No existence.** The step brings in no assumption that something exists. The rules in the
   list hold in an empty domain too: `T3_01` to `T3_10`. ∗10·25 does not (`not_star10_25`), and is not listed.
4. **No further premiss.** The step needs no other mathematical premiss, such as ∗12·1, ∗13·16 or ∗13·101.
   The lemmas in the list have none.
5. **Named.** The row gives the rule of PM and the Lean lemma.

A note on 3. The calculus as a whole, like PM's, proves ∗10·25, and so has it that every type has a member.
The lemmas also take `Rich`: that there are unlimited real variables of each type. The cited uses
of ∗10·11 need the same. What condition 3 asks is that the *uncited step* adds nothing, and it adds nothing.

### The permitted transformations, list T3-1.0

`T3-RULES.csv` is the list. What is not in it is not tacit. It replaces "and the like in ∗11". A change
to it makes a new version of the list; a row once given keeps its number and meaning.

| Rule | PM, one variable | two variables | What it does |
|---|---|---|---|
| T3-01 | ∗10·11 | ∗11·11 | generalizes an asserted line |
| T3-02 | ∗10·11·21 | ∗11·11·3 | the same under a hypothesis that has not the variable |
| T3-03 | ∗10·1 | ∗11·1 | takes the case of a letter that the printed lines already have |
| T3-04 | ∗10·11·23 | ∗11·11·35 | from "φx .⊃. p" to "(∃x) . φx .⊃. p" |
| T3-05 | ∗10·24 | ∗11·36 | from the case of a letter that the printed lines already have, to "(∃x)" |
| T3-06 | ∗10·11·27 | ∗11·11·32 | carries "⊃" through (x) |
| T3-07 | ∗10·11·271 | ∗11·11·33 | carries "≡" through (x) |
| T3-08 | ∗10·11·28 | ∗11·11·34 | carries "⊃" through (∃x) |
| T3-09 | ∗10·11·281 | ∗11·11·341 | carries "≡" through (∃x) |
| T3-10 | ∗10·32 | (∗11·33 with ∗4·21) | turns "≡ₓ" round |

**∗10·11 goes with them.** PM say on p. 151, of ∗10·3 and ∗10·301, that they leave out ∗10·11 before ∗10·27
because this "is often convenient". On pp. 161–162 they say of the propositions of ∗11 that they rest on those of
∗10 used twice "together with ∗10·27 or ∗10·271 or ∗10·28 or ∗10·281".

**Chains.** Several rules may be used one after another, with T1 between. The row then names each. A chain may not do
what §4.1 forbids. From the listed rules one can derive ∗11·2 and ∗10·35, so without this the list
would shut nothing out.

### 4.1 Not tacit

- **An exchange of quantifiers**: ∗11·2, ∗11·23, and any chain that does the same. It is substantive.
  The one exception is §6.
- **A change of scope**: ∗10·35, ∗11·55, ∗11·54, ∗10·2, ∗10·12, and that of a description or a class.
- **Parting or joining** what stands under a quantifier: ∗10·22, ∗11·31.
- ∗10·25; ∗12·1, ∗12·11; ∗13·16 and its analogues ∗20·21, ∗21·21; and anything else that is not listed.

## 5. Discharged by definition

A citation may have nothing left to do once a definition is unfolded, both sides being then one formula. It counts as
discharged under T2 if **Lean checks the identity**. The table then has it in the column
"discharged_by_definition", with the Lean check, and *not* among the citations used. It is not
an invocation of the theorem cited. `DISCHARGED.csv` lists the identities.

## 6. Forced exchanges

Where PM direct an analogy ("proof as in …", or "using ∗12·11 instead of ∗12·1"), and what they direct can only be
carried out with an exchange of quantifiers, the exchange is allowed and the route is at best EXACT-ANALOGUE.
Each one has its own row in `EXCHANGES.csv`: the direction in PM, the order before, the order after, why nothing else will
do, and the Lean theorem in which the exchange stands by itself.

## 7. Local and inherited fidelity

| Column | Meaning |
|---|---|
| local_class | the class of the demonstration itself, with any demonstration that it refers to |
| inherited_class | the weakest local class found by following the printed citations all the way back, in the order of §2. The route's own class is not counted. "none" if it cites nothing that has a class |
| inherits | the routes that give that class, and apart from them those that have no class yet: "unaudited: …" |

A weak inherited class does not lower the local one, and a strong local class does not cover a weak inherited one. Both must be
given when a route is cited as EXACT. An unaudited number is never counted as a class.

## 8. Basis of comparison

Kept from version 1: "lines" (a printed Dem.), "references" (a bracket only), "as in" (another demonstration). EXACT
on references alone is a weaker finding.

## 9. Columns

`number, page, basis, local_class, inherited_class, inherits, class_before, standard, printed_citations,
tacit_steps, exchanges, discharged_by_definition, emendations, uncited, lean_route, lean_other_proof, reason`

"class_before" is the class or word given last before this table, with its meaning then. The other rules of version 1 §4
(own text, emended is not wrong, one route one class, premisses apart, earlier records stay) hold still.

## 10. Open

**Does T4 reach an uncited ∗20·43 that turns an equation round, or joins two?** This is asked for seven routes of ∗22
(∗22·632, ·633, ·64, ·65, ·811, ·87, ·92; draft PR #198). The notice after ∗22·52 (p. 221) names ∗20·43, and T4 covers what a notice
names. To turn the equation one needs ∗10·32 as well, which is T3-10. To join two one needs ∗10·301, and beside "⊂" ∗10·413.
These are not listed. They can be had by a chain of T3-03, T1 and T3-02, which is no exchange and no change of scope. So there is a reading
on which the seven are EXACT. But the nearer references, ∗20·21·22 and ∗22·54·55, are not named in the notice, and the approval does
not speak of the case. **It is left open, and the seven keep their mark.**
