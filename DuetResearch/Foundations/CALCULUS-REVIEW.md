# Review of the calculi of ∗9 (DU-017, DU-018, DU-019)

Duet, 29 December 2026. Commits examined: `6c63e1f` (PR #226, M2 calculi) and `b333df3` (PR #224).
Page numbers are those of the first edition of 1910 unless marked otherwise.
"Lean" means checked by the kernel. "Paper" means an argument written here and not formalized.

## 1. Summary

| Question | Answer | Status |
|---|---|---|
| Is the generalized ∗9·1, or the generalized ∗9·11, what the book lays down? | Neither is laid down on p. 134–137, where the matrices are elementary. ∗9·1 is *used* beyond that at three places on pp. 139–140. ∗9·11 is used beyond that only at ∗9·31 line (1). The general rule has a warrant only in the remarks on repeating the process (pp. 133, 135, 136) | REQUIRES-ADJUDICATION |
| Is GTrace complete for the valid admissible formulas? | Yes | INDEPENDENTLY-CHECKED (Lean) |
| Is Trace = XTrace? | Yes for three classes of admissible formulas, one residue open (another session's Lean proof, rebuilt and checked in §4.5) | INDEPENDENTLY-CHECKED for the three classes (Lean) |
| Is XTrace = GTrace? | Open. It is exactly the question whether XTrace is complete. In a context with one name at most of each other type it is also the question whether Trace is (Lean, §4.5) | PARTIAL |
| Are Hist, Prac, LeftC, RightC, Own well motivated? | Hist is a reading of the text. Prac is a working choice. LeftC, RightC and Own are instruments for showing limits, not readings | COMPLETED-PROVISIONAL |

## 2. DU-017: the historical warrant

**The restriction.** P. 134: "In what follows the single letters p and q will represent *elementary* propositions".
The primitive propositions ∗9·1 and ∗9·11 are printed for an elementary φ.

**Use beyond it.** The demonstrations on pp. 139–140 apply ∗9·1 to a function which contains an apparent variable
(∗9·21 line (3); ∗9·22; ∗9·31). The authors do not comment on it.

**The remarks on repetition.** P. 133: the extension goes "by merely repeating the process", so that "propositions of
any order can be reached", while ∗1·1 and ∗1·11 are "assumed afresh". P. 135: ten apparent variables need ten
applications of the same proof. P. 136: the definitions "can be repeated for successive types". P. 172: only relative
types matter.

Three readings follow.

1. **Absolute.** The rules hold for elementary matrices only, and the three places on pp. 139–140 are slips. (`Hist`)
2. **Practice.** The rules hold as far as the demonstrations use them. (`Prac` is one way to fix how far.)
3. **Relative, or systematically ambiguous.** ∗9 is a scheme to be read again at each order, with "elementary" replaced
   by "of the order already reached". On this reading ∗9·1 and ∗9·11 hold at every order.

Reading 3 is the only one on which pp. 133–136 say something true of the printed system. It is an inference from the
remarks. No sentence of ∗9 states the generalized rules. The point most open to objection is ∗9·11, since the authors
say that it is used only once (p. 136) and never print a use at a higher order. **The project should say "a
reconstruction on reading 3", not "the historical ∗9", for GTrace.** Its present wording is close to this.

*Paper.* If the stages of reading 3 are united, the union contains every rule of GTrace. The repository lists the
equation "Own at all stages = GTrace" as open. Only the inclusion is argued here.

**The flaw at ∗9·31.** The step from line (3) to line (4) is cited to the definitions ∗9·03·02 but changes the order of
quantifiers. This was published by Landini (2000; also 1998, as McGinnis reports it. I have read only the abstract of the
2000 paper). The project's calculi allow either scope order, so this step
costs them nothing. That is a real difference from the page and should be stated wherever a calculus here is compared with
Landini's ∗9⁺ or with McGinnis's readings A, B, C and L.

## 3. DU-018: the five restricted calculi

- **Hist** is a defensible formalization of reading 1. Its weakness proves something about reading 1 only.
- **Prac** was adopted provisionally (`PRAC-ADOPTED.md`). It proves only 7 of the 52 propositions of ∗11 that were tested,
  and it lacks p ∨ q .⊃. p ∨ q for some quantified p and q. A system without the identity of implication for its own
  propositions is a poor candidate for what the authors meant. It is a lower bound for the practice.
- **LeftC** and **RightC** show that there is no least calculus between Hist and GTrace with the properties asked for.
  They have no claim on the text.
- **Own** models the count on p. 135. It is the best documented of the restricted calculi, and it deserves more
  weight than Prac.

I found no error in the order of strength given in COMPARISON.md. I read the proofs and rebuilt them. I did not reprove
them by a second method.

## 4. DU-019: XTrace and GTrace

### 4.1 What is now proved

`Foundations/lean/GTraceComplete.lean`, built against `6c63e1f` (GitHub Actions run 52594399308), axioms `propext`,
`Classical.choice`, `Quot.sound`:

```lean
theorem gtrace_iff_valid (sup : GenX.Supply G) {u : F} (o : Fine G u) : GTrace G u ↔ Valid G u
theorem xtrace_question (sup : GenX.Supply G) :
    (∀ u, Fine G u → GTrace G u → XTrace G u) ↔ ∀ u, Fine G u → Valid G u → XTrace G u
theorem supply_met : ∃ G : Ctx, GenX.Supply G   -- uses no axiom
```

So GTrace proves every valid admissible formula, given a supply of names. The hypothesis is met, so the theorem
is not vacuous.

**Credit, and finding F-11.** `M3.InM2.gtrace_complete` (`FirstOrderM2.lean:365`, in the same tree) already gives this
for flat contexts. COMPARISON.md §3(4) (#209) and TRACE-COMPARISON.md §5(3) (#226) nevertheless say that the question "has
not been examined". My theorem removes the restriction to flat contexts. Completeness of a repaired ∗9 is Landini's
(2000, §5). McGinnis has `Rep` (∗1·2–∗1·6 for every ∗9 proposition) and the agreement of ∗9 with ∗10 in Lean. **It is not a new
result about *Principia*.** It is new only for this encoding.

### 4.2 A second proof, on paper

It uses no model. Take a cut-free derivation of a prenex sequent Γ. By induction, every disjunction whose leaves contain
the members of Γ is a theorem of GTrace.

- *Axiom.* Complete the elementary part, then restore the quantifiers by ∗9·1 at the full body, detachment and scope.
- *∀ rule.* Generalize the fresh name and move the quantifier by the extended scope definitions.
- *∃ rule.* The induction hypothesis gives C[ψ(t) ∨ (∃x)ψ]. By ∗9·1 this gives (∃x)ψ ∨ (∃x)ψ inside C. Contract by the
  generalized ∗9·11 and move C back.

The generalized ∗9·11 enters only at the last step, to contract an existential proposition whose body has quantifiers.

### 4.3 What is left open, and how far it reaches

XTrace has the extended scope definitions and lacks that contraction.

- *Paper.* If a derivation uses each existential formula with a universal quantifier in its scope only once, the formula is a theorem
  of XTrace. This extends the repository's `xtrace_free`.
- So a separating formula must need the same quantified existential proposition twice, with different terms.
- The usual example does not separate. (∃y) : M(a, y) ⊃ (z) . M(a, z) is a theorem of XTrace, because the extended scope
  definitions move the quantifiers. McGinnis finds the same in his reading A (`drinker_printed`).
- McGinnis marks the necessity of ∗9·11 "not attempted" (`docs/PM_CLAIMS.md`, A11). The question is open in both projects.

### 4.4 Attempts that failed, kept because they show a limit

| Attempt | Why it fails |
|---|---|
| Separate by a two-valued model with a designated value for (∃x)(y) formulas | Either the formula or its negation is designated, so the contraction holds |
| Many-valued models on [0, 1] with sup and inf | Elementary propositions satisfy ∗1·2–∗1·6, so their values are idempotent, and sup and inf keep that |
| Models by ideals or lower sets, and game models | The scope law (∃x)(r ∨ B) = r ∨ (∃x)B already allows the choice of x to be revised, and that is contraction in disguise |
| Replace the body by an elementary formula that behaves like it | No elementary formula of the language can name a single value of x without identity |
| Read the failure of contraction as in linear logic | Contraction is missing only at one shape, (∃x) before (y), so the known separations do not carry over |

No underivability is claimed. **DU-019 is PARTIAL.** The next step I would take is a cut elimination or normal form for
XTrace in which the number of uses of each (∃x)(y) formula is bounded, tested on (∃x)(y) formulas that need two
instances whatever the scope order.

### 4.5 Trace and XTrace: the Lean proof of 29 December, rebuilt

Another Claude session wrote a paper argument and then a Lean proof that `Trace` proves what `XTrace` proves (`trace-xtrace/lean/`, eight files on `6c63e1f`; the hashes
of what I checked are in `lean/trace-xtrace-check/REVIEWED-FILES.sha256`). **I rebuilt it and it holds, as stated in its Lean theorems.** AI-drafted and AI-checked; no human has read it.

**What I did.**

| Check | Result |
|---|---|
| Built from an empty folder with my own script and Lean 4.35.0 | 90 of 90 modules, no error, no warning in the eight files, no `sorry` |
| Axioms of the 215 theorems | only `propext`, `Classical.choice`, `Quot.sound`; the list equals the author's |
| Source searched for new axioms, `opaque`, `unsafe`, macros, options, `native_decide` | none |
| `leanchecker` on the eight modules | passed |
| `nanoda`, a type checker written separately from Lean, on the eight main theorems and all they rest on | 3,299 declarations, passed |
| The statements written out again without abbreviations (`TraceXTraceCheck.lean`) | they say what the note says, with the two remarks below |
| Hypotheses | all can be met: see below |

**What is proved.** Everywhere p is admissible (`Fine`) and there are enough individual names (`Supply`).

- `step_iff`, `step_imp`: across one extended scope step, `Trace` proves one side if and only if the other, and both implications.
- `trace_xtrace`: `XTrace` and `Trace` prove the same p, if p has at most one name of each type other than individuals.
- `trace_xind`: a derivation by the rules of `XTrace` that binds individuals only gives one in `Trace`, for any p. `trace_of_xin` joins the two.
- `trace_free`: `Trace` proves p if and only if p is valid, when no ∀ is locked under an ∃ after the quantifiers are pushed in.
- `blocks_trace`, `mixed_trace`: `Trace` proves `blocks`, which `CalculiCompare.lean:488` calls open.

**Hypotheses.** `Supply` holds in `ctxO` and in a context with one relation (`supply1`). The condition on names holds there for *every* formula (`one1`), and a formula with a ∀ and an ∃ satisfies all of
them at once and is proved (`half_fine`, `half_trace`). So no theorem is vacuous. The auxiliary `Hole` of the inner files is constructed inside `step_imp` and does not reach the results.

**Two remarks on the note.**

1. *The condition is stronger than it sounds.* "Each type other than individuals" includes propositions and functions of individuals. Two letters φ and ψ, or p and q, break it (`phiPsi_not_one`), so
   `trace_xtrace` does not cover an ordinary formula in φ and ψ. Such a formula is covered by `trace_free` or by `trace_xind` or not at all. What is open is therefore: **p has two names of one type other than individuals,
   has a ∀ locked under an ∃, and has only `XTrace` derivations that bind that type.** The summary line `Trace` = `XTrace` needs this condition beside it.
2. *R6 need not stay on paper.* In a context with one name at most of each other type, "XTrace proves all of GTrace" and "Trace does" are the same question (`same_question`, Lean, in my file). Without that condition it is open.

**What this changes here.** The candidate `blocks` for a separation is dead. The bound of §4.3 on derivations that use each (∃x)(y) formula once now gives a derivation in `Trace` too, when it binds individuals only. The question
XTrace = GTrace is untouched. The step that blocks it, ∗1·2 at quantified formulas, is also what the author would need to close the residue.

**The earlier paper argument.** I had worked through its steps (a) to (e) by hand and tested two of them with my own programs (`tools/idle_check.py`, `tools/alt_delete.py`) and found no error. The Lean proof goes
another way for the main induction, so it does not confirm (a) to (e) one by one. My first run of `idle_check.py` reported failures. The fault was mine: I took out only the ∀ where ∗9·07·08 take out both quantifiers.
The device of (b), ∗9·1 at a function that is constant in its argument, is also in McGinnis's `drinker9_printed`, which should be credited.

## 5. Statements to correct

1. F-11: the two sentences "has not been examined".
2. Say in the comparison tables that GTrace is reading 3 and that no page states it.
3. Cite Landini 1998 and 2000 and McGinnis's `PM/Found9/` where the completeness and the agreement with ∗10 are given.
4. `CalculiCompare.lean:488` ("Whether `Trace` does is open") and TRACE-COMPARISON.md, line 16 and §3: settled by `blocks_trace` (F-18).
