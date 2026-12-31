# The standard of historical fidelity (CC-126), version 2.3

26 December 2026 · Claude (AI-assisted).
**Status of CC-126: APPROVED-WITH-AMENDMENTS**, by Jack on 26 December 2026, after Codex's review of
PR #193. This page takes in the amendments. The wording and structure of version 2.1 were approved by Codex, as Jack reported
on 26 December 2026, subject to T3.1, which is version 2.2 (§4.3). Version 2.3 adds T5 (§4.6). Every route classified under it is provisional until its audit
has been independently reviewed.

**Status, 30 December 2026.** Codex has reviewed this standard as it was up to commit 5e9483e, in its reviews of 29 and 30 December and its second look at ∗36. It reviewed §4.9 at commit bc89047c, with ∗37, and accepts it in substance. Its reviews are a reviewer's opinion: §§4.7, 4.8, 4.9 and 5.2 are provisional, as each of them says, and Jack has not adopted them in Jack's own words. What this page says of branches, drafts and pull requests holds for the day it was written. Whether it has been merged is seen in the repository's history, and being merged settles no class and adopts no provisional decision.

Version 1 is `../cc-126/CLASSIFICATION.md`. It is unchanged, and so are the classes given under it.
A table says in its column "standard" which version it uses: `2.3`, `2.2`, `2.1` or `2.0`.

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
| T2 | putting definiens for definiendum | as in version 1, with §§5, 5.1 and 5.2 below |
| T3 | an uncited quantifier step | only on the conditions of §4 |
| T4 | a proposition that PM have said, earlier in the text, they will leave out of references | as in version 1, with T4.1 in §4.2 |
| T5 | a form for two variables of a proposition of ∗10 that the model cites and ∗11 does not state | only on the conditions of §4.6 |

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

**How Lean carries a rule out.** A rule of the list may be done in Lean by another rule or two from it: ∗10·27, for instance, by ∗10·1, T1 and
∗10·11·21, much as PM prove it (p. 150). `TACIT-STEPS.csv` gives both, the rule and the rules used in Lean.

**Chains.** Several rules may be used one after another, with T1 between. The row then names each. A chain may not do
what §4.1 forbids. From the listed rules one can derive ∗11·2 and ∗10·35, so without this the list
would shut nothing out.

### 4.1 Not tacit

- **An exchange of quantifiers**: ∗11·2, ∗11·23, and any chain that does the same. It is substantive.
  The one exception is §6.
- **A change of scope**: ∗10·35, ∗11·55, ∗11·54, ∗10·2, ∗10·12, and that of a description or a class.
- **Parting or joining** what stands under a quantifier: ∗10·22, ∗11·31.
- ∗10·25; ∗12·1, ∗12·11; ∗13·16 and its analogues ∗20·21, ∗21·21; and anything else that is not listed.

### 4.2 T4.1: omitted references to ∗20·43 in ∗22

T4 covers what PM have said they will leave out. T4.1 says how far that goes for ∗20·43.

- **Authority.** The notice after ∗22·52, p. 221, names ∗20·43 among the references that will "in future often be omitted". The
  notice after ∗22·63, pp. 222–223, further supports the use of such propositions of ∗10 as a compressed demonstration needs.
- **What it allows.** To turn an equation between classes round, to join two of them, or to carry one into another expression,
  by an explicit derivation from ∗20·43 and the authorized transformations of ∗10.
- **Condition.** The step must be *shown* to reduce to those. The derivation is given, and not only its possibility.
- **Scope.** From each notice on, and not before it.
- **What it does not allow.** It is no general waiver for ∗20·21, ∗20·22, ∗22·54 or ∗22·55, for putting identicals for one another at will, or for
  uncited reasoning about identity elsewhere in PM. In ∗14, ∗20 and ∗21 nothing is changed by it, since they come before the notice:
  an uncited ∗13·16, ∗20·21 or ∗21·21 there still makes a route PARTIAL.
- **Record.** The column "tacit_steps" gives the exact transformations that come between, and for each omission its historical authority, the page and the
  scope.

Under it ∗22·632, ·633, ·64, ·65, ·811, ·87 and ·92 keep EXACT, provisionally, and ∗22·85 keeps RECONSTRUCTED. Their records are in the tables of ∗22.

### 4.3 T3.1: adjacent printed expressions

This says what condition 1 means where PM print few lines or none. In Jack's words, relaying Codex:

> Where PM supplies references without intermediate demonstration lines, the cited propositions, instantiated as required by the printed context, and
> the target proposition constitute the printed endpoints for condition 1.
>
> Where PM expressly directs an analogous demonstration, its corresponding printed lines may supply those endpoints.
>
> A general analogy expressly established by PM may also supply the corresponding demonstration where the substitution is justified and recorded.
>
> The logical transformation must be unambiguously determined by those endpoints and the printed references.
>
> Alternative mechanical implementations of the same logical transformation are permitted. Substantively different mathematical transformations are not
> interchangeable for the purpose of establishing EXACT fidelity.
>
> All remaining T3 conditions continue unchanged.

- **The general analogy of ∗21.** PM say on p. 212 that the proofs of ∗21 "are usually omitted, since they are exactly analogous to those of ∗20, merely
  substituting ∗12·11 for ∗12·1, and propositions in ∗11 for propositions in ∗10". That sentence also gives the substitution. `TACIT-STEPS.csv` names it where it is used.
- **Basis stays apart.** The column "basis" says whether PM print lines, only references, or a direction ("as in"). Figures for EXACT are to be given
  separately for lines and for references.
- **What it does not do.** It supplies endpoints. It adds nothing to the list of rules, and does not lift §4.1. A reference that is wanted in the lines
  of ∗20 is wanted in ∗21 as well.

Under it the 27 routes that turned on the question keep their classes, provisionally: 20 EXACT and 7 EXACT-ANALOGUE.

### 4.4 Decisions of 26 December 2026 on ∗13·16 and ∗11·55

Jack decided the question that `STAR20-13-14.md` had left open, after Codex had looked at pages 139, 186, 187 and 201 of the first edition. In Jack's words:

> 1. Uncited ∗13·16 remains substantive unless an explicit historical convention authorizes its omission.
> 2. Uncited ∗11·55 remains substantive.
> 3. Preserve PARTIAL for ∗20·13, ∗20·14, ∗21·13 and ∗21·14.

- **Nothing in the rules changes.** Both were already "not tacit" in §4.1. The decisions say that they stay so, and why frequency alone will not alter it for ∗13·16: what counts is a convention that PM state.
- **No such convention has been found.** `../omissions/REPORT.md` lists where PM cite each of the two and where they leave it out, and looks for a passage that announces it.
- **No class changes,** and the version stays 2.2.
- A later claim that a convention exists has to give the passage, its page, and from where on it holds, as T4.1 does for ∗20·43.

### 4.5 Decisions of 28 December 2026

Jack relayed Codex's directions on the questions that had been open. The words in quotation marks are theirs. **No rule of 2.2 is changed and the version stays 2.2.** What follows says how far the rules reach.

**(1) The notice of p. 221.** "Accept the p. 221 omission convention through ∗24 and subsequently, limited to the four expressly named propositions. Record any later qualification or superseding convention."

- T4 and T4.1 hold in ∗24 and after it for ∗22·33, ∗22·34, ∗22·35 and ∗20·43, and for nothing else on the strength of that page. The title of §4.2 speaks of ∗22 because it was written for ∗22.
- The notice does not name ∗21·43 or ∗23·33 ·34 ·35. In ∗23 and ∗25 they may be left out where the model in ∗22 or ∗24 leaves out ∗20·43 or ∗22·33 ·34 ·35, because PM say that the proofs are as those (pp. 226, 241). That is the authority there, and not p. 221.
- The notice of p. 223, on ∗10·11 "and such further propositions of ∗10 as may be required", is for "later propositions in this number", which is ∗22.
- Later notices: p. 257 on ∗20·57 and p. 272 on ∗11·11·3 with ∗21·43 at the end of a proof of equality. They add to p. 221 and do not withdraw it. Each holds from where it stands. How they apply was decided on 30 December 2026 (§4.8): p. 257 is in force from ∗32·14, and p. 272 from ∗34·3, on conditions. So was p. 291 on ∗36·11, for ∗36 alone. `../omissions/CONVENTIONS.md` §2 has them all.

**(2) Commutative and associative laws.** "Do not admit uncited commutativity and associativity as tacit steps without further textual authorization." An uncited ∗22·51, ·52, ·57 or ·7, or ∗23·51, ·52, ·57 or ·7, makes a route PARTIAL. No passage that authorizes it has been found (`../omissions/CONVENTIONS.md` §4).
The laws of ∗4 for ∨ and for the product of propositions are T1, as before.

**(3) Transfer by analogy.** "Record p. 212 as express authorization for transfer by analogy. Do not automatically authorize missing ∗11 counterparts."

- The sentence on p. 212 authorizes ∗12·11 for ∗12·1 and "propositions in ∗11 for propositions in ∗10". That needs a proposition in ∗11.
- Where ∗11 has none, the substitution is not given by p. 212. The route is then PARTIAL unless PM themselves cite the proposition of ∗10 for two variables at that place, as they do ∗10·32 at ∗21·21, ∗10·301 at ∗21·22 and ∗10·43 at ∗21·3, or another passage is accepted as authority for it.
- Each case is recorded, with the number that is wanting.
- One passage may bear on such cases, and we have not relied on it: "All the propositions of ∗10 have analogues which hold for two or more variables. The more important of these are proved in what follows" (p. 161). It says that the analogues hold. It gives them no numbers, and does not say that they may be used without being stated. Whether it is enough is for Jack or Codex.

**Amended on 29 December 2026.** Page 161 has been accepted, on conditions. They are in §4.6. The second and the last point above are superseded so far as they say otherwise, and are kept as they were written.

**(4) ∗14·3** stays UNRESOLVED. The reconstruction for truth-functions is documented apart from it, in `STAR14-3.md`.

**(5) ∗20·53 ·54 and ∗21·53 ·54.** The restricted readings, α as ẑ(φ!z) and R as x̂ŷφ!(x, y), are accepted, and the classes given on them stand. The alternatives for any class or relation are kept in `ALTERNATIVE-READINGS.csv`.

**(6) Definitions as proved equivalences.** See §5.1.

### 4.6 T5: analogues that PM authorize and do not number (version 2.3)

29 December 2026. Jack was asked "Accept page 161 as authority for two-variable forms PM never state?" and chose "Yes, page 161 is enough"; we had recommended the opposite. The same day Jack relayed that Codex approves it "with qualifications", and asked to "amend the fidelity standard to recognize expressly authorized but unenumerated multivariable analogues":

> 1. The corresponding ∗10 proposition is identifiable.
> 2. The multivariable transformation is structurally faithful.
> 3. All binding, scope, freshness and typing conditions are met.
> 4. The analogue is independently derivable in the relevant calculus without introducing a new primitive.
> 5. No additional substantive inference is concealed by the generalization.
>
> Record these dependencies as textually authorized, unnumbered analogues. Do not invent ∗11 identifiers or represent them as individually printed theorems. […] Apply this rule prospectively wherever the same textual authorization genuinely applies. Do not extend it into a general licence for uncited mathematical reasoning.

**T5.** Where PM direct an analogy, and the model cites a proposition of ∗10 of which ∗11 has no counterpart, its form for two variables may be used if all five conditions are met. The route is at best EXACT-ANALOGUE.

- **Two passages are needed.** One is for the form: "All the propositions of ∗10 have analogues which hold for two or more variables" (p. 161). The other directs the analogy at that place: p. 226 for ∗23, p. 212 for ∗21. Page 161 alone does not make T5 apply.
- **How the conditions are read.** (1) The model's own line or bracket cites the number. (2) (x, y) stands for x throughout, in the order of ∗11·01, and nothing else changes. (3) and (4) The form is stated by itself in Lean, with its quantifiers written out, and proved with no axiom of comprehension or reducibility. That proves the schema and not its use: **(3) must be checked again for what the route puts into it** (below). (5) If the route draws more from it
  than it says, the further step is recorded and must be allowed on its own account.
- **The instantiation is checked at each use** (clarified on 29 December 2026, after Codex's review). A well-typed schema does not show that a particular substitution meets its side conditions. For each use the register says what the route puts for each function, and that these are functions of (x, y) at the types of the schema, that x and y are bound where the schema binds them,
  and that no variable of what is put in is caught by them or by a prefix of the route. The Lean proof of the route has to make that same substitution.
- **Two variables only.** For three or more, this section must first be extended, with the order of all the binders. The notice on p. 157 (`../omissions/NOTICES.csv`), that ∗11 can be extended "to any finite number of variables", bears on it and does not settle it.
- **It is recorded** in `UNNUMBERED-ANALOGUES.csv`, a row for each use, and in the column "tacit_steps" as "T5 ∗10·N for (x, y)". The Lean names begin with "xy". They are ours, and no number of ∗11 is given.
- **What it does not do.** Where the model itself leaves the proposition of ∗10 out, the route stays as the model is: ∗23·48 and ∗23·49 stay PARTIAL. It does not touch the commutative and associative laws, ∗13·16 or ∗11·55, which are not forms of ∗10 for more variables.

### 4.7 A correction by the authors (provisional)

Status, three things kept apart:

- **Decided** on 29 December 2026 by the project's coordinator, another Claude, under the authority that Jack delegated that day for the open decisions.
- **Codex concurs**, in its reviews of the same day. That is a reviewer's opinion and does not adopt the rule.
- **Not adopted by Jack in Jack's own words.** Until that happens, the rule is provisional.

The rule:

- RECONSTRUCTED is for a route where something printed "had to be emended or supplied by us" (version 1, §2). **Where PM themselves correct a statement in a printed list of errata, that correction alone does not lower the class.** The route is marked "author-corrected" in the column "emendations", with the list, and classed on its other grounds.
- Our own emendations still lower it, also where they are well supported. So ∗23·84 and ∗23·85 stay RECONSTRUCTED.
- **A general warning is no correction of each place.** The errata at the front of Volume I (1910) have: "p. 218, last line but one, *for* "Λ" *read* "Λ̇" [owing to brittleness of the type, the same error is liable to occur elsewhere]." (Read on the page image, Michigan copy.) That corrects p. 218. It says that there may be other places and names none, so a dot that we supply elsewhere is still our emendation, and the class stays. ∗34·32 stays RECONSTRUCTED; without its two dots it would be EXACT. ∗33·28, ∗33·29, ∗33·32, ∗34·301 and ∗34·302 stay as they are too. Decided by the coordinator on 30 December 2026, on Codex's advice (review of ∗35, §7), and provisional like the rest of this section.
  - **Each supplied dot carries a note of that authority:** the restoration is ours, and the authors' warning supports it. The warning is about Λ. At ∗33·28 the dots are over V, so there it is support by likeness only, and the note says so. The records of ∗34 have such notes for ·301, ·302 and ·32; those of ∗33 take them with their next change.
  - A rule of its own for misprints of a kind that PM name, where the type leaves one reading only, is possible and has not been made. It would have to state its conditions and what becomes of the earlier classes.
- The printed form, and its refutation if there is one, stay on record.
- It concerns ∗23·81, and ∗25·37 and ∗25·412, which are PARTIAL on other grounds. In the 150 routes of ∗14, ∗20 and ∗21 it changes nothing: there the 1912 list has only ∗14·111, where E1 departs from it (`AUDIT.md` §12).

### 4.8 The notices of pp. 257, 272 and 291 (provisional)

Status, three things kept apart, for pp. 257 and 272; that of p. 291 is under (3):

- **Decided** on 30 December 2026 by the project's coordinator, another Claude, under the authority that Jack delegated on 29 December for the open decisions.
- **Codex advised both**, in its reviews of ∗30 (§3), ∗31 (§§4 and 7), ∗32 (§§3, 4 and 8), ∗33 (§§3 and 7), ∗34 (§§1 and 4) and ∗35 (§§3, 4 and 8). It read the notices in a transcription; we read them on the page images (Michigan copy, one reader). Its advice does not adopt the rule.
- **Not adopted by Jack in Jack's own words.** Until that happens, the rule is provisional.

**(1) P. 257 (N22) is in force from ∗32·14 on, for ∗20·57 and nothing else.** After ∗32·133 PM say: "The use of ∗20·57 will in general be tacit. It happens constantly that we have propositions such as ∗32·13, in which a descriptive expression is shown to be identical with a class. In such cases, whenever the properties of the class are asserted of the descriptive expression, ∗20·57 is relevant."

- **What may be left out:** the reference to ∗20·57, where a property passes between a class and a descriptive expression that has been shown identical with it. The step then falls under T4, and a route that is otherwise EXACT stays EXACT.
- **Not before ∗32·14.** It does not reach back to ∗30, ∗31 or ∗32·1 to ·133.
- **Not ∗21·57.** A descriptive expression for a relation, as CnvʻP, has nothing from this page. An expression for a class that a relation determines, as the class of referents of y in ∗32·13, is one for a class and is covered.
- **It lets go a reference and nothing else.** The identity must itself be proved, and cited where the route uses it. **That it must be cited there is a safeguard of this project and not in PM's words:** they speak of an expression that "is shown to be identical with a class", which can mean shown earlier. But they announce only that ∗20·57 will be left out, and nothing about the proposition that gives the identity. An uncited change of scope, assumption of existence or turning round of an identity stays an uncited need.
  ∗20·57 has the class first, "ẑ(φz) = (ια)(fα)". ∗32·11 has that order. ∗32·13 has the other, and ∗20·59, by which PM get it, is not named in the notice.
- **Two wider readings, possible and not adopted.** They are separate questions, and the second goes further. Codex advised against both "for now", and the coordinator kept the rule as it is, on 30 December 2026, after the reviews of ∗32, ∗33 and ∗35. Neither would reach back before ∗32·14 or cover ∗21·57.

  *First extension: the notice also covers turning the identity round (∗20·59).*
  - For it: ∗32·13 is PM's own example, and it has the description first. Before the notice, at ∗32·132 and ·133, they cite ∗32·13 (∗32·131) with ∗20·57 and say nothing of ∗20·59. **After it, at ∗33·13 (p. 263), they do so again: "[∗33·11 . ∗20·3·57]", and ∗33·11 has the description first.** Codex finds the case "appreciably stronger" for that.
  - Against it: the notice names one proposition. ∗20·59 is a theorem of its own, and PM cite it at ∗32·13 ·131 and ∗33·11. At ∗33·13 they cite ∗20·57 itself, so what is left out there is ∗20·59 alone.
  - Limits, if it is adopted (Codex's): only the turning that one application of ∗20·57 needs; the identity is cited; the conversion is shown; ∗20·59 stays among the sources when omitted references are followed; no other identity may be turned round.
  - Effect: ∗32·18 ·181 and ∗33·13 to EXACT, ∗33·131 ·132 to EXACT-ANALOGUE. ∗33 would have 8 EXACT, 9 EXACT-ANALOGUE, 6 RECONSTRUCTED, 46 PARTIAL, for 7, 7, 6, 49.

  *Second extension: besides that, the identity need not be cited where it is used, if it has been shown before.*
  - For it: "is shown to be identical with a class" can mean shown earlier. In ∗33 PM go on using what ∗33·13 ·131 ·132 give, and do not print ∗33·11 ·111 ·112 each time.
  - Against it: the auditor would have to supply a proposition that the demonstration does not name, and there can be more than one, each with its own needs of scope and reducibility. At ∗33·13 PM do name the identity, and ∗20·57 too.
  - Limits: none have been worked out. Codex does not yet find in it "a sufficiently determinate permission".
  - Effect: in ∗33, with the first, 19 EXACT, 13 EXACT-ANALOGUE, 7 RECONSTRUCTED, 30 PARTIAL. ∗33·28 stays PARTIAL even so, because its proof exchanges two quantifiers. For ∗32 it has not been worked out.

  The figures for ∗33 above are Codex's, on the classes first submitted (PR #237, commit 7ddb14a). ∗33·103 has since become UNRESOLVED, and the figures were made again in PR #237, commit 24b063e (`ROUTES.md` of ∗33, "The notice of p. 257"). One route goes from PARTIAL to UNRESOLVED in each:

  | ∗33, 69 propositions | EXACT | EXACT-ANALOGUE | RECONSTRUCTED | PARTIAL | UNRESOLVED |
  |---|---|---|---|---|---|
  | as the rule stands | 7 | 7 | 6 | 48 | 1 |
  | with the first extension | 8 | 9 | 6 | 45 | 1 |
  | with both | 19 | 13 | 7 | 29 | 1 |
- **Each use is recorded** in `T4-STEPS.csv` of its section, with the page, and in columns of these names: "identity", the identity as the route has it; "property_transferred"; "lean_lemma", the lemma that makes the transfer; "identity_between", which says "classes". As for every notice, "derivation" has the references that PM leave out, so here ∗20·57 alone; "what_is_done" names the proposition that proves the identity and the one that PM cite. The auditor has to see that the identity is proved in Lean and that both its sides are of a type of classes, and only then writes "classes".
  The dependency graph checks only what the fields say. It cannot tell a class from a relation.
- **Inheritance.** With omitted references followed, the route has ∗20·57 behind it. ∗20·57 is PARTIAL, so such a route inherits PARTIAL in that reading, also if it is EXACT itself.

**(2) P. 272 (N24) is in force from ∗34·3 on, ∗34·3 included, under the five limits below.** Before ∗34·3 PM say how a proof that two relations are equal ends, and: "We shall in future omit these steps, and write "⊃⊢.Prop" after we have established xRy .≡. xSy or Hp .⊃: xRy .≡. xSy. A similar ellipsis will be made in proving the equality of classes."

| Last line established | Proposition | May be left out |
|---|---|---|
| xRy .≡. xSy | R = S | ∗11·11, ∗21·43 |
| Hp .⊃: xRy .≡. xSy | Hp .⊃. R = S | ∗11·11, ∗11·3, ∗21·43 |
| x ∈ α .≡. x ∈ β | α = β | ∗10·11, ∗20·43 |
| Hp .⊃: x ∈ α .≡. x ∈ β | Hp .⊃. α = β | ∗10·11, ∗10·21, ∗20·43 |

PM name the numbers for relations only. Those for classes are ours, as the like of them.

- **Conditions.** The equivalence is the last line before "Prop". Its sides are the sides of the equation, in the same order. x and y are real variables, different from each other, and free neither in the hypothesis nor in what is equated. The hypothesis and its scope do not change: "p .⊃. xRy :≡: xSy" is another formula and does not count. The types are right. Where a side is a description, as Rʻu, it must also be proved that it exists and that its scope is right: two descriptions that describe nothing make "x ∈ Rʻu .≡. x ∈ Sʻv" true and "Rʻu = Sʻv" false. The notice supplies neither.
- **Not covered:** an implication one way, an inclusion, an equation turned round, extensionality in the middle of a proof, or any further step.
- **How it came into force.** It was switched off at first, because the check of such endings in the dependency graph was not sound. Codex's reviews of ∗31 (§4.2), ∗32 (§8) and ∗33 (§7) each found faults there, and those were mended. Its review of ∗34 (§4) finds the check "suitable for restricted prospective use with individual human review". The coordinator then put the notice in force, provisionally, on 30 December 2026. The five limits are Codex's (§4.4):
  1. **Complete evidence for each ending, audited one by one:** the last line that PM print, the type of each expression, the letters for the arguments, their freshness, the scope, and whatever has to be proved to exist.
  2. **Descriptive expressions stay refused wherever they stand in the last line or in the proposition:** as a side, inside a side, or in the hypothesis, also when they are in the hypothesis alone. So ∗35·48, with "ᗡʻP ⊂ α" for its hypothesis, and ∗35·481 are refused. "Hp" in the last line counts as the hypothesis that it stands for. This holds until there is a separate decision. In the fields descriptions are written with "℩" or "ʻ" and in no other way.
  3. **The first uses that change a class are reviewed one by one by Codex,** with the original and the normalized text side by side. Until then the class is given as awaiting that review and does not count as settled. Those at ∗35 have been reviewed (below). That is a judgment on them and no general leave, so a new use that changes a class is given as awaiting review as before.
  4. The faults that Codex found in its last review are kept as tests of the check.
  5. This section and the register of notices (`../omissions/NOTICES.csv`, N24) are changed together.
- **It lets go references and nothing else.** It supplies no substitution of equals, no existence of a description and no change of scope. A route that needs one of these, uncited, stays PARTIAL for it.
- **Before ∗34·3 it excuses nothing.** An ending like this at ∗34·29 or earlier has nothing from this page.
- **Each use is recorded** in these fields:
  - "last_line" and "proposition": the form that is checked. "ending_form": exactly "as printed" or "normalized". With "normalized", as after renaming a bound variable, "ending_as_printed" has PM's own wording; with "as printed" it is empty.
  - "ending_obligations": "none", once whatever the scopes require has been proved. If something is open, the field names it and the use is refused. "ending_checked": "yes", once the auditor has seen that the line is PM's last, that each expression is well formed and of the kind and type it is taken for, that x and y are different and not free in the hypothesis or in what is equated, that the scope has not changed, and that a normalized form is equivalent to what the print says.
  - The references left out stay on record as for every notice, in "derivation".
- **What the check can and cannot show.** It reads these fields and nothing in prose. It sees signs, brackets, dots and kinds of expression, and never the meaning. **So passing it is necessary and never sufficient:**
  - At commit 33bdfef of PR #240 Codex found that it passed an abstract "ẑ(12)", whose body is no proposition. That is to be refused from the next version on, but the limit is one of principle.
  - From the version after commit 22a8251 of PR #242 on, it is to work out "↿", "↾" and "↑" itself by ∗35·01 to ·04 from PM's form in "ending_as_printed", and to refuse a use where the result differs from "proposition". It is then also to refuse a bound letter that is repeated, as in "ûû(uRu)".
  - It asks that "ending_as_printed" be filled, and cannot tell whether that is what PM print, nor whether the normalized form is equivalent to it.
  - It refuses some that are sound: an abstract with brackets inside it, as x(ẑŵ(zRw))y, where x{ẑŵ(zRw)}y passes; anything with a digit, as powers written with raised numerals; a bound variable with the same letter as an argument. An equivalent form may then be entered as "normalized", with PM's own text beside it.
- **Inheritance.** With omitted references followed, the route has the propositions left out behind it. ∗21·43 and ∗20·43 are EXACT and inherit PARTIAL, so such a route inherits PARTIAL in that reading, also if it is EXACT itself.
- **A similar proof may take the ending of its model, where that ending is genuinely preserved.** §4.3 lets the lines of a model stand for those of a proof that PM direct to be made like it. Four things are required (Codex's review of ∗35, §3):
  1. PM themselves direct the similar proof.
  2. The model has a last line that qualifies under this notice. A bracket with references only gives none; so ∗35·42 ·421 ·422 have nothing from here.
  3. The line, its arguments and the proposition, as turned to the new case, are recorded by themselves and meet the conditions of the notice by themselves.
  4. Whatever else the change of case requires is accounted for apart.

  **The record says that the auditor supplied the line and that PM print none there.** "ending_form" is then "normalized", and "ending_as_printed" has the proposition and PM's direction word for word, says that no line is printed, and gives the last line of the model as turned to the case. The route is at best EXACT-ANALOGUE.
- **An open question: a description in the hypothesis alone.** Codex holds that the notice could safely be extended to a hypothesis that has a description and does not change. The hypothesis is a proposition already formed; ∗11·11 and ∗11·3 concern the letters x and y, and ∗21·43 the two relations equated; none of them needs the description to describe something. It would give nothing for a description inside what is equated. The coordinator has not adopted it. Effect at ∗35: ·48 to EXACT and ·481 to EXACT-ANALOGUE, after a review of each, so 21, 14, 56, 6 for 20 EXACT, 13 EXACT-ANALOGUE, 58 PARTIAL and 6 UNRESOLVED. No other route of ∗35 is refused for its hypothesis alone.
- **The first uses, at ∗35, have been reviewed one by one.** (PR #241, commit c3a4752, `P272-ENDINGS.csv`; Codex's review, §3.) Sixteen routes have their class from this notice, and Codex accepts all sixteen:
  - nine EXACT: ·11 ·12 ·13 ·22 ·31 ·354 ·82 ·822 ·831;
  - seven EXACT-ANALOGUE, by a similar proof: ·14 ·16 ·17 ·23 ·32 ·33 ·34, with two endings each at ·16 and ·17.

  ∗35·834 has such an ending as well, accepted, and stays PARTIAL because ∗23·33 is wanting. The restrictions "↿", "↾" and "↑" were written out by their definitions, and Codex accepts that as normalization. All this is a reviewer's judgment on readings of the transcription. It does not adopt the notice, and the classes stay provisional.
- **∗34 has no use of it.** The one ending of this kind there is ∗34·63. Its left side is a description, Cnvʻ(R²), and it needs ∗21·57, which is not cited. So it is refused, and is PARTIAL in any case. No class of ∗34 depends on the notice.
- ∗20·43 is covered by p. 221 as well, on its own terms (§4.5 (1)). One occurrence is recorded once.

**(3) P. 291 (N25) is in force from ∗36·2 on, inside ∗36 only, for the reference to ∗36·11 and nothing else.** After ∗36·13 PM say: "The following propositions are obtained from those of ∗35 by means of ∗36·11, which, as it is used in each case, is not referred to again." (Read on the page image, Michigan copy.)

- **Status:** decided on 30 December 2026 by the coordinator, under the same authority. **Codex has reviewed it** (review of ∗36, §3): the three limits are right, the notice ends with ∗36, and the nine EXACT uses are accepted by number. That is a reviewer's judgment, on the transcription. Jack has not adopted the notice in Jack's own words, so it is provisional.
- **What may be left out:** the reference to ∗36·11, P⥏α = α↿P↾α, where a proposition of ∗35 is put into the notation of ∗36. The step then falls under T4.
- **Not before ∗36·2, and not after ∗36.** PM say "the following propositions", and they print the reference again in later numbers. ∗36·13 cites it.
- **It lets go a reference and nothing else.** The propositions of ∗35 have to be cited. Any further need, as ∗21·43, ∗21·57, an exchange or a change of scope, is judged without it.
- **Each use is recorded** in `T4-STEPS.csv` of ∗36, with the page, and with ∗36·11 alone in "derivation".
- **Inheritance.** With omitted references followed, the route has ∗36·11 behind it, which is PARTIAL (§5.2).
- **Uses** (PR #243, commit cdedd9d): 14 records at 12 routes. Codex accepts ·2 ·203 ·23 ·24 ·241 ·27 ·28 ·29 ·34, all EXACT. ·21 ·26 ·4 are PARTIAL for other reasons, and the notice is rightly used there for the conversions alone.
- **No class rests on it.** By the definition ∗36·01 the two sides of ∗36·11 are one formula, so T2 already allows what is done at these places (§5.2). Three things are kept apart:
  - PM do say that they leave the reference out. The notice and its fourteen records stay, as evidence of how PM work.
  - Fidelity to the printed inference needs nothing more there: T2 is enough.
  - The reading that follows omitted references keeps ∗36·11 behind these routes, since PM themselves name it as left out.

  ∗36 has 12 EXACT and 11 PARTIAL. It would have 3 and 20 only if both T2 and the notice were denied.

**No class of ∗14 to ∗31 changes.** No route there uses any of these notices. The first uses of p. 257 are in ∗32.

### 4.9 The remark of p. 308 on ∗32·12 and ∗32·121 (provisional)

Decided on 30 December 2026 by the project's coordinator, under the authority that Jack delegated on 29 December. Codex reviewed it later that day, with ∗37, and accepts it in substance. It stays provisional, and Jack has not adopted it in Jack's own words.

Just before ∗37·7 PM say (read on the page image, Michigan copy): "It will be observed that the hypothesis E!! R⃗“β or E!! R⃖“β is always verified, in virtue of ∗32·12·121. Hence the following applications of ∗37·6 ff.:"

- **It counts as PM's own citation of ∗32·12 and ∗32·121,** at propositions that do not print them again. It is no notice of an omission, since PM do not say that they will leave anything out; so it is not under T4 and not in `../omissions/NOTICES.csv`.
- **Limits.** It serves only to discharge that hypothesis, and only from ∗37·7 to ∗37·791, at propositions that are applications of ∗37·6 and those after it. It gives nothing else.
- **The step from "(y) . E! R⃗ʻy" to "E!! R⃗“β" is accounted for by itself** at each place.
- **Where it matters.** By the report of the work on ∗37, ∗37·702 ·703 ·706 ·707 ·708 ·709 ·71 ·711 ·712 ·713 cite only ∗37·61, ·63, ·64, ·65 or ·66. The records of ∗37 give the class with the remark as the main one, and list every route whose class rests on it, with the figure without it. ∗37 was not finished when this was written, so no figure stands here.
- **Against this reading:** PM print the two references in brackets at ∗37·7 ·701 ·704 ·705 ·79 ·791, after the same remark. One can take that as a sign that they thought them needed where used.

## 5. Discharged by definition

A citation may have nothing left to do once a definition is unfolded, both sides being then one formula. It counts as
discharged under T2 if **Lean checks the identity**. The table then has it in the column
"discharged_by_definition", with the Lean check, and *not* among the citations used. It is not
an invocation of the theorem cited. `DISCHARGED.csv` lists the identities.

### 5.1 A definition of PM that is a proved equivalence in Lean

"Permit Lean implementations of printed definitions by proved equivalences where faithful definitional correspondence is established. Document any additional mathematical reasoning." (28 December 2026.)

It may be used as T2, where PM cite the definition or put definiens for definiendum, if three things are recorded:

1. **The correspondence.** The two sides of the equivalence are the definiendum and the definiens as printed, at the same types, for every formula that PM's definition covers.
2. **The reasoning.** What the proof of the equivalence uses, rule by rule, and that it needs no premiss that the route does not have.
3. **The place.** It is used where the definition would be used, and for nothing further.

It is not a "discharged" citation: that needs one formula on both sides. `DEFINITIONS-BY-EQUIVALENCE.csv` lists the cases. There is one so far, ∗10·01.

### 5.2 Conversion by a definition, and the assertion of the equality (provisional)

Decided on 30 December 2026 by the project's coordinator, under the authority that Jack delegated on 29 December, on Codex's advice (review of ∗36, §§4 and 5). Not adopted by Jack in Jack's own words. It says how far T2 goes, and changes no class.

PM say on p. 102 (read on the page image, Michigan copy): "when two different sets of symbols express the same proposition in virtue of a definition, say ∗1·01, and one of these, which we will call (1), has been asserted, the assertion of the other is made by writing "[(1).(∗1·01)]" before it, meaning that, in virtue of ∗1·01, the new set of symbols asserts the same proposition as was asserted in (1)."

- **T2 covers conversion.** An assertion that the route *already has* may be put into the symbols of a definition that PM print, or out of them. This needs no equation, no substitution of equals and no reflexivity. PM name the definition on p. 102; where they do not print that reference, T2 lets it go, as in version 1. So a proposition of ∗35 about α↿P↾α may be written with P⥏α by ∗36·01.
- **Its conditions.** The definition is one that PM print. The two assertions are one formula once it is written out, and Lean checks that, or §5.1 is met. Nothing else changes: not the scope of a description, not the order or number of the terms, not the types.
- **T2 does not cover the assertion of the equality itself.** Written out, ⊢ . P⥏α = α↿P↾α is ⊢ . α↿P↾α = α↿P↾α. That is still an assertion, and nothing in the route has asserted it. It needs reflexivity, ∗20·2 for classes and ∗21·2 for relations, and if that is not cited the reference is wanting. The citation of the definition alone does not give it.
  - So **∗36·11** stays PARTIAL, for ∗21·2, and **∗24·101** stays PARTIAL, for ∗20·2 (Λ = −V, by ∗24·02).
  - A rule that lets PM assert the equation of a definition with no more than the definition cited is possible and has not been made. It would have to be justified by itself and applied to the earlier cases as well.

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
given when a route is cited as EXACT. An unaudited number is never counted as a class. UNRESOLVED is the weakest in that order, so a route with an UNRESOLVED and a PARTIAL one behind it inherits UNRESOLVED; how many go back to a PARTIAL route is another count and is named so.

## 8. Basis of comparison

Kept from version 1: "lines" (a printed Dem.), "references" (a bracket only), "as in" (another demonstration). EXACT
on references alone is a weaker finding.

## 9. Columns

`number, page, basis, local_class, inherited_class, inherits, class_before, standard, printed_citations,
tacit_steps, exchanges, discharged_by_definition, emendations, uncited, lean_route, lean_other_proof, reason`

"class_before" is the class or word given last before this table, with its meaning then. The other rules of version 1 §4
(own text, emended is not wrong, one route one class, premisses apart, earlier records stay) hold still.

From ∗33 on there are two columns more, for the dependency graph: "uncited_numbers" in `ROUTE-CLASSES.csv`, only the numbers that are used and not cited, or "none"; and "printed_here" in `CONCORDANCE.csv`, what the page prints at that line, or "none".

## 10. Versions

| Version | Date | Change |
|---|---|---|
| 1 | 25 December 2026 | `../cc-126/CLASSIFICATION.md` |
| 2.0 | 26 December 2026 | Jack's approval of CC-126 with amendments (after Codex's review of PR #193): T3 on five conditions, list T3-1.0, §§5 to 7 and 9 |
| 2.1 | 26 December 2026 | T4.1 (§4.2), by Jack, relaying Codex. It closes the one question that 2.0 had left open. Nothing else changes, so that a class given under 2.0 stands under 2.1 |
| 2.2 | 26 December 2026 | T3.1 (§4.3), by Jack, relaying Codex. It answers the question that 2.1 had left open. The list T3-1.0 is as it was, and a class given under 2.1 stands under 2.2 |
| 2.3 | 29 December 2026 | T5 (§4.6), by Jack, relaying Codex, on five conditions. It amends §4.5 (3) and nothing else, so a class given under 2.2 stands under 2.3 unless it turned on a missing counterpart in ∗11 |

**Under 2.3, without a new version:** 29 December 2026, a correction by the authors themselves (§4.7), provisional: decided by the coordinator, Codex concurs, not adopted by Jack in Jack's own words; and the clarification of T5 (3), that the instantiation is checked at each use (§4.6).

30 December 2026, how the notices of pp. 257 and 272 apply (§4.8), provisional in the same way: p. 257 from ∗32·14, p. 272 from ∗34·3 and not in force yet. Later that day, after Codex's review of ∗34, p. 272 was put in force from ∗34·3, under five limits. After its review of ∗35: similar proofs, descriptions in a hypothesis, and the sixteen uses at ∗35 (§4.8 (2)); and the general warning in the errata of Volume I (§4.7). And the notice of p. 291, from ∗36·2 and inside ∗36 (§4.8 (3)). After Codex's review of ∗36: that notice is reviewed, and §5.2 says how far T2 goes, so that no class rests on it. Last, the remark of p. 308 (§4.9), which Codex reviewed later that day with ∗37.

**Decisions under 2.2, without a new version:** 26 December 2026, ∗13·16 and ∗11·55 stay substantive (§4.4).
28 December 2026, by Jack, relaying Codex: the reach of p. 221, commutative and associative laws, transfer by analogy, ∗14·3, the readings of ∗20·53 ·54 and ∗21·53 ·54 (§4.5), and definitions by proved equivalence (§5.1).
