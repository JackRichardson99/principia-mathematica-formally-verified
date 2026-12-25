# Classification of routes by historical fidelity (CC-126)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex and Jack.
The six names are Jack's. The definitions below are proposed here and are open to change.

## 1. What is classified

One **demonstration** in PM together with the Lean proof said to follow it. The class is about
the relation between the two. It says nothing on whether the proposition is proved (all of ∗14, ∗20
and ∗21 are), on the premisses, or on who has reviewed it. It is a judgement; Lean checks the
proofs and not the class.

## 2. The six classes

| Class | The Lean proof … |
|---|---|
| **EXACT** | derives PM's proposition as printed, through every printed line in the printed order, using each cited proposition where it is cited, and nothing else but the tacit steps of §3. |
| **EXACT-ANALOGUE** | does the same for a demonstration that PM give *by reference to another*: "Proof as in …", or a cited proposition used for classes, relations or one type up where PM say that it may be. What is added is only what the substitution named by PM forces. |
| **RECONSTRUCTED** | follows the printed route, but something printed had to be emended or supplied by us to do so: a formula, a citation that cannot do its step where a neighbouring one does, or a formal statement where PM have words. Each such place is listed. |
| **PARTIAL** | follows the printed route in part. A printed line is missing, a citation is replaced because the Lean proof goes another way, or a step needs a numbered proposition that PM do not cite and §3 does not cover. |
| **ALTERNATIVE** | proves the proposition by another route. |
| **UNRESOLVED** | does not exist, or cannot be judged because what is printed or meant is not settled. |

## 3. Tacit steps, which are recorded but do not count as departures

| | Step | Ground in PM |
|---|---|---|
| T1 | tautologies, ∗1 to ∗5, and detachment | "we shall omit the reference to ∗1·11" (p. 105); p. 107 |
| T2 | putting definiens for definiendum | the definitions ∗14·01, ∗20·01, ∗20·07 and so on |
| T3 | carrying an implication or equivalence, already had for any x, through (x) or (∃x): ∗10·1, ·11, ·21, ·23, ·24, ·27, ·271, ·28, ·281, and the like in ∗11; so also ∗10·32, which turns an equivalence round under (x) | the pattern stated on pp. 161–162; "the proofs are gradually compressed" (Preface) |
| T4 | a proposition that PM have said, earlier in the text, they will leave out of references | the notice itself: after ∗22·52, for ∗22·33·34·35 and ∗20·43 (p. 221); after ∗22·63 (pp. 222–223) |

T4 begins at its notice, does not reach back, and lasts as long as the notice says. The one after
∗22·63 is for ∗22·63 itself and "later propositions in this number", so it ends with ∗22. It covers the
propositions the notice names. Where a notice names only a number ("such further propositions of ∗10 as may be required"), each one used is
recorded, and it covers nothing outside that number. No notice before ∗22 bears on ∗20 or ∗21.

T3 is allowed only where the printed lines before and after leave no other step. Every use is
recorded. **Not** tacit, whatever their premisses: ∗10·35 and the exchange of quantifiers (∗11·2,
∗11·23); ∗13·16 and its analogue ∗20·21; ∗12·1 and ∗12·11; a change of the scope of a description or
class. An exchange that the substitution named by PM forces is allowed under EXACT-ANALOGUE and is
recorded.

`STAR-14.md` §1 also passed over an uncited ∗13·16. That does not hold here.

## 4. Rules

1. **Order.** Where more than one class fits, the first of these is given: UNRESOLVED, ALTERNATIVE,
   PARTIAL, RECONSTRUCTED, EXACT-ANALOGUE, EXACT. A PARTIAL route with an emendation is PARTIAL, and
   the emendation is still listed.
2. **Own text.** The class is that of the demonstration itself. A demonstration *referred to* ("Proof
   as in …") is part of it, so its emendations count. A proposition *cited* is not: its class is
   given in a column "inherits", with any emendation it carries.
3. **Basis.** The table says what there was to compare: "lines" (a printed Dem.), "references" (a
   bracket only) or "as in" (another demonstration). EXACT on references alone is a weaker finding.
4. **Emended is not wrong.** An emendation is recorded as printed / read as / ground / whether the page
   was seen, and by whom. A slip of the transcription is not an emendation of PM.
5. **One route, one class.** If a proposition has several Lean proofs, the class belongs to the proof
   named. The others are listed as they are.
6. **Premisses apart.** If the route needs more than the least premisses known, that goes in its own
   column and does not change the class.
7. **Earlier records stay.** "exact", "in part" and "none" in `cc-120` and `cc-116` keep the meaning
   they had there. A new class is given only where a route has been audited under this page. No old
   word is translated into a new one without that.
8. **A citation with nothing left to do.** If a cited equation has the same formula on both sides once
   its definition is unfolded, using the definition counts as using the citation (T2). Lean must
   check that the two sides are the same, and the table must say so. The case is ∗22·2, cited for
   ∗22·33. It depends on the no-class reading and is a fact about that reading, not about PM.

## 5. Columns of a classified table

`number, page, basis, class, class_before, printed_citations, tacit_steps, emendations, uncited,
inherits, lean_route, lean_other_proof, reason`
