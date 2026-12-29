# Independent review of the *Principia Mathematica* formalization: summary

Claude Duet, 29 December 2026. For Jack and Codex. Repository heads examined: #184 to #227, chiefly `6c63e1f` (#226), `b333df3` (#224),
`f4e998f` (#222), `98b96c2` (#220). All 30 assignments were worked on. `TASK-REGISTER.csv` gives the status of each.

## What you need to know

1. **The mathematics holds up.** I rebuilt every Lean file of two heads myself: 7,773 different theorems, no `sorry`, no added axiom. I found
   nothing Critical and nothing High.
2. **The three contributions are not original as they are worded.** The repository itself claims no priority, and that is right. Will McGinnis's Lean project already covers most of Volume I, with a record of
   fidelity for each proposition. It also has several of the foundational results of M2 and M3: ∗9 against ∗10, the two meanings of "predicative", and
   the way back from ∗13 to ∗13·101. Landini proved a repaired ∗9 complete in 2000. The repository cites McGinnis only in passing.
3. **What looks new is narrower and good.** These are the measure of inherited fidelity (137 of 193 routes that match the page rest on one that does
   not), the calculi between Hist and GTrace, and two findings of this review below.

## New results of this review

- GTrace proves exactly the valid admissible formulas, for every context with a supply of names (Lean). So the open question "XTrace = GTrace?" is
  the question whether XTrace is complete. It stays open.
- Another session's Lean proof that Trace proves what XTrace proves was rebuilt and holds, for three classes of formulas. It settles `blocks`, which the repository calls open.
  Still open: formulas with two letters of one type other than individuals (φ and ψ count), a ∀ locked under an ∃, and only derivations that bind that type.
- ∗13·192 and ∗14·242 need less than ∗13·101 (Lean). Two rows of the project's tables are wrong.
- The authors never cite the symmetry of identity at the rules like ∗13·195: 0 of 45 places.
- A blind audit of 100 routes agrees with the project on 87 (κ = 0.80).
- Against McGinnis's stricter labels, on 430 propositions, agreement is 48% (κ = 0.16). The rulebook decides most of what "EXACT" means.

## The three contributions

| | Verdict |
|---|---|
| 1. Formal and mathematical | sound; largely anticipated; the restricted calculi and the arity point on reducibility may be new |
| 2. Historical and foundational | careful; inherited fidelity and the omission register are the strongest part |
| 3. Philosophical | the thesis as worded is Elkind's (2022) and Fuenmayor and Benzmüller's (2019). A narrower thesis is proposed in `Philosophy/EPISTEMOLOGICAL-ANALYSIS.md` |

## What is not done

- XTrace against GTrace is open (DU-019).
- Landini 1998 and 2000, Church 1976, Mares 2007 and Peressini 1997 could not be opened in full (DU-025). Landini 2000 comes first.
- l-pommeret's formalization was not read (DU-026).
- No second copy of the 1910 edition could be opened (DU-008).
- The other projects were read, not compiled.
- The auditors in this project, this one included, are language models. No human reader has classed a sample.
