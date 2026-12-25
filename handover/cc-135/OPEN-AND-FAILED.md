# Open points and failed approaches

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.

## Open

1. **The exact strength of `HistX`.** Known: no theorem has two ∃ in its prefix (`histX_cnt`), and ∗9·31 and ∗10·52 are
   theorems. Whether every theorem of `GTrace` with at most one ∃ is one, is not known. In the table this leaves six halves of
   equivalences undecided in `HistX`, all with prefix ∀∃∀: ∗10·22 ⊃, ∗10·29 ⊂, ∗10·42 ⊃, ∗11·57 ⊃, ∗11·58 ⊂ and ∗11·59 ⊃.
   In `Hist` and `Stage` they are decided.
2. **∗9·31 from ∗9·1 at longer prefixes ∃…∃.** `Stage` does not give it. ∗9·1 at (∃y)(∃z).elementary was not
   examined. `trace_931` uses ∗9·1 at (y).∼φy, a universal matrix.
3. **Does generalized ∗9·11 alone, without generalized ∗9·1, bring back any of the 98?** Not examined.
4. **The repeated process.** A calculus that takes ∗9 again at each stage, with the propositions of the stage
   before as its elementary ones, is not defined here. `Stage` is the first step of it for ∃ only.
5. Landini (2000) and the public Lean project named in `HISTORICAL-READING.md` have not been read by this thread.

## Tried and given up

- *A first `Stage` with any number of ∃ before an elementary matrix.* Its class of prefixes is not ∀…∀∃…∃:
  the instance of ∗9·1 at (∃y)(∃z).elementary has a ∀ after an ∃. The bound of one ∃ keeps it to ∀…∀∃∃.
- *Separating by truth in a structure.* All the calculi prove only valid formulas, and ∗9·21 is valid, so
  no ordinary structure separates them. The prefix does.
- *The count alone for ∗9·31.* It has one ∃, so the count does not exclude it, and `HistX` proves it. The order of the
  prefix is needed (`not_931`).
