# `Prac` as the provisional working reconstruction of ∗9 (CC-177)

28 December 2026, revised 29 December after Codex's review of the CC-190 package · Claude (AI-assisted) · provisional.

**The decision.** Codex reviewed the CC-170 handover, and Jack passed on its directions on 28 December 2026. Item 7: adopt `Prac` as the
provisional working reconstruction of ∗9, preserve `Hist`, `LeftC`, `RightC` and `Own`, and make no claim that the historical interpretation has been uniquely established.

## 1. What it means

- Where a later record needs one calculus for ∗9, and says no more, it means `Prac` (`Research/M2/Practice.lean`).
- "Provisional working reconstruction" is the whole claim. It says which calculus we work with, not which one Whitehead and Russell had.
- A result about one calculus is not to be quoted for another. Every claim of derivability names its calculus.
- `Trace` stays the broad comparison calculus, unchanged. Existing proofs in `Trace`, `XTrace` or `GTrace` are not thereby proofs in `Prac`.
- No definition, theorem, trusted primitive or check changes with the decision.

## 2. The calculi that are kept, and what each is for

| Calculus | ∗9·1 at | Kept as | Where |
|---|---|---|---|
| **`Prac`** | functions with their variable in the scope of no quantifier, up to the definitions | **the provisional working reconstruction** | PR #212 |
| `Hist` | elementary functions, definitions as printed | the elementary-restriction reconstruction: the wording of p. 134 | PR #196 |
| `LeftC` | elementary functions, line (3) of ∗9·21, and one form for ∗9·3 | a smaller calculus that gives the four propositions; the first stage of `Own` | PR #217 |
| `RightC` | the same with the variables exchanged | the other one; with `LeftC` it shows that there is no least | PR #217 |
| `Own n` | the functions of `LeftC` with quantified parts of at most n variables | **an experiment, for comparison only**: one way to make the count of p. 135 formal, not an established rendering of it (§6) | PR #217 |

`HistX`, `Stage`, `Line3`, `Count`, `Depth`, `Rep` and the others also stay, as instruments of comparison.

## 3. For and against `Prac`, on the text

**For.** It allows what the printed demonstrations do in the three places where they go beyond p. 134: line (3) of ∗9·21 and of ∗9·22 (p. 139), and line
(5) of ∗9·3 (p. 140). It proves all entries of ∗9 and ∗10 in our table.

**Against, or not settled.**
- P. 134 says that the propositions and functions of ∗9 are elementary. `Prac` departs from the wording; `Hist` keeps it.
- The text states no rule like `Apt`. The rule is ours, read off from three places.
- It is not the least calculus that gives the four propositions, and there is none (`none_least_all`).
- It proves 7 of 52 entries of ∗11. ∗11 needs the process repeated, which `Prac` does not model. `Own` is an experimental model of it (§6).
- `Prac` lacks (p ∨ q) ⊃ (p ∨ q) for some quantified p and q (`ap_not_enough`, in `STRENGTH-LIMITS.md`). This is a limit of its range, not an objection within ∗9, whose
  letters are elementary.

## 4. Wording that this replaces

- The header of `Research/M2/Practice.lean` calls `Prac` "**The historical practice calculus**". The next sentence there says that it is one reconstruction. Read the heading as a
  name from the assignment, not as a claim. The file belongs to the checkpoint #212 and is not edited.
- PR #212, #217 and their reports leave open whether `Prac` is the best reading. It is still open. What is decided is the working choice.

## 5. What would reopen it

A passage in PM that states to what functions ∗9·1 applies. A use of ∗9·1 in ∗9 or ∗10 that `Apt` excludes. A witness of the first edition that reads otherwise at pp. 134, 139 or 140.

## 6. `Own` is an experiment (Codex, 29 December 2026)

Codex does not endorse `Own` as an established rendering of the functions that PM permit at a repetition. We agree. It is kept for comparison. Its choices go beyond the text:

- `TF n` bounds each quantified part by n on its own. Together the parts of one function can have more than n apparent variables.
- `Fn n` adds two particular forms with ∃, with conditions on where the variables occur. PM state no such list.
- ∗9·11 is allowed on another condition, at most n apparent variables in the whole function (`qc u ≤ n`).
- `Own 0` is `LeftC`, and `LeftC` does not reproduce the printed line (5) of ∗9·3.
- Pp. 141 and 142 let other propositions be replaced at the same time, by repeating the proofs. In `Own` some such replacements in three letters need a further stage (`own_three`). That shows a
  limit of `Own`. It does not show that PM require the further stage.

**Two numbers to keep apart.** P. 135 says how many applications *suffice*: ten for ten apparent variables. `own_exact` and `own_three` say how many are *needed*, and only in `Own`. PM make no claim of the second kind.

**Wording this replaces**, in the checkpoint PR #217, which is not edited. `LEAST-AND-LETTERS.md` §1 says that p. 135 "can be made into a calculus, and its count comes out exactly": read this of `Own` alone.
Its §3 says that the text does not discuss the replacement of all letters at once. **That is wrong**: the remark after ∗9·63 does. What the text does not give is the number of applications.
The comment "∗9 applied n+1 times, by the measure of p. 135" at `Own` in `LetterMeasure.lean` names the intention, not an established reading.
