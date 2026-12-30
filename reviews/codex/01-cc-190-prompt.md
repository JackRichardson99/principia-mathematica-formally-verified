You are reviewing the CC-171 to CC-190 package of a Lean 4 project on Principia Mathematica (PM). Your review goes to Jack, the project's owner. It is a review, not an approval on Jack's behalf.

Limits: read only. Do not change files, push, comment on GitHub, merge, or publish anywhere, including the Principia platform. Work from the files; say plainly what you did not open or run.

Repository: this directory. The package is handover/cc-190/CC-190-REVIEW-PACKAGE.md at commit e253e0e18dd21190b3e6da3855c6043f5c392391, which is checked out here (draft PR 227). Its section 3 lists the commit of each other pull request. Those commits are fetched; read their files with `git show <commit>:<path>`.

Background. The project's fidelity standard gives every route a local class: EXACT, EXACT-ANALOGUE, RECONSTRUCTED, PARTIAL or UNRESOLVED. Historical fidelity is kept apart from derivability in Lean. You start without the earlier conversations, so the latest ruling matters here. It is the one that section 4.6 of the standard sets out, with its five conditions.

[The text of the message is left out.]

Please answer:

A. Does the package carry out that ruling correctly, with each of the five conditions shown for each of the five ∗23 routes? The rule is now T5 in the standard, version 2.3, section 4.6 (PR 222, commit f4e998f). Does its wording match the ruling, without widening it?
  The ruling names pp. 161 and 226. We also applied it to ∗21·13 and ∗21·14 through p. 212, by our own reading. It changes no class. Do you confirm that application?

B. Four points were settled provisionally by the coordinating Claude, not by Jack. The numbers are those of section 7 of the package. Do you agree with each? Give reasons.
  2. ∗14·111 keeps our emendation E1, recorded as departing from PM's own correction.
  3. A correction made by PM themselves does not by itself lower a class (STANDARD.md section 4.7, PR 222). Check the rule and also its result: ∗23·81 went from RECONSTRUCTED to EXACT-ANALOGUE.
  4. ∗23·84 and ∗23·85 stay RECONSTRUCTED.
  5. The record of ∗23·45 notes that only ⊃ is printed.
  Also: the records work found that ∗23·74 needs the converse of ∗23·45, as ∗25·47 does, and made ∗23·74 PARTIAL (PR 223, commit 1e150e1). Do you agree?

C. Your view on three open points:
  6. ∗20·81 against ∗20·631 (AUDIT.md section 9, question 4, of PR 216).
  7. The corrected text of PR 184, and whether PR 185 should take the same words in its three places.
  9. Whether `Own` renders PM p. 135 rightly, in the functions it allows at a repetition.

D. Item 8: is the work through ∗25 sound enough to begin ∗30? If so, on what conditions? If not, what must come first?

E. Section 7, items 14 and 15, which are new: the literature still unread, and the two points of credit and comparison (Laan 1994, Def. 8.2; B. Linsky 1990-91, p. 137). Is anything missing or overstated, and does either affect a claim in the package?

F. Any other error, overclaim or gap you find, most serious first.

For each answer give a verdict, your reasons, and the file and commit you relied on. Mark what you verified yourself and what you take from the package.
