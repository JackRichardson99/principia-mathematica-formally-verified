# DU-014: how the blind audit was done, and how blind it was

Sample: 100 of 434 propositions with a printed demonstration route in ∗14, ∗20–∗25, drawn per chapter in proportion, seed 20261229, by `../tools/draw_sample.py` from the inventories at `466cb65` (no class column read). ∗13 is outside the frame: it has no per-route class table.

Order of work: (1) sample drawn; (2) the 1910 pages 184–195, 199–209, 212–216, 220–228, 231–243 read on the Wikimedia Commons scan (Michigan copy; leaf = page + 22); (3) Lean routes read with class words masked (`../tools/show_routes.py`); (4) classes written and the file hashed (`BLIND-FREEZE.txt`); (5) only then the repository's class tables opened.

**What had already been seen, and so is not blind**
- The brief gave totals for an earlier set of 102 routes: 74 exact, 9 by analogy, 7 reconstructed, 12 partial.
- Commit subjects and the operating message said that five routes of ∗23 are disputed and are now EXACT-ANALOGUE; not which five.
- The standard itself says that ∗22·633, ·64, ·65, ·811, ·87, ·92 "keep EXACT" and that ∗20·13·14, ∗21·13·14 stay PARTIAL. In the sample: **∗22·811 and ∗21·13 are not blind.**
- Comments in `Star24.lean` name uncited steps at ∗24·23, ·24, ·45, ·49, ·493. The page had been read first and the same gaps noted, but that order cannot be proved from a file.
- Inventory columns (printed citations) were available. The citations were checked on the page.

The auditor is the same kind of model as the one that made the original classes. This is independence of session, not of reader. Kappa below measures consistency, not correctness.

Rule applied strictly: a cited proposition that the Lean proof does not use counts as replaced, hence PARTIAL. Where that is the only ground the confidence is "low".
