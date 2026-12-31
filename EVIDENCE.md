# Volume I evidence register

[Integration 6e09e76](https://github.com/JackRichardson99/principia-mathematica-formally-verified/commit/6e09e76764ee7e3939bcc9a2c50367e78a5dee93) incorporates the work through ∗37. Use the [pull request disposition table](handover/PULL-REQUESTS.csv) before reopening an older branch. In particular, #245 and #246 are represented in the integration. The pre-integration status in #247 is superseded.

| Question | Evidence to reuse | Remaining check |
| --- | --- | --- |
| Which entries have proofs? | [Section A ledger](ledger/ledger-m1.csv) records 189 theorem entries among 206 numbered items. | Review the 67 revised proofs, starting with ∗4·32. Preserve the uncertainty about the mark on p. 112 at ∗2·52. |
| What assumptions support them? | [Foundations review](Research/REVIEW-STATUS.md) and [review package](handover/cc-190/CC-190-REVIEW-PACKAGE.md) | Distinguish the calculi used in ∗9–∗13. Recheck changed definitions and their dependants before reusing earlier tests. |
| How closely do the proofs follow the book? | [Graph](Research/Dependencies/graph/README.md) covers 434 propositions in ∗14 and ∗20–∗25 plus 468 in ∗30–∗37. | Of 902 routes, 322 are exact, 191 exact analogues, 30 reconstructed, 351 partial and 8 unresolved. Review the 214 exact routes with partial dependencies in the expanded graph separately from local discrepancies. |
| What is specific to ∗37? | [Routes](handover/star37/ROUTES.md), [declarations](handover/star37/VERIFIED-DECLARATIONS.csv) and [route table](handover/star37/ROUTE-CLASSES.csv) | Compare pp. 272 and 308 with the ten affected routes. Keep the additional comprehension-by-order result limited to the 66 cases and hypotheses documented in §5. |

## Reproduce the ∗37 inventory

Run from the repository root at the integration revision with Python 3. This counts records only. A Lean replay and independent inspection of the pages are separate checks.

```python
import csv
from collections import Counter
from pathlib import Path

def census(file, key, field):
    with (Path("handover/star37") / file).open(encoding="utf-8", newline="") as source:
        rows = list(csv.DictReader(source))
    assert len({row[key] for row in rows}) == len(rows)
    print(len(rows), Counter(row[field] for row in rows))

census("ROUTE-CLASSES.csv", "number", "local_class")
census("VERIFIED-DECLARATIONS.csv", "declaration", "axioms")
```

The first table has 132 distinct entries (35 exact, 28 exact analogues, 69 partial). The second has 513 distinct declarations including supporting lemmas. The recorded axiom lists are empty for 45, contain `propext` and `Quot.sound` for 97, and include `Classical.choice` as well for 371. Never add these 513 to the proposition count.

## Before repeating an investigation

Match the proposition, edition and page, calculus, source revision and test performed. Reuse an existing result when these agree. Where they differ, record the difference and test the affected dependencies. Preserve independent replication as a distinct review with its own evidence. AI review, formal derivation and historical adjudication have separate records.
