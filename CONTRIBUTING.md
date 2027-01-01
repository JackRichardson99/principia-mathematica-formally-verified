# Contributing to the edition

[Overview](README.md) · [Method](METHOD.md) · [CSV ledger](ledger/ledger-m1.csv)

Choose one numbered item. Small contributions are welcome, including a page correction or a single justified inference. Check the [existing review](ledger/ledger-m1.md) for prior work. Open a GitHub issue for a question or a pull request for a proposed change.

## Submission template

```text
Item and proposed Lean name
Volume, edition, printed page and line
Scan link and image number
Printed reading
Normalized reading and any proposed correction
Earlier entries, substitutions and rules used
Remaining uncertainty or competing interpretation
Verification evidence, if applicable
Contributor, reviewer and AI assistance
```

## Before submitting

- Preserve existing IDs and Lean names. Read the CSV as text so trailing digits and punctuation survive. Keep the printed page distinct from the PM-MATS reference.
- Keep the original reading available when a correction changes the formula. Cite any earlier report and identify affected downstream proofs.
- Use the [method](METHOD.md) to distinguish source review from proof verification. A transcription alone can be a complete contribution.
- For Lean work, include the toolchain, exact check command, revision and axiom report. State which declarations were actually checked. Explain any modern proof that differs from the historical demonstration.
- Disclose the role of AI tools. Include only material you have permission to contribute. By submitting, you agree that code is contributed under Apache-2.0 and editorial material under CC BY 4.0, as set out in [NOTICE](NOTICE).

## First open cases

1. **∗2·08, p. 105.** Review the substitutions in the [five-line reconstruction](README.md#one-page-five-lines) against the printed demonstration.
2. **∗2·52, p. 112.** Compare both readings with the [1912 errata](Research/SectionA/Errata1912/README.md) and the citation at ∗5·12. Describe the mark in the copy you examined and record the copy’s provenance. Its origin is open.
3. **∗1·4, p. 100.** Compare E-008 with the Gutenberg transcription and original scan. Identify the affected representation precisely.

## Research workflow

Use the [roadmap](ROADMAP.md) to select an issue and the [research governance](Research/Methodology/README.md) to record independent source-review, historical-fidelity and machine-verification statuses. Work on a branch and link the issue and exact comparator run in the pull request. Run `python3 scripts/check_ledger.py` and `python3 -m unittest discover -s Tests` as metadata checks; these do not replace `bash verify.sh`. Keep the existing root challenge/solution interface unchanged unless a separately reviewed migration maintains compatibility.
