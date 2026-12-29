# Handover

**What this is.** An independent review of the *Principia Mathematica* formalization, assignments DU-001 to DU-030, by Claude Duet, 29 December 2026.
Start with `Final/EXECUTIVE-SUMMARY.md`, then `Final/CODEX-REVIEW-QUEUE.md`.

## Where things are

| Folder | Content |
|---|---|
| Final | summary, findings, queue, checksums |
| Historical | sources, errata, omissions, verification requests |
| Fidelity | blind audit, disagreements, standard, inherited fidelity, comparison with McGinnis |
| Foundations | calculi, soundness, reducibility; `lean/` has the probes and the two full scans |
| Literature, Philosophy | bibliography, prior art, novelty; analysis, referee report |
| tools | scripts; each says how to run it |

## Commits

Main `18a14c9`. #184 `838ead7`, #185 `5f04b2a`, #205 `2fe3d28`, #206 `99a9534`, #208 `63a1415`, #209 `d601224`, #210 `21f1a18`, #219 `02d57f8`, #220 `98b96c2`,
#222 `f4e998f`, #223 `1e150e1`, #224 `b333df3`, #225 `cfd0e02`, #226 `6c63e1f`, #227 `2262c5c`.
Branches made by this review: `duet/independent-review` (this package; its first commit `f041b16` holds the audit
sample and the blind answers as they were frozen) and `duet/lean-probes`
(`f34fa22`). Pushed at Jack's word. No pull request, no merge, no change to any other
branch, nothing posted outside the repository.

## Reproduce

```
python3 -I tools/draw_sample.py CHECKOUT_466cb65 # the audit sample, drawn before any class was read
python3 -I tools/inherit.py CLONE                 # 114 and 137 of 193, morning heads
python3 -I tools/inherit_new_heads.py CLONE       # the same, afternoon heads
python3 -I tools/star13_14_models.py              # the 276 structures of DU-023 and DU-024
python3 -I tools/idle_check.py 9                  # two facts behind the paper argument for Trace = XTrace
python3 -I tools/alt_delete.py 11
python3 -I tools/mcginnis_compare.py CLONE MCGINNIS_CLONE
cd Final && sha256sum -c SHA256SUMS
```
CLONE needs the pull request heads.
The eight Lean files of the proof that Trace = XTrace are another session's work and are NOT on this branch. Jack has them as `Trace-XTrace-2026-12-29.zip`.
To repeat the check: with Lean 4.35.0 on the PATH, copy `trace-xtrace/lean/Trace*.lean` into `Research/M2` of a checkout of `6c63e1f`, then
`python3 -I Foundations/lean/trace-xtrace-check/mk.py CHECKOUT OUT 900 Research.M2.TraceWhole` (about two and a half minutes) and `LEAN_PATH=OUT lean TraceXTraceCheck.lean`. This one was built on
Claude's cloud computer, not in GitHub Actions. Lean: GitHub Actions runs 52594399308 (full rebuild and GTrace) and 52597414452 (∗13·192).

## Pages

First edition, Michigan copy on Wikimedia Commons: image = page + 22. Second edition in reprint, Internet Archive: image = page + 51. Errata of 1912: volume II, p. viii.

## Next steps, in order

1. Obtain Landini 2000. Then revise `Literature/NOVELTY-ASSESSMENT.md` and DU-017.
2. Read l-pommeret's source.
3. Decide items 1 to 3 of the queue.
4. XTrace: a bound on the use of (∃x)(y) formulas, or a separating formula.
5. Pages 95–102, 104–131, 117 and 126 of volume I: rows HV-20 to HV-24 of the verification requests are still open.

## Cautions

- "INDEPENDENTLY-CHECKED" means that I repeated the work by another route. It does not mean checked by a human.
- Statements about sources marked ABSTRACT ONLY or NOT READ in the bibliography are second hand.
