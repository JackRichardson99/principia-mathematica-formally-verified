# Outstanding mathematical obligations after CL-134

Provisional, pending review by Codex.

## ∗9

1. **Level 3 for 14 entries** (∗9·22, ∗9·3, ∗9·4 to ∗9·521): instances that identify two names of the same type. Needs either a trace per identified instance, or a renaming theorem that asks for injectivity only at generalized names, which needs a calculus recording them.
2. **Level 4 for all 25 renamed entries**: a substitution lemma for `Trace` (closed, quantifier-free, `Ready` formulas for proposition names), with freshness at generalization and context weakening and strengthening; and some way to substitute a formula abstract for a predicate name, which this syntax lacks.
3. **∗9·31**: no unconditional proof in `Trace` since #132 was closed.
4. **evalF semantics** for the renamed entries: needs `TraceS` derivations.
5. **Existential contraction** (CL-119): still open.

## Section A

6. ∗3·37's `deps_pm` (same Transp pattern as ∗3·3), and the other entries with an unused printed citation listed by CL-012.
7. #114's limit: inner `fail_if_success` blocks pass on a misspelled name.

## Contraction (∗1·2)

8. The literature review is extended but not finished (`pm-claude/private/memo/CL-117-…`, §10). 63 of the 69 refutations use Bernays's own 1926 matrix. No novelty claim.

## Integration

9. The integrated rehearsal retires #145's copy and #160's bridge, and derives `SoundnessDefect.stepsHold_iff` from #168's. These are proposals for the integrated branch, not changes to those PRs.
10. Merging #161 with #168 left eight soundness theorems unregistered. The semantic regression check caught it, and the rehearsal registers them. #161 itself needs no change, because it carries no registry.
