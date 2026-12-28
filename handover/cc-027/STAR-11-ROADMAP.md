# ∗11: inventory and route (CC-017, CC-019)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Row by row: `STAR-11-LEDGER.csv`. Source: the Project Gutenberg transcription
(no. 78050) of the 1910 edition. **No page image of ∗11 was inspected.**

## Extent

∗11 is pp. 157–167; ∗12 begins on p. 168. It has 61 numbered entries:

- 6 definitions, ∗11·01 to ∗11·06;
- 1 primitive proposition, ∗11·07;
- 3 rules stated in words, ∗11·11, ∗11·13 and ∗11·311;
- 51 propositions in symbols.

The summary on pp. 157–158 repeats some of them; repetitions are not counted.

## What makes ∗11 different from ∗10

| Feature | Entries | Treatment |
|---|---|---|
| Two like quantifiers | nearly all | nested binders; ∗11·01·03 are definitions |
| Three variables | ·21 ·24 ·27 | any number of like quantifiers |
| Change of order | ·2 ·21 ·23 ·24 ·6 | derived, for every permutation |
| Mixed quantifiers | ·26 ·51 ·61 | derived; the converses of ·26 and ·61 refuted |
| Two witnesses | ·36 ·54 ·55 | two names, which may be equal |
| Coincident witnesses | ·57 ·58 ·59 | the same name twice; needs ∗1·2 |
| Freshness | ·11 | two distinct names, in neither matrix |
| Same types required | ·13 ·14 ·31 ·311 | fixed by the types of the binders |
| Existence hypothesis | ·71 | refuted without it |
| Function quantification | **none** | no entry of ∗11 binds a function |

∗10 entries cited most: ·21, ·22, ·27, ·271, ·28, ·281, ·35, ·252, ·253. All
were available from CC-008.

**∗11·07 is not needed.** PM postulates that "whatever x, whatever y" may be
reversed. In M2 a theorem φ(z, w) can be generalized on z or on w first, so
∗11·2 follows without a new rule.

## Result

All 51 propositions and the 3 rules are derived. No primitive was added.

| Calculus | Extent |
|---|---|
| `Trace` | ∗11·1 and ∗11·36 at quantifier-free matrices. The others were not attempted in `Trace` itself, except as consequences of its rules; nothing is claimed about them. |
| `XTrace` | 39 propositions and the 3 rules at every admissible matrix; the other 12 at quantifier-free matrices |
| `GTrace` | everything, at every admissible matrix |
| `TTrace` | everything, through the embedding; the term primitive is never used |

The 12 are ·31 ·33 ·341 ·391 ·41 ·47 ·56 ·57 ·58 ·59 ·7 ·71. Each uses a
hypothesis twice. Each is stated once for any calculus, given ∗1·2 at one named
formula; whoever proves ∗1·2 there in `XTrace` gets the entry at once.

**Routes.** 36 entries follow the printed demonstration, 7 follow it with a
stated change, 10 use another route, and ∗11·31 has both. The ledger names the
change in each case. An alternative route is not a reconstruction of PM's proof.

**Obstruction.** One only: ∗1·2 in `XTrace` at a quantified matrix. It is now
proved at every ∀…∀∃…∃ formula over a quantifier-free matrix
(`Multi.con_pi2`). The first open form is ∃x∀y.

## Multiple quantifiers (CC-018)

| Subject | Result |
|---|---|
| Lifting and simultaneous substitution | `Multi.open_all`, `at_pre`; `S11.all_ren` |
| Renaming under nested quantifiers | `S11.allsRen`, `S11.exsRen`: any map of n variables into m |
| Reordering like quantifiers | `allsPerm`, `exsPerm`: any permutation, any number |
| Replacement below several binders | `Multi.congPre` for every prefix; `S11.cong2` for each pair of quantifiers |
| Distinct and coincident witnesses | (x, y).φ(x, y) ⊃ (x).φ(x, x) and (∃x).φ(x, x) ⊃ (∃x, y).φ(x, y), as cases of the renaming theorems |
| Mixed quantifiers, sufficient condition | matrix φx ∨ ψy: `MControls.mixed_or` gives (y)(∃x) ⊃ (∃x)(y) |

All of these are derivations in `XTrace`.

**Refuted**, each by a model with two individuals, so none is a theorem of
`GTrace`:

- (y)(∃x).φ ⊃ (∃x)(y).φ;
- the converses of ∗11·42, ∗11·421 and ∗11·61;
- (∃x, y).φ(x, y) ⊃ (∃x).φ(x, x);
- (x).φ(x, x) ⊃ (x, y).φ(x, y);
- one half of ∗11·71 without its hypothesis.

## Next

1. Page images of pp. 157–167, to replace the transcription as evidence.
2. ∗1·2 in `XTrace` at ∃x∀y, or a proof that it is not derivable.
3. ∗13 needs ∗12·1 from ∗13·101 on; see `STAR-12-READINESS.md`.
