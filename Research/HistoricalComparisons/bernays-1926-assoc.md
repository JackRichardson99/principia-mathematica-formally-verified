# Bernays 1926: ∗1·5 (Assoc) is redundant

A side project to the historical review: a checked Lean proof of a known result about
PM's primitive propositions. It changes nothing in the comparator modules or the ledger.

## The result

In 1926 Paul Bernays showed that the associative principle ∗1·5,
p ∨ (q ∨ r) ⊃ q ∨ (p ∨ r), follows from the other primitive propositions of ∗1:
∗1·2 Taut, ∗1·3 Add, ∗1·4 Perm and ∗1·6 Sum, with detachment (∗1·11) and substitution.
Whitehead and Russell list five primitive propositions for the elementary fragment;
four are enough.

## What the Lean file shows

[BernaysAssoc.lean](BernaysAssoc.lean) imports [Calculus.lean](../../Calculus.lean) and
reuses its `Formula`, `imp` and `Derives`.

- `DerivesR` is `Derives` with the `assoc` constructor removed. Because it has no rule for
  ∗1·5, any proof of `DerivesR φ` is a derivation that never cites Assoc.
- `DerivesR.assoc` derives ∗1·5 in `DerivesR`, following Bernays's nineteen lines. The
  syllogism steps he leaves implicit are the instance of Sum that PM numbers ∗2·05
  (`DerivesR.syll`).
- `derivesR_iff` proves that `DerivesR` and `Derives` derive exactly the same formulas,
  so dropping ∗1·5 loses no theorem of the elementary fragment.

This is a deep-embedding result about the object-language calculus, not a proof in Lean's
own logic.

## Verification

Built on Dec 18, 2026 with the then-pinned toolchain `leanprover/lean4:v4.35.0-rc2`, and rebuilt with the stable `v4.35.0` when the pin moved:

    lake build Calculus
    lake env lean Research/HistoricalComparisons/BernaysAssoc.lean

The build reported no errors or warnings, and all five `#print axioms` lines
(`DerivesR.syll`, `DerivesR.assoc`, `DerivesR.toDerives`, `Derives.toDerivesR`,
`derivesR_iff`) report that they do not depend on any axioms. The file is not part of the
default `lake build` targets or `verify.sh`. A separate step in the Comparator workflow
builds it and fails unless all five results report no axioms.

## Sources

- P. Bernays, "Axiomatische Untersuchung des Aussagen-Kalküls der 'Principia
  Mathematica'", *Mathematische Zeitschrift* 25 (1926), 305–320, §2.
  [EuDML](https://eudml.org/doc/167883)
- English translation by Richard Zach, in *Universal Logic: An Anthology* (2012),
  pp. 43–58. [PhilArchive](https://philarchive.org/archive/BERAIO-6)
