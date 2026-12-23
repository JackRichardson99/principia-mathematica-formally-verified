# Architecture decision: ∗9·11 (CL-101)

Status: records the decision Jack Richardson made on 23 December 2026.
AI-drafted, provisional pending independent review by Codex.

## Decision

Generalized ∗9·11 is approved as a **historically motivated reconstruction
convention** for continued experimental mathematical development. It is not
classified as an explicitly printed unrestricted primitive schema. That
distinction must stay visible in every file, PR and report that uses it.

## 1. The historical basis

In the 1910 edition (pp. 134–140, ∗9), the authors state:

- ∗9·11 as a primitive proposition about an elementary function `φx`
  (p. 134 defines the elementary case);
- that ∗9·11 "is only used once", for the analogue of ∗1·2 (p. 136);
- that proving `q⊃p.r⊃p.⊃.q∨r⊃p` for the new propositions "depends upon ∗1·2
  … thus we are compelled to assume the primitive proposition ∗9·11"
  (pp. 136–137);
- that "by merely repeating the proofs … ∗1—∗5 hold when p, q, r are replaced
  by propositions containing any number of apparent variables" (second
  series page image, p. 137, matching the 1925/1963 pagination).

These are readings of the page images in the private research folder; the
images are not redistributed.

## 2. The reconstruction convention

`GTrace` (#148) adds one rule, `g911`, to `XTrace`: for any body `W` of
type `ind` whose existential is well formed, and two names `a ≠ b` of type
`ind`, from `W(a) ∨ W(b)` infer `(∃x) W(x)`. No Lean axiom is introduced; it
is an inference rule of a separate inductive calculus.

The printed text restricts ∗9·11 to an elementary `φ`. The convention drops
that restriction. The authors' repetition claim is the motivation, not a
derivation of the convention.

## 3. Relations between the calculi

| Calculus | Role | Defined in |
|---|---|---|
| `Trace` | historical baseline | SectionB |
| `TraceS` | restricted, sound for `evalF` | SupportedSoundness |
| `XTrace` | independent scope-extension comparison | ExtendedScope |
| `XTraceS` | restricted, sound for `evalF` | ExtendedScope |
| `GTrace` | provisional working experimental calculus | Generalized911 |
| `GTraceS` | sound for `evalF` within its verified fragment | Generalized911Soundness |
| `XCTrace` | `XTrace` plus contraction | Conservativity911 |
| `GTraceP` | `g911` only at plain bodies | Conservativity911 |

Proved inclusions (Conservativity911, axiom-free): `Trace ⊆ XTrace ⊆ GTrace`,
`TraceS ⊆ Trace`, `TraceS ⊆ XTraceS ⊆ XTrace`, `XTraceS ⊆ GTraceS ⊆ GTrace`.
`gtrace_iff_xc`: `GTrace` and `XCTrace` derive the same formulas.
`plain_conservative`: `GTraceP` adds nothing over `XTrace`.

## 4. The role of generalized contraction

`gtrace_iff_xc` shows that generalized ∗9·11 is exactly as strong as
adding contraction `(∃x)W ∨ (∃x)W ⊢ (∃x)W` at admissible existentials. That
matches the text's account that ∗9·11 is needed only for the analogue of ∗1·2.

## 5. Historical evidence and its limits

- The text supports the elementary schema and the repetition claim.
- It does not print the unrestricted schema.
- It does not say how the repetition is to be carried out formally, or at
  which orders.
- The project does not claim that the authors formulated a modern calculus.

## 6. The open conservativity question

It is **not** known whether `GTrace` derives anything that `XTrace` does not.
`plain_conservative` settles only the plain fragment. No claim of
conservativity over `XTrace` is made. CL-103 investigates this.

## 7. Limits of semantic soundness

- Relative to `evalF`: `Trace` is unsound (`trace_unsound`). `TraceS`,
  `XTraceS` and `GTraceS` are sound. Unrestricted `GTrace` is not claimed sound
  for `evalF`, and `GTraceS` soundness is not attributed to it.
- Relative to the typed interpretation of CL-102: `Trace`, `XTrace` and
  `GTrace` are all sound over any inhabited domain (`tsound`, `txsound`,
  `tgsound`). That is a statement about a different interpretation and is
  reported as such.

## Policy

1. `Trace` stays as the historical baseline and is not modified.
2. `XTrace` stays as the independent scope-extension comparison.
3. `GTrace` is the provisional working calculus for new development.
4. Semantic claims use `GTraceS` within its verified fragment, or name the
   typed interpretation explicitly.
5. #148 and #149 stay draft and unmerged pending Codex's audit.
