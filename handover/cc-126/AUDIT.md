# Audit of the sixteen "exact" routes of PR #189 (CC-127, CC-128)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex and Jack.
Draft only, stacked on PR #189 at `63ee72f`. The classes are defined in `CLASSIFICATION.md`; they
are judgements, made by the author of the proofs, and Lean does not check them. The records in
`cc-116` and `cc-120` are unchanged. No existing Lean file is changed.

## 1. Result

| Class | Number | Routes |
|---|---|---|
| EXACT | 4 | ∗20·41 ·51 ·52; ∗21·41 |
| EXACT-ANALOGUE | 5 | ∗20·56 ·701 ·702; ∗21·56 ·701 |
| RECONSTRUCTED | 7 | ∗20·633 ·703; ∗21·633 ·702 ·703 ·704 ·705 |
| PARTIAL, ALTERNATIVE, UNRESOLVED | 0 | |

**So "16 exact" in PR #189 said too much.** All sixteen follow the printed route, but only four are
exact in the sense now fixed, and of these ∗20·41 and ∗21·41 rest on references alone. The nine
routes that were "in part" are PARTIAL. All 25 are in `ROUTE-CLASSES.csv`.

The 102 routes called "exact" in `cc-120` (38 in ∗14, 34 in ∗20, 30 in ∗21) have **not** been
audited, and keep that word in its old meaning.

## 2. Every reclassification

| No. | #189 | Now | Why |
|---|---|---|---|
| ∗20·41, ∗21·41 | exact | EXACT | the two citations; nothing else. ∗20·4, cited, is PARTIAL |
| ∗20·51, ·52 | exact | EXACT | every line now a theorem. ∗14·17 and ∗14·204, cited, use ∗13·16 without saying so |
| ∗20·56, ∗21·56 | exact | EXACT-ANALOGUE | ∗14·21, for individuals, is cited for a class or relation. ∗20·55, cited, is PARTIAL |
| ∗20·701, ·702, ∗21·701 | exact | EXACT-ANALOGUE | "as in ∗20·112". The second variable forces ∗11·2 |
| ∗20·633, ∗21·633 | exact | RECONSTRUCTED | printed in words; the formula is ours |
| ∗20·703 | exact | RECONSTRUCTED | line (2) and one citation are emended |
| ∗21·702 | exact | RECONSTRUCTED | the statement is emended |
| ∗21·703, ·704, ·705 | exact | RECONSTRUCTED | "as in ∗20·703", so with its emendations. Their statements are as printed |
| ∗20·4 ·55 ·57 ·58 ·59; ∗21·4 ·55 ·57 ·58 | in part | PARTIAL | a proposition or a change of scope is used and not cited |

## 3. Line by line

`CONCORDANCE.csv` has 45 steps: what is printed, its citation, the Lean theorem, and whether the line
is as printed, supplied where PM have only a bracket, or emended. Some lines were steps inside a proof
in PR #189. `Star20Audited.lean` states them as theorems:

| Demonstration | Now stated separately |
|---|---|
| ∗20·51 | the line got by ∗10·11 (`p20_51b`) |
| ∗20·52 | line (1) (`p20_52a`) |
| ∗20·56, ∗21·56 | ∗14·21 for a class or relation (`p14_21_class`) |
| ∗20·701, ·702 | "(1).∗20·111.⊃⊢.Prop" (`p20_701b`, `p20_702b`) |
| ∗20·703 | the line after (1) and line (2), with "≡_{φ,ψ}" (`p20_703_1b`, `p20_703_2`) |

**Correction.** `cc-116/ROUTES.md` §4 took φ and ψ in the line after (1) as free, and called that a
reconstruction. It was not needed. The line cites ∗11·11·3, which is what binds them, and
`p20_703_1b` has it so. Lean still writes χ!x ≡ φ!x, the order of ∗20·01, where PM print φ!x ≡ χ!x.

## 4. Editorial corrections (CC-128)

All are in `EMENDATIONS.csv`, with printed text, ground, reader of the page, and what they are
carried to.

| | Place | Printed | Read as | Carried to |
|---|---|---|---|---|
| E1 | ∗14·111, last line | φx .≡ₓ. x = c | x = b | ∗14·112 |
| E2 | ∗21·111, statement | g{φ!(x, y)} | g{φ!(x̂, ŷ)} | ∗21·112 ·19 ·191 ·7 ·71; ∗21·701 ·702 |
| E3 | ∗21·702, statement | g!(R, x) | g!(x, R) | nothing |
| E4 | ∗20·703, line (2) | g!{φ!ẑ, ψ!ẑ} | g!{ẑ(φ!z), ẑ(ψ!z)} | ∗21·703 ·704 ·705 |
| E5 | ∗20·703, for line (3) | ∗10·281 | ∗10·28 | ∗21·703 ·704 ·705 |
| E6 | ∗20·633, ∗21·633 | in words | a formula | |

E5 is new. The page has 281. Line (2) is an implication under "(∃g)", which is ∗10·28; ∗10·281 is for
equivalences. PR #189 used ∗10·28 there and did not say so.

∗14·131, ∗14·15 and ∗20·03 are not in the list. There the transcription was wrong and PM right.
The page readings are those of draft PRs #187 and #191. They were not made here.

## 5. For review

1. Is a misprint enough to deny "exact" (∗20·703), or should there be a separate mark for it?
2. Is T3 of `CLASSIFICATION.md` §3 too generous? Without it ∗20·51 and the ∗20·701 group would be PARTIAL.
   Is T4, added for ∗22 and used by none of these 25, right?
3. ∗20·56 cites ∗14·21 for a class before p. 206 gives leave to quote analogues by the old number.
   Is that EXACT-ANALOGUE or PARTIAL?
4. Is E5 rightly called a slip? PM might have meant ∗10·28·281 together.
