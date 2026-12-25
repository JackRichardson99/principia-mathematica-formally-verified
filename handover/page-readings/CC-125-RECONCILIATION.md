# CC-125: evidence for the readings, reconciled

25 December 2026 · Claude (AI-assisted). Later than `SEVEN-READINGS.md` (PR #187), which is unchanged.

## 1. Who has read what

"Codex" means Codex's historical review, as reported by Jack on 25 December 2026. The review itself is not in the
repository, and the copy Codex read is not named there. "Claude" means the Wikimedia Commons scan of the 1910
edition (University of Michigan copy). A confirmation is of what is **printed**, not of any reconstruction.

| No. | Page | Printed (diplomatic) | Claude | Codex | Standing |
|---|---|---|---|---|---|
| ∗14·111 | 184 | last line: φx .≡ₓ. x = c : ψx .≡ₓ. x = c | read | **obscured in Codex's copy** | **one reader, one copy** |
| ∗14·131 | 187 | ∗13·16 | read | confirmed | two readers |
| ∗14·15 | 188 | line (1): x = b | read | confirmed | two readers |
| ∗14·32 | 194 | .≡ : | read | confirmed | two readers |
| ∗20·03 | 198, 199 | ẑ(φ!z) | read | confirmed | two readers |
| ∗21·111 | 213 | g{φ!(x, y)}, no circumflexes | read | confirmed | two readers |
| ∗21·702 | 216 | f(x, R) .≡. g!(R, x) | read | confirmed | two readers |
| ∗20·703, line (2) | 208 | g!{φ!ẑ, ψ!ẑ} | read | confirmed | two readers |

Read by Claude only: ∗20·111 (p. 200), ∗20·702 (p. 208), and the line before ∗20·703 (2). Jack's report names
∗20·703 without naming a line.

Two readers does not mean two copies. Until Codex's copy is identified, whether it is independent of the Commons
scan is unknown.

## 2. ∗14·111: search for another first-edition facsimile

**None was found that could be opened.** The reading "x = c" stays provisional.

| Source | Result |
|---|---|
| Wikimedia Commons, leaf 206 | clear at 1920 pixels' width: both conditions have c. This is the scan already used |
| Internet Archive | no first-edition Volume I found. `dli.ernet.247278`, dated 1910 there, is the second edition; so are `principia-mathematica_202509`, `_202307` and `_l2o7Ic0GMLeSLqcPnq`. `cu31924001575244`, also dated 1910, is Volume III |
| HathiTrust, record 000168955 | a search result describes a full-view 1910 Volume I from Michigan. The site showed a bot check, which was not attempted. It may be the copy on Commons |
| University of Michigan, `aat3201.0001.001` | bot check, not attempted; probably the copy on Commons |
| Google Books | no 1910 or 1911 copy in its search |

Project Gutenberg no. 78050 also has c in both places. It was made from HathiTrust images, so it is not known to rest on
a different copy, and it is a transcription, not a facsimile.

### A collateral witness: the second edition

Vol. I, 2nd ed., p. 176, last line of the demonstration:

    [∗11·55] ≡ :. (∃b, c) : φx .≡ₓ. x = c : ψx .≡ₓ. x = b : f(b, c) :: ⊃ ⊢ . Prop

Read on two scans, `principia-mathematica_202509` (leaf 227, 2298 pixels wide, clear) and `dli.ernet.247278` (leaf 222).

| Edition | condition on φ | condition on ψ | wanted by the statement |
|---|---|---|---|
| 1910, p. 184 (Commons) | c | c | b, c |
| second, p. 176 | c | **b** | b, c |

The second edition still has c after φ, and has b after ψ, where 1910 has c. So the line is wrong there too, in
another way. *Inference, not evidence of the 1910 page:* this is what one would expect if the 1910 line had c twice
and a correction was put in the wrong place. It is no substitute for a second 1910 copy.

The reconstruction, x = b after φ and x = c after ψ, is unaffected: the statement and the line before require it.

## 3. What would close it

p. 184 of any first-edition Volume I other than the Michigan copy, last line of the demonstration of ∗14·111.

## 4. Further places read for CC-127 and CC-128

Read by Claude only, on the Commons scan, at 1280 pixels' width; the citations of ∗20·703 also at 1920. In every place
below the page agrees with the Project Gutenberg transcription. Agreement is with the print; it does not say that a
citation suffices for its step.

| Page (leaf) | Place | Printed |
|---|---|---|
| 204 (226) | ∗20·41 | [∗20·4·151] |
| 204 | ∗20·51, Dem. | ∗20·5·3; [∗10·11]; [∗14·17] |
| 204 | ∗20·52, Dem. | ∗20·51.∗10·11·281; (1).∗14·204 |
| 205 (227) | ∗20·56 | [∗20·55.∗14·21] |
| 207 (229) | ∗20·633 | wording as transcribed |
| 208 (230) | ∗20·701 | statement; [The proof proceeds as in ∗20·112, using ∗12·11 instead of ∗12·1.] |
| 208 | ∗20·702 | statement; [Proof as in ∗20·701.] |
| 208 | ∗20·703, Dem. | ∗10·311 at the start; (1).∗11·11·3·341; [∗20·1.∗10·35]; (2).∗10·11·**281** before line (3); (3).∗12·11 |
| 215 (237) | ∗21·41 | [∗21·4·151] |
| 215 | ∗21·56 | [∗21·55.∗14·21] |
| 216 (238) | ∗21·633 | [Proof as in ∗20·633] |
| 216 | ∗21·701 | f(R, x) .≡. g!(R, x); [Proof as in ∗20·701] |
| 216 | ∗21·703, ·704, ·705 | f and g! have the same order: (R, S), (R, α), (α, R); [Proof as in ∗20·703] for all three |

No Lean file is changed.
