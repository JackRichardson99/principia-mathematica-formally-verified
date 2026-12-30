# Where types and orders first matter in ∗10 to ∗13 (CC-002)

23 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.

**Evidence.** Page numbers and quotations come from the Project Gutenberg
transcription of the 1910 edition (eBook 78050), read for pp. 143–178. This is
*transcription evidence*: no page image could be opened from this session. The
exceptions are printed pp. 146, 155 and 174, which Codex checked on the
HathiTrust facsimile. Range examined: all of ∗10, ∗11 and ∗12, and ∗13 up to
∗13·11.

## The five boundaries

They are different questions with different answers.

| Question | First place | Page | Evidence |
| --- | --- | --- | --- |
| 1. A numbered proposition that binds a function variable | ∗12·1, `(∃f):φx.≡ₓ.f!x` Pp (∗12·11 for two arguments) | 174 | facsimile (Codex) |
| 2. A statement that needs orders to be read correctly | ∗12·1: `f!x` says that f is predicative | 174 | facsimile (Codex) |
| 3. A demonstration that applies the ∗10 laws to a variable of another type | ∗13·101, which uses ∗10·27 and ∗10·23 with φ as the apparent variable | 177 | transcription |
| 4. A demonstration that uses reducibility | ∗13·101, line (1), from ∗12·1 | 177 | transcription |
| 5. A proposition the individual quantifiers of M2 do not support | ∗12·1 | 174 | Lean, below |

### 1. Bound function variables

No numbered proposition of ∗10 or ∗11 has one. In prose they appear at p. 171,
in examples of second-order functions: `(φ).φ!x`. After ∗12·1 the next is the
definition ∗13·01, `x=y.=:(φ):φ!x.⊃.φ!y` (pp. 176, 177), and then ∗13·1, which
cites ∗10·02 with φ as the variable of `⊃_φ`.

### 2. Orders

∗12 introduces first-order and second-order functions and matrices (pp.
169–173); ∗12·1 is the first numbered proposition whose meaning depends on
them. Two reservations about earlier material:

- ∗10·13's demonstration (p. 146) cites ∗9·61·62·63·131. Those are statements
  about sameness of type for propositions with different numbers of apparent
  variables, so they have order content. ∗10·13 itself is used here only
  through simple types. The order content of ∗9·6 to ∗9·63 stays open.
- PM treats differences of type among first-order propositions as negligible
  in practice "owing to the systematic ambiguity of negation and disjunction"
  (p. 169). M2 has one type `prop`, which builds that in.

### 3. Typical ambiguity

Three things are easily run together:

- **Significance.** ∗10·121 (p. 146) is the first statement in ∗10 about it.
  ∗10·13 has "arguments of the same type"; ∗10·14 is "true whenever it is
  significant, but it is not always significant when its hypothesis is
  significant" (p. 146); ∗10·22 repeats the warning (p. 147); ∗10·221 "can be
  proved in each particular case, though not generally" (p. 147); ∗10·39 and
  ∗10·4 need overlapping ranges (pp. 153–154); so do ∗11·13 and ∗11·14
  (pp. 159–160). None of these needs orders.
- **Ambiguity of ∼ and ∨**, already in ∗9.
- **Ambiguity in the type of the variable.** Every ∗10 proposition may be read
  so: "our primitive propositions are to apply to variables of any order"
  (p. 172). ∗13·101 is the first demonstration found that depends on it.

### 4. Reducibility

∗12·1 states it. Nothing in ∗10 or ∗11 cites it. PM says it is "chiefly needed"
in ∗20, and ∗12·11 in ∗21 (p. 175), but ∗13·101 already uses it.

### 5. What M2 supports

| Statement | Result | Lean |
| --- | --- | --- |
| ∗10 | every proposition derived; see `STAR-10-LEDGER.csv` | `Star10Full`, `Star10Elementary` |
| ∗11·1, ∗11·2, ∗11·26 | derived in `XTrace` with nested individual quantifiers | `Star11Boundary` |
| ∗11·07 Pp (interchange of any x and any y) | not needed as a rule: real variables are names, and names have no order | `S11B.pm112` |
| `(∃f)(x)(φx ≡ fx)`, φ a predicate name | derivable, with φ as witness | `Star12.shadow_name` |
| the same at φx = ∼Px | true in every typed model, **not derivable** in `Trace`, `XTrace` or `GTrace` | `Star12.shadow_compound_valid`, `shadow_compound_not_derivable` |

The last two rows are about the simply typed shadow of ∗12·1, without the mark
`!`. They are not a formalization of reducibility. They show that before
orders come up, M2 lacks something simpler: a way to pass from a compound φx̂ to
a value of a function variable (comprehension, or abstraction terms). With such
a rule the shadow would be provable and would again say nothing about orders.
So ∗12·1 needs two decisions, and the first is not about orders.

The remaining entries of ∗11 were read and not formalized. No obstacle was
seen, but that is a judgement from reading, not a proof.

## Consequences

- Nothing in ∗10 waits for ramified orders or for reducibility.
- ∗11 can be continued with the present machinery.
- Orders are needed for a faithful ∗12·1; full implementation remains deferred.
