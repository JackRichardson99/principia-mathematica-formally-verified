# ∗9 completion audit (CL-106)

Status: experimental, AI-drafted, provisional pending independent review by
Codex. **∗9 is not declared complete.** This is an audit of where each of
the 49 entries stands.

`STAR-9-AUDIT.csv` gives one row per entry. Each row records:
- the class and the printed pages (1910, 1925, 1963);
- the status in each of `Trace`, `TraceS`, `XTrace`, `XTraceS`, `GTrace` and `GTraceS`;
- whether the Lean result covers arbitrary formulas or fixed variables;
- fidelity, the semantic status under `evalF` and under the typed interpretation (CL-102);
- the assumptions, the Lean declarations and the obstacles.

The 1910 pages come from the page images in the private folder. The 1925 and
1963 pages are as recorded in the private ledger, which rests on the supplied
package; they are that package's claims. No restricted material is
reproduced.

## Classification

| Class | Entries |
|---|---|
| Formalized definition | 10 |
| Represented primitive | 6 |
| Verified historical route | 27 |
| Verified relative to extended scope (experimental) | 1 (∗9·31) |
| Partially formalized | 5 (∗9·131, ∗9·6, ∗9·61, ∗9·62, ∗9·63) |

## Status by calculus

| Calculus | Status |
|---|---|
| `Trace` | 8 definitions, 2 grammar, 4 primitives (∗9·11 elementary only), 7 typing metatheory (1 partial), 26 derived, 1 derived under four side conditions (∗9·21), 1 not derived by the printed route (∗9·31) |
| `TraceS` | 3 primitives included, ∗9·11 elementary instances, ∗9·21 at the #135 bodies, 8 definitions usable (∗9·05/∗9·06 only where supported), 9 not applicable, **27 not checked** |
| `XTrace` | everything in `Trace` (`A_sub_C`); ∗9·03–∗9·06 extended to any operand; ∗9·31 derived relative to extended scope |
| `XTraceS` | everything in `TraceS` (`B_sub_D`) |
| `GTrace` | everything in `XTrace` (`C_sub_E`); ∗9·11 at every admissible body; contraction (∗9·31's general form) at every admissible existential |
| `GTraceS` | everything in `XTraceS` (`D_sub_GS`); `g911` valid |

## Generality of the Lean results

| Generality | Entries |
|---|---|
| Arbitrary formulas | 10 definitions (∗9·03–∗9·06 with elementary separate operand), ∗9·12, ∗9·13 |
| Arbitrary body | ∗9·1 (witness a free name), ∗9·2 (elementary instance), ∗9·11 (elementary in `Trace`, arbitrary admissible in `GTrace`) |
| Arbitrary bodies under side conditions | ∗9·21 |
| **Fixed variables** | **26**: ∗9·22–∗9·25, ∗9·3, ∗9·31–∗9·371, ∗9·4–∗9·421, ∗9·5–∗9·521 |
| Grammar or typing metatheory | 9 |

"Fixed variables" means that the theorem is proved for named predicate and
proposition variables of the context (for instance `G 1 = some .prop`,
`G 2 = some (.arr .ind .prop)`), not as a schema over arbitrary formulas.

## Verification categories

| Category | Entries |
|---|---|
| Valid in every typed model over an inhabited domain (`tsound`, `txsound`, `tgsound`) | 32 |
| Equivalence in every typed model (`expands_iff`) | 8 definitions |
| No semantic claim (grammar, typing metatheory) | 9 |
| Valid for `evalF` through a restricted calculus | ∗9·1, ∗9·11, ∗9·12, ∗9·13, ∗9·21 (at the #135 bodies), ∗9·31's contraction instances |

The typed results apply to every derivation in the calculus. The routes for
∗9·3, ∗9·31 and ∗9·51–∗9·521 sit on other branches (#129, #130, #132), and the
composition with `tsound`/`txsound` has not been built there.

## Obstacles

1. **Fixed variables (26 entries).** There is no theorem that substitutes a
   formula for a predicate variable, so none of these is a schema over
   arbitrary formulas. This is the main obstacle to calling ∗9 complete.
2. **`TraceS` membership (27 entries)** is not checked, so their `evalF`
   validity is not established. Typed validity is.
3. **∗9·31** is not derived in `Trace` by the printed route. It needs ∗9·03 with
   an existential operand, which only the extended scope has.
4. **∗9·21** needs four side conditions in `Trace`. The #135 bodies fall outside
   them, and `MI`/`MCI` are underivable even in `GTrace` (CL-102).
5. **∗9·05 and ∗9·06** fail as `evalF` equivalences at `ind → ind`.
6. **Partial entries.** ∗9·131 clauses (3)–(5), (7) and (8), and ∗9·6–∗9·63,
   hold by typing but have no named declarations.
7. **Unrestricted ∗9·11** is a reconstruction convention, not printed (CL-101).
