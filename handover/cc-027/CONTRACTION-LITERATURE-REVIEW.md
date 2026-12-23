# Contraction: literature review (CC-026)

23 December 2026 · Claude (AI-assisted) · preliminary, pending review by Codex.
Continues the register begun at CL-173. The manuscript and the assessment
written for it are private and are not in this repository.

**Subject.** The project's result that 119 of the 189 numbered schemata of ∗2–∗5
are derivable without ∗1·2, and 69 are not; ∗5·54 is the one left open.

**Status.** Bibliographic details below were checked in search results or
publisher and library records on 23 December 2026. **None of these works was
read in full for this review**: the hosts that carry them are not reachable from
this workspace. Statements about contents come from abstracts or excerpts and
are marked so.

## Sources

| Work | Bears on | Known from |
|---|---|---|
| P. Bernays, *Axiomatische Untersuchung des Aussagen-Kalkuls der „Principia Mathematica“*, Math. Zeitschrift 25 (1926), 305–320 | independence of PM's primitives; one primitive redundant | EuDML record; secondary description |
| — English translation by R. Zach in *Universal Logic: An Anthology* (2012), 43–58 | the same | PhilArchive record |
| P. Bernays, *Beiträge zur axiomatischen Behandlung des Logik-Kalküls*, Habilitationsschrift, Göttingen 1918 | origin of the 1926 paper | cited in Zach 1999 |
| R. Zach, *Completeness before Post*, Bull. Symbolic Logic 5 (1999), 331–366 | Bernays's three- and four-valued matrices | abstract |
| J. Nicod, *A Reduction in the Number of the Primitive Propositions of Logic*, Proc. Cambridge Phil. Soc. 19 (1917) | reduction of PM's primitives to one | secondary description; pages not checked |
| D. J. O'Leary, *The Propositional Logic of Principia Mathematica and Some of Its Forerunners*, Russell 8 (1988) | PM's axioms in their history | journal record, DOI 10.15173/russell.v8i1.1717; first page only |
| H. Ono, Y. Komori, *Logics without the contraction rule*, J. Symbolic Logic 50 (1985), 169–201 | contraction-free propositional logics; BCK | record, DOI 10.2307/2273798; abstract |
| R. Kashima, *Contraction-elimination for implicational logics*, Ann. Pure Appl. Logic 84 (1997), 17–39 | **a condition on variable occurrences for needing contraction** | DBLP and PhilArchive records; abstract |
| C. J. van Alten, J. G. Raftery, *Rule separation and embedding theorems for logics without weakening*, Studia Logica 76 (2004), 241–274 | separation of rules | record |
| P. O'Rorke, *LT revisited: explanation-based learning and the logic of Principia Mathematica*, Machine Learning 4 (1989), 117–159 | machine proof of PM's propositional theorems | record, DOI 10.1023/A:1022647915955; excerpt |
| A. Newell, J. C. Shaw, H. A. Simon, the Logic Theorist, 1956–57 | 38 of the first 52 theorems of ∗2 | secondary description |
| B. Jubin, *On the independence of Robinson's set of axioms for propositional calculus*, arXiv 2109.14745 (2021) | independence by finite truth tables | abstract |
| Metamath, "Shortest known proofs of the propositional calculus theorems from *Principia Mathematica*"; S. Discher, *pmGenerator* | all of ∗1–∗5 from Łukasiewicz's axioms, by condensed detachment | project pages, excerpts |
| L. D. C. Elkind, *The Principia Rewrite* (Coq) | reconstruction of PM in Coq | project page |
| A. Naguib, *Formalizing … Principia Mathematica Using Lean4* | reconstruction of PM in Lean | project page |

## What already exists

- **Independence of PM's propositional primitives by matrices**, and the
  redundancy of one: Bernays, 1918 and 1926. The excerpts seen do not name the
  redundant one; the CL-173 register gives ∗1·5.
- **Logics without contraction** as a developed subject, from 1985 at the
  latest.
- **A general syntactic criterion.** By Kashima's abstract, an implicational
  formula valid in intuitionistic logic but not in BCK has a variable with at
  least two positive and one negative occurrences. So part of the pattern
  behind any classification is known for implicational formulas. It does not
  apply directly to PM's formulas in ∼ and ∨, and the project's classification
  concerns the system ∗1·3–∗1·6 with detachment, not BCK.
- **Finite matrices found by computer** as certificates of independence: common
  practice.
- **Machine proofs of PM's propositional theorems**: since 1956.

## What was not found

No source found classifies the numbered propositions of ∗2–∗5 one by one by
whether they need ∗1·2. The searches were a few web queries, not a
bibliographic database search. **This is not evidence that no such
classification exists, and no novelty is claimed.**

## Must be read before any claim

1. Bernays 1926, or Zach's translation: does Bernays say which theorems of PM
   use the principle of tautology? (philarchive.org)
2. O'Leary 1988: the same question. (mulpress.mcmaster.ca)
3. Kashima 1997 and Ono–Komori 1985: can a criterion be carried over to PM's
   connectives and settle ∗5·54?
4. Zach 1999, for Bernays's matrices. (philarchive.org)
5. Not located: Church 1956 on independence; Łukasiewicz and Tarski 1930; the
   BCK papers of Meredith, Prior and Komori.

Hosts tried and refused by this workspace's network rules: philarchive.org,
plato.stanford.edu, sites.units.it.
