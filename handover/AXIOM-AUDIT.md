# Axiom audit · new declarations, 22 December 2026

Every declaration added by Claude's PRs reports `does not depend on any axioms` under `#print axioms` with Lean 4.35.0, and the CI steps check exact lines.

| PR | File | Declarations | Axioms |
| --- | --- | --- | --- |
| #113 | Tests/Lean/SubstitutionControls.lean | substIdentity, substComposition, substSwap, sequentialSwapDiffers, grouping33, groupingDistinct (in each of Challenge and Solution) | none |
| #116 | Research/M2/SectionABridge.lean | embed_imp, embed_injective, embed_subst, embed_ready, derives_embed, retract_embed, derives_retract, conservative, reaches_quantified | none |
| #117 | Research/M2/Renaming.lean | ren_ext, ren_id, ren_comp, ren_lift, ren_moves | none |
| #118 | Research/M2/Soundness.lean | act_agree, applyF_iff, generalize_iff, unused_iff, sound, pm913_needs_independence | none |
| #119 | Research/M2/Alpha.lean | env_idx, var_iff, alpha_iff, alpha_refl, alpha_symm, alpha_trans, namedSub_alpha, capture_not_alpha, free_bound_not_alpha | none |
| #121 | Research/M3/RamifiedTypes.lean | predicative_wf, predicativize_predicative, erase_predicativize, le_max_first, argument_below, no_self_level, erase_forgets_order, impredicative_level, eraseA_ne_arr_ind | none |
| #122 | Research/M2/ExpandsSemantics.lean | weak_reproduces, shift_iff, insert_iff, empty_breaks_d05 | none |
| #122 | Research/M2/ExpandsSemantics.lean | expands_iff | propext, Classical.choice, Quot.sound (classical semantics; permitted set) |
| #123 | Tests/Lean/GroupingReadings.lean | one `example` moved from Solution.lean; no declaration | n/a |
| #124 | Research/M2/ExistentialImport.lean | witnessed_iff, witnessed_of_models, d02_iff, no_individual, no_function, q0_ready, controls_ready | none |
| #124 | Research/M2/ExistentialImport.lean | definiens_implies, d01_iff, d03_iff, d04_iff, d05_exact–d08_exact, d05_empty, d06_empty, d05_unrealized_type, d07_empty, d08_empty, hypothesis_not_necessary | propext, Classical.choice, Quot.sound |
| #111 | (classification only) | middleFactors, exportEquiv, transp_shapes_ne, class_limits, scope_575, cross_554, cross_555, condition_571 (existing M1-R declarations) | none |

Existing baseline: on `main`, the 191 comparator targets, `instantiate` and five definitions are axiom-free; `bridge`, `sound`, `identityInterpretation`, `consistent`, `not_derives_var` use propext, Classical.choice and Quot.sound. The comparator's permitted list remains exactly these three; no PR widens it. Two early drafts of #116 used `propext` (simp) and `sorryAx` (a failed proof); both were rewritten before committing, and no committed file contains `sorry` or `admit`.
