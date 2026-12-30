Before anything is merged, please review the older base on which the work you have reviewed is built. Your answer on merge readiness said rightly that you had not reviewed it. The merge plan now shows that it cannot be left out: 188 older pull requests lie beneath the reviewed branches in git, and Jack asked to merge what is reviewed. The same limits hold: read only, nothing pushed, merged, commented on or published; a review for Jack, not an approval on Jack's behalf.

This is a large base, about 30,000 lines of Lean for questions 1 and 2. **Say plainly what you did not read.** A clear "not read" is worth more than a general verdict. Read in this order of importance: definitions and rules; statements of soundness, conservativity and separation; hypotheses of the main theorems; then proofs where a statement looks too strong. Lean checks the proofs, so spend effort on what the statements say, on assumptions presented as results, and on vacuous theorems.

Commits, all fetched:
- PR 243: 25775e17ff83391386d2401e345308db70266f0b, checked out here
- main: d372d5d1f01fbf61361c0718340676d52082a0b8 (origin/main)
- PR 184: 838ead7e07cd17f0f067fa31135f29cc88d5083e and PR 185: 932faa5883868a4c4ce70a64ff3d83aa6ee4f7b9. Of the Lean files, only Research/M3/MatrixPredicativity.lean differs from PR 243
- PR 226: c28a21d7998eee73a4b74bcdf0be04e2cd97ce92. It adds 23 M2 files that PR 243 lacks

The plan is in ../merge-plan.md and its table of all 225 open pull requests in ../merge-plan-open-prs.csv, both written by another Claude session. You may read those two files outside this folder. Earlier I told you 200 pull requests; the right number is 225, #10 to #244.

I listed the imports myself, from the 48 files in Research/M3 at PR 243 named Star14 to Star36, directly and through others. They reach 45 of the 87 M2 files there (with PR 226's 23 that makes the plan's 110) and 38 other M3 files; the plan counts 54 files and 39 others on the joined tree, which has more branches. Check it if it matters.

The 45 M2 files: AffineFree AffineSequent Binding Conservativity911 ContractionClassification ContractionFree ContractionLift ContractionLift2 ContractionMatrix6 ContractionPackage ContractionSearch2 ExistentialImport ExpandsSemantics ExtendedScope General921X GeneralExtraction Generalized911 Generalized911Soundness GeneralizedContraction GeneralizedPrimitives IntegratedSoundness NonvacuityCertificates Obstruction921 QuantKit QuantReplace RegressionGuards SectionATransport SectionB Separation911 Soundness SoundnessDefect Star10Advance Star10Full Star10Readiness Star12Boundary Star911 StepsHoldDefect SuccessiveExtension SupportedSoundness TermSpec TraceSoundness TypedGaps TypedInterpretation TypedModels TypedSemantics.

The 38 other M3 files: BoundTypes ClassPremisses ClassTheorems Classes DerivationKit DescriptionMeta Descriptions Embedding FirstOrder Frames Hierarchy HigherArity Historical HistoricalRoutes HistoricalStar13 Intensional Lowering MatrixPredicativity Membership Minimal OrderRaising PartitionModels PrintedLines RamifiedCalculus RamifiedTypes Reducibility RestrictedVariables ScopeKit Star13 Star13Complete Star13Models Star13Strength Star13Sufficiency Structures Symmetry Ternary TwoArguments TypicalAmbiguity.

1. The 45 M2 files. Are the definitions, the rules and the soundness claims right as stated? Does any file assume something that it presents as proved, or rest on the vacuous soundness results of PRs 131, 134 and 135, corrected in 143 to 145 (Research/M2/CORRECTION-NOTICES.md, SOUNDNESS-DEFECT-REPORT.md)? One row for each file: read in full, in part or not; verdict.

2. The 38 other M3 files: the same questions, more briefly, naming any that you did not read. Say which of PR 184 and PR 185 or PR 243 has the right MatrixPredicativity.lean.

3. Section A. The plan says that no statement changed against main, and that only the proofs of ∗2·38 and ∗4·2 did. Solution.lean differs from main by some 1,100 lines and Challenge.lean by 13. Is the plan right, and are the new proofs and the added checks sound?

4. The other 65 M2 files, 42 at PR 243 and 23 at PR 226, are experiments that no chapter from ∗14 on imports. Can they go into main if they are labelled as unreviewed experiments, or should any stay out because it claims something false? Do not read them all: look at headers, main statements and anything that rests on the soundness defect.

5. The plan, especially its sections 2, 3, 4 and 6. Is the order safe, is anything lost, and are the eight pull requests rightly left out?

6. For each group in the table of section 2 of the plan: merge now as provisional, correct first, or hold?

Give the main finding first. For each answer give the file and commit you relied on, what you verified yourself, and what you did not open or run.
