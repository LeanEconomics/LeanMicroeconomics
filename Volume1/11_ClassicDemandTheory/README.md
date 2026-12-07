# Kreps Chapter 11: Classic Demand Theory, in Lean

Chapter 11 of Kreps, *Microeconomic Foundations I*, printed pp. 258–288, and
Appendix 7, p. 534. This is an independent Lean/Mathlib `v4.34.0` project.
[Return to the library index](../../README.md).

**This is a partial checkpoint.** The current proofs establish numbered results
11.1–11.13, the local Slutsky equation, Problems 11.1–11.7,
Appendix A7.1, and the literal continuity counterexample on p. 274. They include the primitive boundary-safe indirect-utility envelope,
attained candidate recovery, the exact Jackson condition, and demand-system GARP,
WARP and SARP arguments. The [source map](docs/source-map.md) retains the outstanding
integrability and rationalization obligations. The smooth-demand theorem
uses the exact bordered Hessian and derives actual demand continuity and multipliers. Copied
results from other books are prerequisites, not additional completed Kreps results.

The manifest contains **939 theorems in 87 modules**,
including **690 theorems in 56 attributed whole-module copies**
and five selected envelope proofs in `NonconvexEnvelope`, plus two selected
Chapter 3 tangent inequalities in `LiteralLogDemand`, and seven selected calculus
proofs with their matrix definition in `HessianConcavity`.
All 14 verifier tests, the complete build, fresh source elaboration and the
**1245 declaration axiom audits passed**. The
[verification record](verification/verification.json) records the checked source hashes.
See [conventions and qualifications](docs/corrections.md).

## Library map

| Module | Theorems | Checked result |
| --- | ---: | --- |
| [ConsumerDemand/Prerequisites](ClassicDemandTheory/ConsumerDemand/Prerequisites.lean) | 1 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerDemand/BudgetSets](ClassicDemandTheory/ConsumerDemand/BudgetSets.lean) | 13 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerChoice/Commodities](ClassicDemandTheory/ConsumerChoice/Commodities.lean) | 10 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerChoice/WalrasianBudget](ClassicDemandTheory/ConsumerChoice/WalrasianBudget.lean) | 15 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerChoice/DemandBasics](ClassicDemandTheory/ConsumerChoice/DemandBasics.lean) | 20 | Attributed prerequisite; original source recorded in third-party notices |
| [PreferenceProperties/Basic](ClassicDemandTheory/PreferenceProperties/Basic.lean) | 5 | Attributed prerequisite; original source recorded in third-party notices |
| [ClassicalDemand/Basic](ClassicDemandTheory/ClassicalDemand/Basic.lean) | 18 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerChoice/AppendixMA](ClassicDemandTheory/ConsumerChoice/AppendixMA.lean) | 12 | Attributed prerequisite; original source recorded in third-party notices |
| [ClassicalDemand/DualitySupport](ClassicDemandTheory/ClassicalDemand/DualitySupport.lean) | 35 | Attributed prerequisite; original source recorded in third-party notices |
| [ClassicalDemand/PrefProperties](ClassicDemandTheory/ClassicalDemand/PrefProperties.lean) | 16 | Attributed prerequisite; original source recorded in third-party notices |
| [ClassicalDemand/AppendixMC](ClassicDemandTheory/ClassicalDemand/AppendixMC.lean) | 29 | Attributed prerequisite; original source recorded in third-party notices |
| [PreferenceProperties/StrictPreference](ClassicDemandTheory/PreferenceProperties/StrictPreference.lean) | 12 | Attributed prerequisite; original source recorded in third-party notices |
| [PreferenceProperties/CountableUtility](ClassicDemandTheory/PreferenceProperties/CountableUtility.lean) | 10 | Attributed prerequisite; original source recorded in third-party notices |
| [PreferenceProperties/ContinuousPreference](ClassicDemandTheory/PreferenceProperties/ContinuousPreference.lean) | 10 | Attributed prerequisite; original source recorded in third-party notices |
| [PreferenceProperties/OrthantRepresentation](ClassicDemandTheory/PreferenceProperties/OrthantRepresentation.lean) | 5 | Attributed prerequisite; original source recorded in third-party notices |
| [PreferenceProperties/Monotonicity](ClassicDemandTheory/PreferenceProperties/Monotonicity.lean) | 17 | Attributed prerequisite; original source recorded in third-party notices |
| [PreferenceProperties/Lexicographic](ClassicDemandTheory/PreferenceProperties/Lexicographic.lean) | 3 | Attributed prerequisite; original source recorded in third-party notices |
| [PreferenceProperties/ContinuousUtility](ClassicDemandTheory/PreferenceProperties/ContinuousUtility.lean) | 5 | Attributed prerequisite; original source recorded in third-party notices |
| [PreferenceProperties/DensePreferenceRanks](ClassicDemandTheory/PreferenceProperties/DensePreferenceRanks.lean) | 5 | Attributed prerequisite; original source recorded in third-party notices |
| [PreferenceProperties/RankCutUtility](ClassicDemandTheory/PreferenceProperties/RankCutUtility.lean) | 13 | Attributed prerequisite; original source recorded in third-party notices |
| [PreferenceProperties/GeneralContinuousRepresentation](ClassicDemandTheory/PreferenceProperties/GeneralContinuousRepresentation.lean) | 5 | Attributed prerequisite; original source recorded in third-party notices |
| [PreferenceProperties/DiagonalBounds](ClassicDemandTheory/PreferenceProperties/DiagonalBounds.lean) | 8 | Attributed prerequisite; original source recorded in third-party notices |
| [PreferenceProperties/DiagonalRepresentation](ClassicDemandTheory/PreferenceProperties/DiagonalRepresentation.lean) | 10 | Attributed prerequisite; original source recorded in third-party notices |
| [ClassicalDemand/UtilityRepresentation](ClassicDemandTheory/ClassicalDemand/UtilityRepresentation.lean) | 25 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerDemand/ConsumerProblem](ClassicDemandTheory/ConsumerDemand/ConsumerProblem.lean) | 10 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerDemand/CorrespondenceMaximum](ClassicDemandTheory/ConsumerDemand/CorrespondenceMaximum.lean) | 13 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerDemand/BudgetContinuity](ClassicDemandTheory/ConsumerDemand/BudgetContinuity.lean) | 13 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerDemand/IndirectUtility](ClassicDemandTheory/ConsumerDemand/IndirectUtility.lean) | 10 | Attributed prerequisite; original source recorded in third-party notices |
| [ClassicalDemand/UMPBasic](ClassicDemandTheory/ClassicalDemand/UMPBasic.lean) | 34 | Attributed prerequisite; original source recorded in third-party notices |
| [ClassicalDemand/ExpBasic](ClassicDemandTheory/ClassicalDemand/ExpBasic.lean) | 34 | Attributed prerequisite; original source recorded in third-party notices |
| [ClassicalDemand/ExpContinuity](ClassicDemandTheory/ClassicalDemand/ExpContinuity.lean) | 5 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [IndirectProperties](ClassicDemandTheory/IndirectProperties.lean) | 8 | Proposition 11.4, including zero-income continuity and the extended-real large-income limit |
| [Expenditure/Basic](ClassicDemandTheory/Expenditure/Basic.lean) | 15 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [Expenditure/ComprehensiveHull](ClassicDemandTheory/Expenditure/ComprehensiveHull.lean) | 7 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [Expenditure/CostSupport](ClassicDemandTheory/Expenditure/CostSupport.lean) | 6 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [Expenditure/Recovery](ClassicDemandTheory/Expenditure/Recovery.lean) | 7 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [Expenditure/HullUtility](ClassicDemandTheory/Expenditure/HullUtility.lean) | 9 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [Expenditure/ClosedHull](ClassicDemandTheory/Expenditure/ClosedHull.lean) | 9 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [Expenditure/UtilityRecovery](ClassicDemandTheory/Expenditure/UtilityRecovery.lean) | 11 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [ConsumerChoice/DemandCalculus](ClassicDemandTheory/ConsumerChoice/DemandCalculus.lean) | 7 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerChoice/Aggregation](ClassicDemandTheory/ConsumerChoice/Aggregation.lean) | 14 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerChoice/WeakAxiom](ClassicDemandTheory/ConsumerChoice/WeakAxiom.lean) | 12 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerChoice/MatrixDefiniteness](ClassicDemandTheory/ConsumerChoice/MatrixDefiniteness.lean) | 5 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerChoice/Slutsky](ClassicDemandTheory/ConsumerChoice/Slutsky.lean) | 16 | Attributed prerequisite; original source recorded in third-party notices |
| [ClassicalDemand/RelationsBasic](ClassicDemandTheory/ClassicalDemand/RelationsBasic.lean) | 23 | Attributed prerequisite; original source recorded in third-party notices |
| [ClassicalDemand/IntegrabilityBasic](ClassicDemandTheory/ClassicalDemand/IntegrabilityBasic.lean) | 17 | Attributed prerequisite; original source recorded in third-party notices |
| [Expenditure/CandidateExpenditure](ClassicDemandTheory/Expenditure/CandidateExpenditure.lean) | 4 | Attributed prerequisite; original source recorded in third-party notices |
| [Expenditure/CandidateUtility](ClassicDemandTheory/Expenditure/CandidateUtility.lean) | 12 | Attributed prerequisite; original source recorded in third-party notices |
| [CandidateInverse](ClassicDemandTheory/CandidateInverse.lean) | 12 | Primitive candidate indirect utility, exact income inverse and derived expenditure properties |
| [IndirectRecovery](ClassicDemandTheory/IndirectRecovery.lean) | 6 | Propositions 11.5–11.7: indirect-utility equivalence, hull construction and attained recovery |
| [Expenditure/Shephard](ClassicDemandTheory/Expenditure/Shephard.lean) | 3 | Attributed prerequisite; original source recorded in third-party notices |
| [Expenditure/DemandContinuity](ClassicDemandTheory/Expenditure/DemandContinuity.lean) | 8 | Attributed prerequisite; original source recorded in third-party notices |
| [Expenditure/JacksonRecovery](ClassicDemandTheory/Expenditure/JacksonRecovery.lean) | 15 | Attributed prerequisite; original source recorded in third-party notices |
| [CandidateRecovery](ClassicDemandTheory/CandidateRecovery.lean) | 15 | Propositions 11.8–11.9: attained recovery and the exact strict, zero-inclusive Jackson condition |
| [CandidateCorrespondence](ClassicDemandTheory/CandidateCorrespondence.lean) | 3 | Problem 11.5: inverse constructions, nonsatiation, normalization and exact range |
| [ClassicalDemand/AppendixME](ClassicDemandTheory/ClassicalDemand/AppendixME.lean) | 6 | Attributed prerequisite; original source recorded in third-party notices |
| [ImplicitFunction](ClassicDemandTheory/ImplicitFunction.lean) | 1 | Proposition A7.1 on the original open parameter and unknown domains |
| [NonconvexEnvelope](ClassicDemandTheory/NonconvexEnvelope.lean) | 5 | Attributed nonconvex cost-envelope proofs used for Hicksian demand |
| [LocalDemand](ClassicDemandTheory/LocalDemand.lean) | 3 | Local Roy and Slutsky identities with singleton demand and no convexity requirement |
| [LocalDemandContinuity](ClassicDemandTheory/LocalDemandContinuity.lean) | 2 | Local singleton demand continuity from the existing maximum theorem |
| [IndirectEnvelopeSupport](ClassicDemandTheory/IndirectEnvelopeSupport.lean) | 4 | Generic strict-derivative envelope from two feasible repairs and continuous optimizers |
| [IndirectEnvelopeWithin](ClassicDemandTheory/IndirectEnvelopeWithin.lean) | 4 | Relative C¹ remainder and envelope on a convex closed consumption domain |
| [IndirectBudgetRepairs](ClassicDemandTheory/IndirectBudgetRepairs.lean) | 6 | Proposition 11.1: primitive C¹ utility envelope through two coordinate budget repairs |
| [IndirectEnvelope](ClassicDemandTheory/IndirectEnvelope.lean) | 6 | Consumed-good partial derivatives, primitive differentiability, multiplier 11.2 and Roy 11.3 |
| [LiteralDemand](ClassicDemandTheory/LiteralDemand.lean) | 10 | Problem 11.7: exact two-good demand, two rationalizations and nonidentification |
| [Slutsky](ClassicDemandTheory/Slutsky.lean) | 5 | Proposition 11.12 and compensated substitute/complement symmetry |
| [RevealedPreference/Basic](ClassicDemandTheory/RevealedPreference/Basic.lean) | 6 | Attributed prerequisite; original source recorded in third-party notices |
| [RevealedPreference/RevealedChains](ClassicDemandTheory/RevealedPreference/RevealedChains.lean) | 11 | Attributed prerequisite; original source recorded in third-party notices |
| [RevealedDemand](ClassicDemandTheory/RevealedDemand.lean) | 11 | Corollary 11.13, demand WARP/SARP, homogeneity and compensated Slutsky negativity |
| [SatiationExample](ClassicDemandTheory/SatiationExample.lean) | 5 | Strictly convex satiated preference satisfies SARP while violating Walras’ law |
| [SmoothDemand](ClassicDemandTheory/SmoothDemand.lean) | 25 | Proposition 11.10: fixed active goods, bordered Hessian and actual C¹ demand |
| [SmoothExpenditure](ClassicDemandTheory/SmoothExpenditure.lean) | 4 | Problem 11.3: implicit income inverse and actual joint C¹ expenditure |
| [SmoothHicksian](ClassicDemandTheory/SmoothHicksian.lean) | 8 | Problem 11.6: necessary and sufficient EMP conditions and primitive interior C¹ demand |
| [LiteralLogDemand](ClassicDemandTheory/LiteralLogDemand.lean) | 17 | Literal p. 275 logarithmic utility, complete demand and both active-good kinks |
| [ThreeGoodLogIncome](ClassicDemandTheory/ThreeGoodLogIncome.lean) | 15 | Problem 11.1: exact income branches, multiplier and actual value derivative |
| [ZeroIncomeEnvelope](ClassicDemandTheory/ZeroIncomeEnvelope.lean) | 8 | Problem 11.2: zero-income derivative and maximal marginal utility per price |
| [ContinuousEnvelope](ClassicDemandTheory/ContinuousEnvelope.lean) | 4 | Problem 11.2: primitive C¹ indirect utility and joint C¹ expenditure |
| [NonsmoothUtility](ClassicDemandTheory/NonsmoothUtility.lean) | 10 | Problem 11.2: actual one-good demand and both indirect-utility kinks |
| [CrossPriceEffects](ClassicDemandTheory/CrossPriceEffects.lean) | 3 | Section 11.6: actual demand derivatives, symmetry and income-effect sign thresholds |
| [AsymmetricCrossEffects](ClassicDemandTheory/AsymmetricCrossEffects.lean) | 12 | Smooth locally nonsatiated utility with actual demand and opposite gross cross-price signs |
| [FiniteCompensation](ClassicDemandTheory/FiniteCompensation.lean) | 7 | Figure 11.1: finite compensation, strict utility/cost ordering and equal derivatives |
| [HessianConcavity](ClassicDemandTheory/HessianConcavity.lean) | 11 | Definition 11.11: C² symmetry, concavity characterization and strict sufficiency |
| [Expenditure/ParabolicContours](ClassicDemandTheory/Expenditure/ParabolicContours.lean) | 5 | Attributed Chapter 10 prerequisite; exact parabolic expenditure minimization |
| [Expenditure/FigureExpenditure](ClassicDemandTheory/Expenditure/FigureExpenditure.lean) | 16 | Attributed Chapter 10 prerequisite; all literal Figure 10.2 expenditure properties |
| [Expenditure/FigureUtility](ClassicDemandTheory/Expenditure/FigureUtility.lean) | 25 | Attributed Chapter 10 prerequisite; exact discontinuity, contours and expenditure invariance |
| [ExpenditureInverse](ClassicDemandTheory/ExpenditureInverse.lean) | 10 | General inverse expenditure, every candidate indirect-utility condition and exact recovery |
| [FigureIndirect](ClassicDemandTheory/FigureIndirect.lean) | 9 | Page 274: literal discontinuity, exclusion from consumer optima and indirect-utility invariance |

## Verification

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```

The unchanged verifier freshly elaborates every source and audits every named
declaration, including copied prerequisites. The only permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`; warnings fail the audit.

The package uses local copies of established preference, budget, demand, duality and
calculus proofs. It has no Lake dependency on another chapter. The original source
paths and namespace transformations are documented in
[third-party notices](THIRD_PARTY_NOTICES.md). New proofs use these same consumption
and preference definitions. The matrix convention is explained in the corrections.

Original formalization and documentation were developed with OpenAI Codex under the
user's direction. Textbook correspondence and Lean verification are separate checks.
