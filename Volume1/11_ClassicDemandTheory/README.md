# Kreps Chapter 11: Classic Demand Theory, in Lean

Chapter 11 of Kreps, *Microeconomic Foundations I*, printed pp. 258–288, and
Appendix 7, p. 534. This is an independent Lean/Mathlib `v4.34.0` project.
[Return to the library index](../../README.md).

**This is a partial checkpoint.** The current proofs establish local Roy and Slutsky
identities, full Propositions 11.4–11.7, Proposition 11.12, the symmetry of compensated complements and substitutes,
the literal demand and nonidentification in Problem 11.7, and the open-domain
implicit-function theorem in Proposition A7.1. The
[source map](docs/source-map.md) lists every numbered result and problem and separates
these proofs from outstanding chapter obligations. Copied results from other books
are prerequisites, not evidence that an unproved Kreps proposition is complete.

The manifest contains **606 theorems in 52 modules**,
including **568 theorems in 45 attributed whole-module copies**
and five selected existing envelope proofs in `NonconvexEnvelope`.
All 14 verifier tests, the complete build, fresh source elaboration and the
**809 declaration axiom audits passed**. The
[verification record](verification/verification.json) records the checked source hashes.
See [conventions and qualifications](docs/corrections.md).

## Library map

| Module | Theorems | Checked result |
| --- | ---: | --- |
| [ClassicalDemand/AppendixMC](ClassicDemandTheory/ClassicalDemand/AppendixMC.lean) | 29 | Attributed prerequisite; original source recorded in third-party notices |
| [ClassicalDemand/AppendixME](ClassicDemandTheory/ClassicalDemand/AppendixME.lean) | 6 | Attributed prerequisite; original source recorded in third-party notices |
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
| [ConsumerChoice/DemandCalculus](ClassicDemandTheory/ConsumerChoice/DemandCalculus.lean) | 7 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerChoice/Aggregation](ClassicDemandTheory/ConsumerChoice/Aggregation.lean) | 14 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerChoice/WeakAxiom](ClassicDemandTheory/ConsumerChoice/WeakAxiom.lean) | 12 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerChoice/MatrixDefiniteness](ClassicDemandTheory/ConsumerChoice/MatrixDefiniteness.lean) | 5 | Attributed prerequisite; original source recorded in third-party notices |
| [ConsumerChoice/Slutsky](ClassicDemandTheory/ConsumerChoice/Slutsky.lean) | 16 | Attributed prerequisite; original source recorded in third-party notices |
| [ClassicalDemand/RelationsBasic](ClassicDemandTheory/ClassicalDemand/RelationsBasic.lean) | 23 | Attributed prerequisite; original source recorded in third-party notices |
| [Expenditure/Basic](ClassicDemandTheory/Expenditure/Basic.lean) | 15 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [Expenditure/ComprehensiveHull](ClassicDemandTheory/Expenditure/ComprehensiveHull.lean) | 7 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [Expenditure/CostSupport](ClassicDemandTheory/Expenditure/CostSupport.lean) | 6 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [Expenditure/Recovery](ClassicDemandTheory/Expenditure/Recovery.lean) | 7 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [Expenditure/HullUtility](ClassicDemandTheory/Expenditure/HullUtility.lean) | 9 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [Expenditure/ClosedHull](ClassicDemandTheory/Expenditure/ClosedHull.lean) | 9 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [Expenditure/UtilityRecovery](ClassicDemandTheory/Expenditure/UtilityRecovery.lean) | 11 | Attributed Chapter 10 prerequisite; original source recorded in third-party notices |
| [ImplicitFunction](ClassicDemandTheory/ImplicitFunction.lean) | 1 | Proposition A7.1 on the original open parameter and unknown domains |
| [IndirectProperties](ClassicDemandTheory/IndirectProperties.lean) | 8 | Proposition 11.4, including zero-income continuity and the extended-real large-income limit |
| [IndirectRecovery](ClassicDemandTheory/IndirectRecovery.lean) | 6 | Propositions 11.5–11.7: indirect-utility equivalence, hull construction and attained recovery |
| [LiteralDemand](ClassicDemandTheory/LiteralDemand.lean) | 10 | Problem 11.7: exact two-good demand, two rationalizations and nonidentification |
| [NonconvexEnvelope](ClassicDemandTheory/NonconvexEnvelope.lean) | 5 | Attributed nonconvex cost-envelope proofs used for Hicksian demand |
| [LocalDemand](ClassicDemandTheory/LocalDemand.lean) | 3 | Local Roy and Slutsky identities with singleton demand and no convexity requirement |
| [Slutsky](ClassicDemandTheory/Slutsky.lean) | 5 | Proposition 11.12 and compensated substitute/complement symmetry |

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
