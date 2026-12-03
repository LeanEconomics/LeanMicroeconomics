# Producer and Consumer Surplus

Work in progress for Kreps, *Microeconomic Foundations I*, Chapter 12,
“Producer and Consumer Surplus”, pp. 289–305.

This independent project uses the pinned Lean and Mathlib `v4.34.0` environment.
It establishes supply monotonicity and countable multivalued prices, equivalent and
compensating variation identities (including zero income), Hicksian monotonicity and
countability, surplus aggregation and selection independence, and the complete
multivalued-demand construction in Problem 12.4.

The [source map](docs/source-map.md) records each numbered result, example and problem.
The envelope and integral theorems under the book's primitive assumptions, the
normal/inferior-good comparison and Problems 12.1, 12.3 and 12.5 remain open.
This checkpoint does not complete Chapter 12.

The frozen checkpoint passed the full build, fresh source elaboration and all 781
declaration axiom audits. All 14 verifier regression tests passed. The working Lean
sources and configuration matched the audited snapshot before these records were copied.

The library contains 39 chapter-specific theorems and 537 attributed
prerequisite theorems across 44 modules. See the
[third-party notices](THIRD_PARTY_NOTICES.md) for all 39 copied modules.
Counts describe the implemented library, not the extent of source coverage.

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ClassicalDemand/AppendixMC](ProducerConsumerSurplus/ClassicalDemand/AppendixMC.lean) | 29 | Attributed local prerequisite; see third-party notices |
| [ConsumerDemand/Prerequisites](ProducerConsumerSurplus/ConsumerDemand/Prerequisites.lean) | 1 | Attributed local prerequisite; see third-party notices |
| [ConsumerDemand/BudgetSets](ProducerConsumerSurplus/ConsumerDemand/BudgetSets.lean) | 13 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/Commodities](ProducerConsumerSurplus/ConsumerChoice/Commodities.lean) | 10 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/WalrasianBudget](ProducerConsumerSurplus/ConsumerChoice/WalrasianBudget.lean) | 15 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/DemandBasics](ProducerConsumerSurplus/ConsumerChoice/DemandBasics.lean) | 20 | Attributed local prerequisite; see third-party notices |
| [PreferenceProperties/Basic](ProducerConsumerSurplus/PreferenceProperties/Basic.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/Basic](ProducerConsumerSurplus/ClassicalDemand/Basic.lean) | 18 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/AppendixMA](ProducerConsumerSurplus/ConsumerChoice/AppendixMA.lean) | 12 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/DualitySupport](ProducerConsumerSurplus/ClassicalDemand/DualitySupport.lean) | 35 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/PrefProperties](ProducerConsumerSurplus/ClassicalDemand/PrefProperties.lean) | 16 | Attributed local prerequisite; see third-party notices |
| [PreferenceProperties/StrictPreference](ProducerConsumerSurplus/PreferenceProperties/StrictPreference.lean) | 12 | Attributed local prerequisite; see third-party notices |
| [PreferenceProperties/CountableUtility](ProducerConsumerSurplus/PreferenceProperties/CountableUtility.lean) | 10 | Attributed local prerequisite; see third-party notices |
| [PreferenceProperties/ContinuousPreference](ProducerConsumerSurplus/PreferenceProperties/ContinuousPreference.lean) | 10 | Attributed local prerequisite; see third-party notices |
| [PreferenceProperties/OrthantRepresentation](ProducerConsumerSurplus/PreferenceProperties/OrthantRepresentation.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [PreferenceProperties/Monotonicity](ProducerConsumerSurplus/PreferenceProperties/Monotonicity.lean) | 17 | Attributed local prerequisite; see third-party notices |
| [PreferenceProperties/Lexicographic](ProducerConsumerSurplus/PreferenceProperties/Lexicographic.lean) | 3 | Attributed local prerequisite; see third-party notices |
| [PreferenceProperties/ContinuousUtility](ProducerConsumerSurplus/PreferenceProperties/ContinuousUtility.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [PreferenceProperties/DensePreferenceRanks](ProducerConsumerSurplus/PreferenceProperties/DensePreferenceRanks.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [PreferenceProperties/RankCutUtility](ProducerConsumerSurplus/PreferenceProperties/RankCutUtility.lean) | 13 | Attributed local prerequisite; see third-party notices |
| [PreferenceProperties/GeneralContinuousRepresentation](ProducerConsumerSurplus/PreferenceProperties/GeneralContinuousRepresentation.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [PreferenceProperties/DiagonalBounds](ProducerConsumerSurplus/PreferenceProperties/DiagonalBounds.lean) | 8 | Attributed local prerequisite; see third-party notices |
| [PreferenceProperties/DiagonalRepresentation](ProducerConsumerSurplus/PreferenceProperties/DiagonalRepresentation.lean) | 10 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/UtilityRepresentation](ProducerConsumerSurplus/ClassicalDemand/UtilityRepresentation.lean) | 25 | Attributed local prerequisite; see third-party notices |
| [ConsumerDemand/ConsumerProblem](ProducerConsumerSurplus/ConsumerDemand/ConsumerProblem.lean) | 10 | Attributed local prerequisite; see third-party notices |
| [ConsumerDemand/CorrespondenceMaximum](ProducerConsumerSurplus/ConsumerDemand/CorrespondenceMaximum.lean) | 13 | Attributed local prerequisite; see third-party notices |
| [ConsumerDemand/BudgetContinuity](ProducerConsumerSurplus/ConsumerDemand/BudgetContinuity.lean) | 13 | Attributed local prerequisite; see third-party notices |
| [ConsumerDemand/IndirectUtility](ProducerConsumerSurplus/ConsumerDemand/IndirectUtility.lean) | 10 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/UMPBasic](ProducerConsumerSurplus/ClassicalDemand/UMPBasic.lean) | 34 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/ExpBasic](ProducerConsumerSurplus/ClassicalDemand/ExpBasic.lean) | 34 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/ExpContinuity](ProducerConsumerSurplus/ClassicalDemand/ExpContinuity.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/DemandCalculus](ProducerConsumerSurplus/ConsumerChoice/DemandCalculus.lean) | 7 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/Aggregation](ProducerConsumerSurplus/ConsumerChoice/Aggregation.lean) | 14 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/WeakAxiom](ProducerConsumerSurplus/ConsumerChoice/WeakAxiom.lean) | 12 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/MatrixDefiniteness](ProducerConsumerSurplus/ConsumerChoice/MatrixDefiniteness.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/Slutsky](ProducerConsumerSurplus/ConsumerChoice/Slutsky.lean) | 16 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/RelationsBasic](ProducerConsumerSurplus/ClassicalDemand/RelationsBasic.lean) | 23 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/IntegrabilityBasic](ProducerConsumerSurplus/ClassicalDemand/IntegrabilityBasic.lean) | 17 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/WelfareBasic](ProducerConsumerSurplus/ClassicalDemand/WelfareBasic.lean) | 22 | Attributed local prerequisite; see third-party notices |
| [Supply](ProducerConsumerSurplus/Supply.lean) | 5 | Proposition 12.2, intermediate supply, and Proposition 12.10(a) |
| [CountableExceptions](ProducerConsumerSurplus/CountableExceptions.lean) | 6 | Countable exceptional supply and Hicksian quantity fibers |
| [MultivaluedDemand](ProducerConsumerSurplus/MultivaluedDemand.lean) | 11 | Complete explicit construction for Problem 12.4 |
| [SurplusIntegrals](ProducerConsumerSurplus/SurplusIntegrals.lean) | 8 | Signed integrals, finite aggregation, selection independence and analytic FTC |
| [Variations](ProducerConsumerSurplus/Variations.lean) | 9 | Definition 12.8, Proposition 12.9, zero income, uniqueness and signs |

From this directory, run the standard build and proof audit.

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```

The unchanged verifier freshly elaborates all listed sources and audits every named
declaration. It rejects proof placeholders, unapproved axioms and warnings. The source
inventory separately records whether each textbook obligation has been completed.
