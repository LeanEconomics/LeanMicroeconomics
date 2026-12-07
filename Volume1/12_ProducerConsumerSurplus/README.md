# Producer and Consumer Surplus

Formalization of Kreps, *Microeconomic Foundations I*, Chapter 12,
“Producer and Consumer Surplus”, pp. 289–305.

This independent project uses the pinned Lean and Mathlib `v4.34.0` environment.
It covers all numbered results and Problems 12.1–12.5. Producer results derive
attainment and continuity from closedness, nonemptiness and the Chapter 9 recession
condition. Consumer results use continuous, locally insatiable utility. The envelope
and regional surplus results require uniqueness only of the relevant good's quantity,
not the entire bundle. Both price-change directions, equal endpoints and income zero
are included where the source permits them. The differentiable Slutsky comparison
uses positive income, as required for its open income neighborhood.

The [source map](docs/source-map.md) records each numbered result, example and problem.
Schematic figures have concrete illustrative realizations; their chosen numeric
formulas are not represented as formulas printed in the book. Consumer seller surplus
uses endowment-dependent income and retains the EV/CV distinction. The factor-price
example distinguishes fixed-input-price profit changes from joint-price experiments.

The library contains 133 chapter-specific theorems and 654 attributed
prerequisite theorems across 62 modules. See the
[third-party notices](THIRD_PARTY_NOTICES.md) for all 47 copied modules.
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
| [Production/Basic](ProducerConsumerSurplus/Production/Basic.lean) | 24 | Attributed local prerequisite; see third-party notices |
| [Production/Profit](ProducerConsumerSurplus/Production/Profit.lean) | 30 | Attributed local prerequisite; see third-party notices |
| [Production/ProductionProperties](ProducerConsumerSurplus/Production/ProductionProperties.lean) | 17 | Attributed local prerequisite; see third-party notices |
| [Production/SupplySymmetry](ProducerConsumerSurplus/Production/SupplySymmetry.lean) | 14 | Attributed local prerequisite; see third-party notices |
| [Production/Recession](ProducerConsumerSurplus/Production/Recession.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [Production/FiniteProductionData](ProducerConsumerSurplus/Production/FiniteProductionData.lean) | 13 | Attributed local prerequisite; see third-party notices |
| [Production/ProfitExistence](ProducerConsumerSurplus/Production/ProfitExistence.lean) | 7 | Attributed local prerequisite; see third-party notices |
| [Production/ProfitContinuity](ProducerConsumerSurplus/Production/ProfitContinuity.lean) | 7 | Attributed local prerequisite; see third-party notices |
| [Variations](ProducerConsumerSurplus/Variations.lean) | 9 | Definition 12.8, Proposition 12.9, zero income, uniqueness and signs |
| [RegionalNormality](ProducerConsumerSurplus/RegionalNormality.lean) | 6 | Regional demand definitions, singleton bridges and full Lemma 12.14 |
| [SurplusIntegrals](ProducerConsumerSurplus/SurplusIntegrals.lean) | 9 | Signed integrals, finite aggregation, selection independence and analytic FTC |
| [HicksianIntegrals](ProducerConsumerSurplus/HicksianIntegrals.lean) | 10 | Primitive-assumption Proposition 12.10(d) and Corollary 12.11 |
| [NoIncomeEffects](ProducerConsumerSurplus/NoIncomeEffects.lean) | 8 | Problem 12.5, primitive selection existence and no-income-effect equality |
| [QuantityContinuity](ProducerConsumerSurplus/QuantityContinuity.lean) | 8 | Projected continuity and Proposition 12.10(c) |
| [ProducerEnvelope](ProducerConsumerSurplus/ProducerEnvelope.lean) | 12 | Assumption 12.1, Proposition 12.3, Corollaries 12.4/12.6 and Problem 12.1 |
| [SupplyGeometry](ProducerConsumerSurplus/SupplyGeometry.lean) | 16 | Concrete technologies for every Figure 12.2 geometry and its excluded case |
| [FactorPriceExample](ProducerConsumerSurplus/FactorPriceExample.lean) | 13 | Fixed/joint factor-price experiments and illustrative Figure 12.1 areas |
| [MultivaluedDemand](ProducerConsumerSurplus/MultivaluedDemand.lean) | 11 | Complete explicit construction for Problem 12.4 |
| [ProjectedSlutsky](ProducerConsumerSurplus/ProjectedSlutsky.lean) | 8 | Global inferiority, scalar Slutsky equation and normal-good slope order |
| [SellerBuyerSurplus](ProducerConsumerSurplus/SellerBuyerSurplus.lean) | 8 | Problem 12.3: endowed consumer sellers and firm input buyers |
| [SurplusBounds](ProducerConsumerSurplus/SurplusBounds.lean) | 4 | Figure 12.3 and full regional Proposition 12.15 |

From this directory, run the standard build and proof audit.

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```

The unchanged verifier freshly elaborates all listed sources and audits every named
declaration. It rejects proof placeholders, unapproved axioms and warnings. The source
inventory separately records whether each textbook obligation has been completed.
