# Competitive Firms

Work in progress for Kreps, *Microeconomic Foundations I*, Chapter 9,
“Competitive and Profit-Maximizing Firms”, pp. 197–232.

This independent project uses the pinned Lean and Mathlib `v4.34.0` environment.
Its chapter-specific modules establish the production properties 9.1–9.6, the law
of supply 9.12–9.13, the exact production-data criterion 9.10, the closed convex
free-disposal hull and minimality parts of 9.11, cost properties 9.24a–f, the
singleton-to-derivative implication in 9.24j, nesting result 9.25 and Problem 9.6.
The [source map](docs/source-map.md) records the remaining obligations.

The checkpoint passed the full build, fresh source elaboration and all 869 declaration
axiom audits. All 14 verifier regression tests passed.

The library currently contains 37 chapter-specific theorems and 603 attributed
prerequisite theorems across 44 modules. These totals describe the implemented
checkpoint. They do not establish complete coverage of Chapter 9.
See [third-party notices](THIRD_PARTY_NOTICES.md) for all 41 copied modules.

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](CompetitiveFirms/Basic.lean) | 24 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/AppendixMC](CompetitiveFirms/ClassicalDemand/AppendixMC.lean) | 29 | Attributed local prerequisite; see third-party notices |
| [Consumer/Prerequisites](CompetitiveFirms/Consumer/Prerequisites.lean) | 1 | Attributed local prerequisite; see third-party notices |
| [Consumer/BudgetSets](CompetitiveFirms/Consumer/BudgetSets.lean) | 13 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/Commodities](CompetitiveFirms/ConsumerChoice/Commodities.lean) | 10 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/WalrasianBudget](CompetitiveFirms/ConsumerChoice/WalrasianBudget.lean) | 15 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/DemandBasics](CompetitiveFirms/ConsumerChoice/DemandBasics.lean) | 20 | Attributed local prerequisite; see third-party notices |
| [Preference/Basic](CompetitiveFirms/Preference/Basic.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/Basic](CompetitiveFirms/ClassicalDemand/Basic.lean) | 18 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/AppendixMA](CompetitiveFirms/ConsumerChoice/AppendixMA.lean) | 12 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/DualitySupport](CompetitiveFirms/ClassicalDemand/DualitySupport.lean) | 35 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/PrefProperties](CompetitiveFirms/ClassicalDemand/PrefProperties.lean) | 16 | Attributed local prerequisite; see third-party notices |
| [Preference/StrictPreference](CompetitiveFirms/Preference/StrictPreference.lean) | 12 | Attributed local prerequisite; see third-party notices |
| [Preference/CountableUtility](CompetitiveFirms/Preference/CountableUtility.lean) | 10 | Attributed local prerequisite; see third-party notices |
| [Preference/ContinuousPreference](CompetitiveFirms/Preference/ContinuousPreference.lean) | 10 | Attributed local prerequisite; see third-party notices |
| [Preference/OrthantRepresentation](CompetitiveFirms/Preference/OrthantRepresentation.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [Preference/Monotonicity](CompetitiveFirms/Preference/Monotonicity.lean) | 17 | Attributed local prerequisite; see third-party notices |
| [Preference/Lexicographic](CompetitiveFirms/Preference/Lexicographic.lean) | 3 | Attributed local prerequisite; see third-party notices |
| [Preference/ContinuousUtility](CompetitiveFirms/Preference/ContinuousUtility.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [Preference/DensePreferenceRanks](CompetitiveFirms/Preference/DensePreferenceRanks.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [Preference/RankCutUtility](CompetitiveFirms/Preference/RankCutUtility.lean) | 13 | Attributed local prerequisite; see third-party notices |
| [Preference/GeneralContinuousRepresentation](CompetitiveFirms/Preference/GeneralContinuousRepresentation.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [Preference/DiagonalBounds](CompetitiveFirms/Preference/DiagonalBounds.lean) | 8 | Attributed local prerequisite; see third-party notices |
| [Preference/DiagonalRepresentation](CompetitiveFirms/Preference/DiagonalRepresentation.lean) | 10 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/UtilityRepresentation](CompetitiveFirms/ClassicalDemand/UtilityRepresentation.lean) | 25 | Attributed local prerequisite; see third-party notices |
| [Consumer/ConsumerProblem](CompetitiveFirms/Consumer/ConsumerProblem.lean) | 10 | Attributed local prerequisite; see third-party notices |
| [Consumer/CorrespondenceMaximum](CompetitiveFirms/Consumer/CorrespondenceMaximum.lean) | 13 | Attributed local prerequisite; see third-party notices |
| [Consumer/BudgetContinuity](CompetitiveFirms/Consumer/BudgetContinuity.lean) | 13 | Attributed local prerequisite; see third-party notices |
| [Consumer/IndirectUtility](CompetitiveFirms/Consumer/IndirectUtility.lean) | 10 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/UMPBasic](CompetitiveFirms/ClassicalDemand/UMPBasic.lean) | 34 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/ExpBasic](CompetitiveFirms/ClassicalDemand/ExpBasic.lean) | 34 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/DemandCalculus](CompetitiveFirms/ConsumerChoice/DemandCalculus.lean) | 7 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/Aggregation](CompetitiveFirms/ConsumerChoice/Aggregation.lean) | 14 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/WeakAxiom](CompetitiveFirms/ConsumerChoice/WeakAxiom.lean) | 12 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/MatrixDefiniteness](CompetitiveFirms/ConsumerChoice/MatrixDefiniteness.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [ConsumerChoice/Slutsky](CompetitiveFirms/ConsumerChoice/Slutsky.lean) | 16 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/RelationsBasic](CompetitiveFirms/ClassicalDemand/RelationsBasic.lean) | 23 | Attributed local prerequisite; see third-party notices |
| [Profit](CompetitiveFirms/Profit.lean) | 30 | Attributed local prerequisite; see third-party notices |
| [ProfitFOC](CompetitiveFirms/ProfitFOC.lean) | 10 | Attributed local prerequisite; see third-party notices |
| [Cost](CompetitiveFirms/Cost.lean) | 32 | Attributed local prerequisite; see third-party notices |
| [ProductionProperties](CompetitiveFirms/ProductionProperties.lean) | 14 | Kreps 9.1–9.6, 9.12–9.13; scale conventions and strict combination condition |
| [FiniteProductionData](CompetitiveFirms/FiniteProductionData.lean) | 13 | Kreps 9.10; convex disposal hull parts of 9.11; definition 9.15; Problem 9.6 |
| [InputCosts](CompetitiveFirms/InputCosts.lean) | 10 | Kreps 9.24a–f, one direction of 9.24j, and 9.25 |
| [SupplySymmetry](CompetitiveFirms/SupplySymmetry.lean) | 14 | Attributed local prerequisite; see third-party notices |

From this directory, run the standard build and proof audit.

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```

The audit checks every implemented declaration and rejects proof placeholders,
unapproved axioms and warnings. The source inventory separately records coverage.
