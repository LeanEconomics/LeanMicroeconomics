# Competitive Firms

Formalization of Kreps, *Microeconomic Foundations I*, Chapter 9,
“Competitive and Profit-Maximizing Firms”, pp. 197–232.

This independent project uses the pinned Lean and Mathlib `v4.34.0` environment.
All numbered Chapter 9 results, all 15 problems and the explicit mathematical
challenges have completed their source review and proof audit. The development covers production,
finite-data rationalization,
recession and profit existence, technology recovery, all-price support duality,
local profit differentiability, fixed-output costs and cost nesting. Local profit
finiteness is explicit where the printed differentiability proof requires it.
The [source map](docs/source-map.md) records exact coverage and remaining work,
including the precise scope of open-ended exercises and the documented source qualifications.

The checkpoint passed the full build, fresh source elaboration and all 1,165 declaration
axiom audits (890 theorems). All 14 verifier regression tests passed.

The library contains 265 chapter-specific theorems and 625 attributed
prerequisite theorems across 73 modules. The
[source map](docs/source-map.md) records the exact coverage and source qualifications;
open-ended exercises have the specific formal conclusions listed there.
See [third-party notices](THIRD_PARTY_NOTICES.md) for all 43 copied modules.

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](CompetitiveFirms/Basic.lean) | 24 | Attributed local prerequisite; see third-party notices |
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
| [ClassicalDemand/AppendixMC](CompetitiveFirms/ClassicalDemand/AppendixMC.lean) | 29 | Attributed local prerequisite; see third-party notices |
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
| [ProductionProperties](CompetitiveFirms/ProductionProperties.lean) | 17 | Kreps 9.1–9.6, 9.12–9.13; scale conventions and strict combination condition |
| [SupplySymmetry](CompetitiveFirms/SupplySymmetry.lean) | 14 | Attributed local prerequisite; see third-party notices |
| [Recession](CompetitiveFirms/Recession.lean) | 5 | Recession condition equivalent to finite positive-price profits |
| [FiniteProductionData](CompetitiveFirms/FiniteProductionData.lean) | 13 | Kreps 9.10–9.11; disposal hull geometry and minimality; Problem 9.6 |
| [ProfitExistence](CompetitiveFirms/ProfitExistence.lean) | 7 | Kreps 9.7; local attainment; compact generators; recession part of 9.11 |
| [ClassicalDemand/ExpContinuity](CompetitiveFirms/ClassicalDemand/ExpContinuity.lean) | 5 | Attributed local prerequisite; see third-party notices |
| [ClassicalDemand/IntegrabilityBasic](CompetitiveFirms/ClassicalDemand/IntegrabilityBasic.lean) | 17 | Attributed local prerequisite; see third-party notices |
| [ProfitContinuity](CompetitiveFirms/ProfitContinuity.lean) | 7 | Kreps 9.8–9.9; local finite profit continuity and bounded upper sections |
| [ProductionDuality](CompetitiveFirms/ProductionDuality.lean) | 15 | Kreps 9.15–9.19; extended profit and full subgradient-hull recovery |
| [CandidateProfit](CompetitiveFirms/CandidateProfit.lean) | 6 | Kreps 9.14; primitive convex homogeneous candidate representation |
| [ProfitFOC](CompetitiveFirms/ProfitFOC.lean) | 10 | Attributed local prerequisite; see third-party notices |
| [Cost](CompetitiveFirms/Cost.lean) | 32 | Attributed local prerequisite; see third-party notices |
| [InputCosts](CompetitiveFirms/InputCosts.lean) | 10 | Kreps 9.24a–f, singleton-to-derivative implication, and 9.25 |
| [CostDuality](CompetitiveFirms/CostDuality.lean) | 9 | Kreps 9.24h–i; comprehensive hull identification and cost representation |
| [ProfitEnvelope](CompetitiveFirms/ProfitEnvelope.lean) | 8 | Kreps 9.21–9.22; singleton continuity; local Berge (Problem 9.3) |
| [CostRegularity](CompetitiveFirms/CostRegularity.lean) | 5 | Kreps 9.24g,j; Berge, gradient, neighborhood equivalence and symmetry |
| [GeneralSupport](CompetitiveFirms/GeneralSupport.lean) | 5 | Kreps 9.20a–b; ordinary closed convex hull and compactness |
| [GlobalCandidate](CompetitiveFirms/GlobalCandidate.lean) | 3 | Kreps 9.20c; finite all-price support representation from separation |
| [InputGeometry](CompetitiveFirms/InputGeometry.lean) | 9 | Kreps 9.23a–e; signed input graph, geometry and continuity bridges |
| [InputGeometryExamples](CompetitiveFirms/InputGeometryExamples.lean) | 5 | All three negative claims of 9.23; Problem 9.11 |
| [VaryingOutputCosts](CompetitiveFirms/VaryingOutputCosts.lean) | 6 | Kreps 9.26; joint semicontinuity and argmin graph; Problems 9.13–9.14 |
| [JumpingInputCosts](CompetitiveFirms/JumpingInputCosts.lean) | 4 | Literal p. 227 closed-graph, nested-input, discontinuous-cost example |
| [LiteralTechnologyExamples](CompetitiveFirms/LiteralTechnologyExamples.lean) | 6 | Literal five-commodity and three-plan examples; Problem 9.1; shutdown criterion |
| [ProfitDomainExamples](CompetitiveFirms/ProfitDomainExamples.lean) | 18 | Profit-domain and nonattainment examples; see source map for exact claims |
| [ProfitDomainContinuity](CompetitiveFirms/ProfitDomainContinuity.lean) | 11 | Extended profit domains and continuity; see source map for exact claims |
| [SqrtProfitExample](CompetitiveFirms/SqrtProfitExample.lean) | 12 | The literal square-root technology; see source map for exact claims |
| [AdditiveProduction](CompetitiveFirms/AdditiveProduction.lean) | 9 | Additive production |
| [ProjectedSupply](CompetitiveFirms/ProjectedSupply.lean) | 2 | Continuity of projected supply |
| [UpperTechnologyRecession](CompetitiveFirms/UpperTechnologyRecession.lean) | 4 | The upper identified technology and recession |
| [SmoothCriteria](CompetitiveFirms/SmoothCriteria.lean) | 11 | Exact smooth profit and supply criteria, p. 222 |
| [InputData](CompetitiveFirms/InputData.lean) | 5 | Fixed-output input rationalization and identified-set bounds, p. 226 |
| [InputImprovement](CompetitiveFirms/InputImprovement.lean) | 8 | Nesting and exact local input/output improvement equivalence, p. 228 |
| [RecoveredContinuity](CompetitiveFirms/RecoveredContinuity.lean) | 8 | Recovered input continuity, nesting and both Appendix 4 sequential conditions |
| [ProductionFunctions](CompetitiveFirms/ProductionFunctions.lean) | 24 | Production functions: exact output-first encoding, recovery, geometry, profit and cost |
| [NortheastBoundary](CompetitiveFirms/NortheastBoundary.lean) | 13 | Efficient-segment price qualification, subgradients and nondifferentiability, p. 221 |

From this directory, run the standard build and proof audit.

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```

The audit checks every implemented declaration and rejects proof placeholders,
unapproved axioms and warnings. The source inventory separately records coverage.
