# Third-party notices

Original chapter-specific code and documentation are released under Apache 2.0.
Lean, Mathlib and their dependencies retain their upstream licenses.

The verifier and its tests retain the unchanged DynamicProgramming baseline recorded
in the root provenance file. The pinned project configuration follows the existing
Kreps chapter projects.

The 39 consumer prerequisites are attributed local copies from this repository at
commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`. The eight modules under `Production/`
are copied from Chapter 9 at published commit `1ebcd70`.
Imports and namespaces are adapted to the independent `ProducerConsumerSurplus` library.
Documentation attribution and line wrapping are added. Mathematical statements and
proofs are preserved. MWG modules retain their result names and source citations;
Chapter 12 results are identified separately in chapter-specific wrappers.

| Original module | Local module |
| --- | --- |
| `Volume1/03_ConsumerDemand/ConsumerDemand/Prerequisites.lean` | [ProducerConsumerSurplus/ConsumerDemand/Prerequisites.lean](ProducerConsumerSurplus/ConsumerDemand/Prerequisites.lean) |
| `Volume1/03_ConsumerDemand/ConsumerDemand/BudgetSets.lean` | [ProducerConsumerSurplus/ConsumerDemand/BudgetSets.lean](ProducerConsumerSurplus/ConsumerDemand/BudgetSets.lean) |
| `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Commodities.lean` | [ProducerConsumerSurplus/ConsumerChoice/Commodities.lean](ProducerConsumerSurplus/ConsumerChoice/Commodities.lean) |
| `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/WalrasianBudget.lean` | [ProducerConsumerSurplus/ConsumerChoice/WalrasianBudget.lean](ProducerConsumerSurplus/ConsumerChoice/WalrasianBudget.lean) |
| `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/DemandBasics.lean` | [ProducerConsumerSurplus/ConsumerChoice/DemandBasics.lean](ProducerConsumerSurplus/ConsumerChoice/DemandBasics.lean) |
| `Volume1/02_PreferenceProperties/PreferenceProperties/Basic.lean` | [ProducerConsumerSurplus/PreferenceProperties/Basic.lean](ProducerConsumerSurplus/PreferenceProperties/Basic.lean) |
| `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/Basic.lean` | [ProducerConsumerSurplus/ClassicalDemand/Basic.lean](ProducerConsumerSurplus/ClassicalDemand/Basic.lean) |
| `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/AppendixMA.lean` | [ProducerConsumerSurplus/ConsumerChoice/AppendixMA.lean](ProducerConsumerSurplus/ConsumerChoice/AppendixMA.lean) |
| `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/DualitySupport.lean` | [ProducerConsumerSurplus/ClassicalDemand/DualitySupport.lean](ProducerConsumerSurplus/ClassicalDemand/DualitySupport.lean) |
| `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/PrefProperties.lean` | [ProducerConsumerSurplus/ClassicalDemand/PrefProperties.lean](ProducerConsumerSurplus/ClassicalDemand/PrefProperties.lean) |
| `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/AppendixMC.lean` | [ProducerConsumerSurplus/ClassicalDemand/AppendixMC.lean](ProducerConsumerSurplus/ClassicalDemand/AppendixMC.lean) |
| `Volume1/02_PreferenceProperties/PreferenceProperties/StrictPreference.lean` | [ProducerConsumerSurplus/PreferenceProperties/StrictPreference.lean](ProducerConsumerSurplus/PreferenceProperties/StrictPreference.lean) |
| `Volume1/02_PreferenceProperties/PreferenceProperties/CountableUtility.lean` | [ProducerConsumerSurplus/PreferenceProperties/CountableUtility.lean](ProducerConsumerSurplus/PreferenceProperties/CountableUtility.lean) |
| `Volume1/02_PreferenceProperties/PreferenceProperties/ContinuousPreference.lean` | [ProducerConsumerSurplus/PreferenceProperties/ContinuousPreference.lean](ProducerConsumerSurplus/PreferenceProperties/ContinuousPreference.lean) |
| `Volume1/02_PreferenceProperties/PreferenceProperties/OrthantRepresentation.lean` | [ProducerConsumerSurplus/PreferenceProperties/OrthantRepresentation.lean](ProducerConsumerSurplus/PreferenceProperties/OrthantRepresentation.lean) |
| `Volume1/02_PreferenceProperties/PreferenceProperties/Monotonicity.lean` | [ProducerConsumerSurplus/PreferenceProperties/Monotonicity.lean](ProducerConsumerSurplus/PreferenceProperties/Monotonicity.lean) |
| `Volume1/02_PreferenceProperties/PreferenceProperties/Lexicographic.lean` | [ProducerConsumerSurplus/PreferenceProperties/Lexicographic.lean](ProducerConsumerSurplus/PreferenceProperties/Lexicographic.lean) |
| `Volume1/02_PreferenceProperties/PreferenceProperties/ContinuousUtility.lean` | [ProducerConsumerSurplus/PreferenceProperties/ContinuousUtility.lean](ProducerConsumerSurplus/PreferenceProperties/ContinuousUtility.lean) |
| `Volume1/02_PreferenceProperties/PreferenceProperties/DensePreferenceRanks.lean` | [ProducerConsumerSurplus/PreferenceProperties/DensePreferenceRanks.lean](ProducerConsumerSurplus/PreferenceProperties/DensePreferenceRanks.lean) |
| `Volume1/02_PreferenceProperties/PreferenceProperties/RankCutUtility.lean` | [ProducerConsumerSurplus/PreferenceProperties/RankCutUtility.lean](ProducerConsumerSurplus/PreferenceProperties/RankCutUtility.lean) |
| `Volume1/02_PreferenceProperties/PreferenceProperties/GeneralContinuousRepresentation.lean` | [ProducerConsumerSurplus/PreferenceProperties/GeneralContinuousRepresentation.lean](ProducerConsumerSurplus/PreferenceProperties/GeneralContinuousRepresentation.lean) |
| `Volume1/02_PreferenceProperties/PreferenceProperties/DiagonalBounds.lean` | [ProducerConsumerSurplus/PreferenceProperties/DiagonalBounds.lean](ProducerConsumerSurplus/PreferenceProperties/DiagonalBounds.lean) |
| `Volume1/02_PreferenceProperties/PreferenceProperties/DiagonalRepresentation.lean` | [ProducerConsumerSurplus/PreferenceProperties/DiagonalRepresentation.lean](ProducerConsumerSurplus/PreferenceProperties/DiagonalRepresentation.lean) |
| `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/UtilityRepresentation.lean` | [ProducerConsumerSurplus/ClassicalDemand/UtilityRepresentation.lean](ProducerConsumerSurplus/ClassicalDemand/UtilityRepresentation.lean) |
| `Volume1/03_ConsumerDemand/ConsumerDemand/ConsumerProblem.lean` | [ProducerConsumerSurplus/ConsumerDemand/ConsumerProblem.lean](ProducerConsumerSurplus/ConsumerDemand/ConsumerProblem.lean) |
| `Volume1/03_ConsumerDemand/ConsumerDemand/CorrespondenceMaximum.lean` | [ProducerConsumerSurplus/ConsumerDemand/CorrespondenceMaximum.lean](ProducerConsumerSurplus/ConsumerDemand/CorrespondenceMaximum.lean) |
| `Volume1/03_ConsumerDemand/ConsumerDemand/BudgetContinuity.lean` | [ProducerConsumerSurplus/ConsumerDemand/BudgetContinuity.lean](ProducerConsumerSurplus/ConsumerDemand/BudgetContinuity.lean) |
| `Volume1/03_ConsumerDemand/ConsumerDemand/IndirectUtility.lean` | [ProducerConsumerSurplus/ConsumerDemand/IndirectUtility.lean](ProducerConsumerSurplus/ConsumerDemand/IndirectUtility.lean) |
| `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/UMPBasic.lean` | [ProducerConsumerSurplus/ClassicalDemand/UMPBasic.lean](ProducerConsumerSurplus/ClassicalDemand/UMPBasic.lean) |
| `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/ExpBasic.lean` | [ProducerConsumerSurplus/ClassicalDemand/ExpBasic.lean](ProducerConsumerSurplus/ClassicalDemand/ExpBasic.lean) |
| `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/DemandCalculus.lean` | [ProducerConsumerSurplus/ConsumerChoice/DemandCalculus.lean](ProducerConsumerSurplus/ConsumerChoice/DemandCalculus.lean) |
| `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Aggregation.lean` | [ProducerConsumerSurplus/ConsumerChoice/Aggregation.lean](ProducerConsumerSurplus/ConsumerChoice/Aggregation.lean) |
| `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/WeakAxiom.lean` | [ProducerConsumerSurplus/ConsumerChoice/WeakAxiom.lean](ProducerConsumerSurplus/ConsumerChoice/WeakAxiom.lean) |
| `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/MatrixDefiniteness.lean` | [ProducerConsumerSurplus/ConsumerChoice/MatrixDefiniteness.lean](ProducerConsumerSurplus/ConsumerChoice/MatrixDefiniteness.lean) |
| `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Slutsky.lean` | [ProducerConsumerSurplus/ConsumerChoice/Slutsky.lean](ProducerConsumerSurplus/ConsumerChoice/Slutsky.lean) |
| `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/RelationsBasic.lean` | [ProducerConsumerSurplus/ClassicalDemand/RelationsBasic.lean](ProducerConsumerSurplus/ClassicalDemand/RelationsBasic.lean) |
| `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/ExpContinuity.lean` | [ProducerConsumerSurplus/ClassicalDemand/ExpContinuity.lean](ProducerConsumerSurplus/ClassicalDemand/ExpContinuity.lean) |
| `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/IntegrabilityBasic.lean` | [ProducerConsumerSurplus/ClassicalDemand/IntegrabilityBasic.lean](ProducerConsumerSurplus/ClassicalDemand/IntegrabilityBasic.lean) |
| `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/WelfareBasic.lean` | [ProducerConsumerSurplus/ClassicalDemand/WelfareBasic.lean](ProducerConsumerSurplus/ClassicalDemand/WelfareBasic.lean) |
| `Volume1/09_CompetitiveFirms/CompetitiveFirms/Basic.lean` | [ProducerConsumerSurplus/Production/Basic.lean](ProducerConsumerSurplus/Production/Basic.lean) |
| `Volume1/09_CompetitiveFirms/CompetitiveFirms/Profit.lean` | [ProducerConsumerSurplus/Production/Profit.lean](ProducerConsumerSurplus/Production/Profit.lean) |
| `Volume1/09_CompetitiveFirms/CompetitiveFirms/ProductionProperties.lean` | [ProducerConsumerSurplus/Production/ProductionProperties.lean](ProducerConsumerSurplus/Production/ProductionProperties.lean) |
| `Volume1/09_CompetitiveFirms/CompetitiveFirms/SupplySymmetry.lean` | [ProducerConsumerSurplus/Production/SupplySymmetry.lean](ProducerConsumerSurplus/Production/SupplySymmetry.lean) |
| `Volume1/09_CompetitiveFirms/CompetitiveFirms/Recession.lean` | [ProducerConsumerSurplus/Production/Recession.lean](ProducerConsumerSurplus/Production/Recession.lean) |
| `Volume1/09_CompetitiveFirms/CompetitiveFirms/FiniteProductionData.lean` | [ProducerConsumerSurplus/Production/FiniteProductionData.lean](ProducerConsumerSurplus/Production/FiniteProductionData.lean) |
| `Volume1/09_CompetitiveFirms/CompetitiveFirms/ProfitExistence.lean` | [ProducerConsumerSurplus/Production/ProfitExistence.lean](ProducerConsumerSurplus/Production/ProfitExistence.lean) |
| `Volume1/09_CompetitiveFirms/CompetitiveFirms/ProfitContinuity.lean` | [ProducerConsumerSurplus/Production/ProfitContinuity.lean](ProducerConsumerSurplus/Production/ProfitContinuity.lean) |

The projected continuity proof adapts the compact-envelope argument in Chapter 10
`DemandContinuity`, and the scalar Slutsky proof adapts Chapter 11
`LocalDemand.slutsky_equation_local`, both at commit `1ebcd70`. These are mathematical
adaptations to scalar projected quantities, not full source copies. Their module
documentation records that distinction.

The source book is cited by result and printed page. Its text and figures are not
included. The user set the project scope and conventions; AI assistance was used for
the Lean implementations and documentation. No endorsement or review by the book's
author, reference-repository maintainers or Mathlib contributors is implied.
