# Third-party notices

Original code and documentation are released under Apache 2.0; see `LICENSE`.
Lean, Mathlib and their dependencies retain their upstream licenses.

The verifier and its tests are unchanged copies from LeanEconomics/DynamicProgramming,
commit `d39805f553dfb9619271b32bbf858d3162ca7e4e`,
`RecursiveMethods/DeterministicDP/scripts/`, through Kreps Chapter 6. Copyright and
attribution belong to their original contributors. The pinned Lake configuration and
dependency manifest follow the same baseline.

David M. Kreps, *Microeconomic Foundations I: Choice and Competitive Markets*,
Princeton University Press, ISBN 978-0-691-15583-8, is cited by printed page and result.
The textbook and figures are not distributed. Original formalization was developed
with OpenAI Codex under the user's direction.

The following complete local copies originate at repository commit `1d3b13b`.
Copyright, license and theorem documentation are retained. The namespace roots
`MWG.ClassicalDemand`, `MWG.ConsumerChoice`, `Kreps.ConsumerDemand` and
`Kreps.PreferenceProperties` become, respectively,
`Kreps.ClassicDemandTheory.ClassicalDemand`, `.ConsumerChoice`, `.ConsumerDemand`
and `.PreferenceProperties`, with matching local module imports. Additional module
attribution and line wrapping do not alter the proofs.

| Local module | Original repository path |
| --- | --- |
| [ClassicDemandTheory/ConsumerDemand/Prerequisites.lean](ClassicDemandTheory/ConsumerDemand/Prerequisites.lean) | `Volume1/03_ConsumerDemand/ConsumerDemand/Prerequisites.lean` |
| [ClassicDemandTheory/ConsumerDemand/BudgetSets.lean](ClassicDemandTheory/ConsumerDemand/BudgetSets.lean) | `Volume1/03_ConsumerDemand/ConsumerDemand/BudgetSets.lean` |
| [ClassicDemandTheory/ConsumerChoice/Commodities.lean](ClassicDemandTheory/ConsumerChoice/Commodities.lean) | `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Commodities.lean` |
| [ClassicDemandTheory/ConsumerChoice/WalrasianBudget.lean](ClassicDemandTheory/ConsumerChoice/WalrasianBudget.lean) | `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/WalrasianBudget.lean` |
| [ClassicDemandTheory/ConsumerChoice/DemandBasics.lean](ClassicDemandTheory/ConsumerChoice/DemandBasics.lean) | `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/DemandBasics.lean` |
| [ClassicDemandTheory/PreferenceProperties/Basic.lean](ClassicDemandTheory/PreferenceProperties/Basic.lean) | `Volume1/02_PreferenceProperties/PreferenceProperties/Basic.lean` |
| [ClassicDemandTheory/ClassicalDemand/Basic.lean](ClassicDemandTheory/ClassicalDemand/Basic.lean) | `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/Basic.lean` |
| [ClassicDemandTheory/ConsumerChoice/AppendixMA.lean](ClassicDemandTheory/ConsumerChoice/AppendixMA.lean) | `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/AppendixMA.lean` |
| [ClassicDemandTheory/ClassicalDemand/DualitySupport.lean](ClassicDemandTheory/ClassicalDemand/DualitySupport.lean) | `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/DualitySupport.lean` |
| [ClassicDemandTheory/ClassicalDemand/PrefProperties.lean](ClassicDemandTheory/ClassicalDemand/PrefProperties.lean) | `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/PrefProperties.lean` |
| [ClassicDemandTheory/ClassicalDemand/AppendixMC.lean](ClassicDemandTheory/ClassicalDemand/AppendixMC.lean) | `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/AppendixMC.lean` |
| [ClassicDemandTheory/PreferenceProperties/StrictPreference.lean](ClassicDemandTheory/PreferenceProperties/StrictPreference.lean) | `Volume1/02_PreferenceProperties/PreferenceProperties/StrictPreference.lean` |
| [ClassicDemandTheory/PreferenceProperties/CountableUtility.lean](ClassicDemandTheory/PreferenceProperties/CountableUtility.lean) | `Volume1/02_PreferenceProperties/PreferenceProperties/CountableUtility.lean` |
| [ClassicDemandTheory/PreferenceProperties/ContinuousPreference.lean](ClassicDemandTheory/PreferenceProperties/ContinuousPreference.lean) | `Volume1/02_PreferenceProperties/PreferenceProperties/ContinuousPreference.lean` |
| [ClassicDemandTheory/PreferenceProperties/OrthantRepresentation.lean](ClassicDemandTheory/PreferenceProperties/OrthantRepresentation.lean) | `Volume1/02_PreferenceProperties/PreferenceProperties/OrthantRepresentation.lean` |
| [ClassicDemandTheory/PreferenceProperties/Monotonicity.lean](ClassicDemandTheory/PreferenceProperties/Monotonicity.lean) | `Volume1/02_PreferenceProperties/PreferenceProperties/Monotonicity.lean` |
| [ClassicDemandTheory/PreferenceProperties/Lexicographic.lean](ClassicDemandTheory/PreferenceProperties/Lexicographic.lean) | `Volume1/02_PreferenceProperties/PreferenceProperties/Lexicographic.lean` |
| [ClassicDemandTheory/PreferenceProperties/ContinuousUtility.lean](ClassicDemandTheory/PreferenceProperties/ContinuousUtility.lean) | `Volume1/02_PreferenceProperties/PreferenceProperties/ContinuousUtility.lean` |
| [ClassicDemandTheory/PreferenceProperties/DensePreferenceRanks.lean](ClassicDemandTheory/PreferenceProperties/DensePreferenceRanks.lean) | `Volume1/02_PreferenceProperties/PreferenceProperties/DensePreferenceRanks.lean` |
| [ClassicDemandTheory/PreferenceProperties/RankCutUtility.lean](ClassicDemandTheory/PreferenceProperties/RankCutUtility.lean) | `Volume1/02_PreferenceProperties/PreferenceProperties/RankCutUtility.lean` |
| [ClassicDemandTheory/PreferenceProperties/GeneralContinuousRepresentation.lean](ClassicDemandTheory/PreferenceProperties/GeneralContinuousRepresentation.lean) | `Volume1/02_PreferenceProperties/PreferenceProperties/GeneralContinuousRepresentation.lean` |
| [ClassicDemandTheory/PreferenceProperties/DiagonalBounds.lean](ClassicDemandTheory/PreferenceProperties/DiagonalBounds.lean) | `Volume1/02_PreferenceProperties/PreferenceProperties/DiagonalBounds.lean` |
| [ClassicDemandTheory/PreferenceProperties/DiagonalRepresentation.lean](ClassicDemandTheory/PreferenceProperties/DiagonalRepresentation.lean) | `Volume1/02_PreferenceProperties/PreferenceProperties/DiagonalRepresentation.lean` |
| [ClassicDemandTheory/ClassicalDemand/UtilityRepresentation.lean](ClassicDemandTheory/ClassicalDemand/UtilityRepresentation.lean) | `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/UtilityRepresentation.lean` |
| [ClassicDemandTheory/ConsumerDemand/ConsumerProblem.lean](ClassicDemandTheory/ConsumerDemand/ConsumerProblem.lean) | `Volume1/03_ConsumerDemand/ConsumerDemand/ConsumerProblem.lean` |
| [ClassicDemandTheory/ConsumerDemand/CorrespondenceMaximum.lean](ClassicDemandTheory/ConsumerDemand/CorrespondenceMaximum.lean) | `Volume1/03_ConsumerDemand/ConsumerDemand/CorrespondenceMaximum.lean` |
| [ClassicDemandTheory/ConsumerDemand/BudgetContinuity.lean](ClassicDemandTheory/ConsumerDemand/BudgetContinuity.lean) | `Volume1/03_ConsumerDemand/ConsumerDemand/BudgetContinuity.lean` |
| [ClassicDemandTheory/ConsumerDemand/IndirectUtility.lean](ClassicDemandTheory/ConsumerDemand/IndirectUtility.lean) | `Volume1/03_ConsumerDemand/ConsumerDemand/IndirectUtility.lean` |
| [ClassicDemandTheory/ClassicalDemand/UMPBasic.lean](ClassicDemandTheory/ClassicalDemand/UMPBasic.lean) | `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/UMPBasic.lean` |
| [ClassicDemandTheory/ClassicalDemand/ExpBasic.lean](ClassicDemandTheory/ClassicalDemand/ExpBasic.lean) | `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/ExpBasic.lean` |
| [ClassicDemandTheory/ConsumerChoice/DemandCalculus.lean](ClassicDemandTheory/ConsumerChoice/DemandCalculus.lean) | `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/DemandCalculus.lean` |
| [ClassicDemandTheory/ConsumerChoice/Aggregation.lean](ClassicDemandTheory/ConsumerChoice/Aggregation.lean) | `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Aggregation.lean` |
| [ClassicDemandTheory/ConsumerChoice/WeakAxiom.lean](ClassicDemandTheory/ConsumerChoice/WeakAxiom.lean) | `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/WeakAxiom.lean` |
| [ClassicDemandTheory/ConsumerChoice/MatrixDefiniteness.lean](ClassicDemandTheory/ConsumerChoice/MatrixDefiniteness.lean) | `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/MatrixDefiniteness.lean` |
| [ClassicDemandTheory/ConsumerChoice/Slutsky.lean](ClassicDemandTheory/ConsumerChoice/Slutsky.lean) | `MicroeconomicTheory/02_ConsumerChoice/MWGConsumerChoice/Slutsky.lean` |
| [ClassicDemandTheory/ClassicalDemand/RelationsBasic.lean](ClassicDemandTheory/ClassicalDemand/RelationsBasic.lean) | `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/RelationsBasic.lean` |
| [ClassicDemandTheory/ClassicalDemand/AppendixME.lean](ClassicDemandTheory/ClassicalDemand/AppendixME.lean) | `MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/AppendixME.lean` |

`NonconvexEnvelope.lean` additionally copies the five named proofs
`dot_nonneg_of_nonneg`, `bddBelow_of_subset_nonneg`, `vcost_mono`,
`supportFn_hasFDerivAt_of_compact` and `vcost_shephard` from
`MicroeconomicTheory/05_Production/MWGProduction/Cost.lean` at `1d3b13b`.
Imports and namespace references are adapted to the local classical-demand objects.
This is a selected-proof reuse, not a whole-module copy.

The proofs of local demand identities, derivative negativity and symmetry adapt the
chain-rule and directional-derivative arguments in
`MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/RelationsBasic.lean`.
They replace the global uniqueness/strict-convexity assumptions by the actual local
singleton hypotheses and use the nonconvex envelope theorem. Their conclusions and
hypotheses are documented in the chapter source map.


## Chapter 10 recovery foundations

The following additional whole-module copies originate at commit `5fcb2da`.
The namespace `Kreps.ExpenditureMinimization` becomes
`Kreps.ClassicDemandTheory.Expenditure`, with matching local module imports.
Its existing `ClassicalDemand`, `ConsumerChoice`, `ConsumerDemand` and
`PreferenceProperties` subnamespaces map directly to this package's established
subnamespaces, preserving one set of underlying consumption and demand definitions.
Copyright, proof bodies and original module documentation are retained; added
attribution and line wrapping do not alter the proofs.

| Local module | Original repository path |
| --- | --- |
| [ClassicDemandTheory/ClassicalDemand/ExpContinuity.lean](ClassicDemandTheory/ClassicalDemand/ExpContinuity.lean) | `Volume1/10_ExpenditureMinimization/ExpenditureMinimization/ClassicalDemand/ExpContinuity.lean` |
| [ClassicDemandTheory/Expenditure/Basic.lean](ClassicDemandTheory/Expenditure/Basic.lean) | `Volume1/10_ExpenditureMinimization/ExpenditureMinimization/Basic.lean` |
| [ClassicDemandTheory/Expenditure/ComprehensiveHull.lean](ClassicDemandTheory/Expenditure/ComprehensiveHull.lean) | `Volume1/10_ExpenditureMinimization/ExpenditureMinimization/ComprehensiveHull.lean` |
| [ClassicDemandTheory/Expenditure/CostSupport.lean](ClassicDemandTheory/Expenditure/CostSupport.lean) | `Volume1/10_ExpenditureMinimization/ExpenditureMinimization/CostSupport.lean` |
| [ClassicDemandTheory/Expenditure/Recovery.lean](ClassicDemandTheory/Expenditure/Recovery.lean) | `Volume1/10_ExpenditureMinimization/ExpenditureMinimization/Recovery.lean` |
| [ClassicDemandTheory/Expenditure/HullUtility.lean](ClassicDemandTheory/Expenditure/HullUtility.lean) | `Volume1/10_ExpenditureMinimization/ExpenditureMinimization/HullUtility.lean` |
| [ClassicDemandTheory/Expenditure/ClosedHull.lean](ClassicDemandTheory/Expenditure/ClosedHull.lean) | `Volume1/10_ExpenditureMinimization/ExpenditureMinimization/ClosedHull.lean` |
| [ClassicDemandTheory/Expenditure/UtilityRecovery.lean](ClassicDemandTheory/Expenditure/UtilityRecovery.lean) | `Volume1/10_ExpenditureMinimization/ExpenditureMinimization/UtilityRecovery.lean` |

The new boundary-continuity and quasiconvexity arguments in `IndirectProperties`
adapt the corresponding `ClassicalDemand.UMPBasic` proofs, extending their strictly
positive income domain to include zero. `IndirectRecovery` applies the actual
Chapter 10 closed-hull and attained-utility construction rather than postulating it.


## Candidate recovery and revealed-preference additions

Six further whole-module Chapter 10 copies originate at commit `5fcb2da`, with the
same namespace transformation described above. Two Chapter 4 copies originate at
commit `1d3b13b`; `Kreps.RevealedPreference` becomes
`Kreps.ClassicDemandTheory.RevealedPreference`. They preserve the original finite
chain and cost-matrix GARP definitions.

| Local module | Original repository path |
| --- | --- |
| [ClassicDemandTheory/ClassicalDemand/IntegrabilityBasic.lean](ClassicDemandTheory/ClassicalDemand/IntegrabilityBasic.lean) | `Volume1/10_ExpenditureMinimization/ExpenditureMinimization/ClassicalDemand/IntegrabilityBasic.lean` |
| [ClassicDemandTheory/Expenditure/CandidateExpenditure.lean](ClassicDemandTheory/Expenditure/CandidateExpenditure.lean) | `Volume1/10_ExpenditureMinimization/ExpenditureMinimization/CandidateExpenditure.lean` |
| [ClassicDemandTheory/Expenditure/CandidateUtility.lean](ClassicDemandTheory/Expenditure/CandidateUtility.lean) | `Volume1/10_ExpenditureMinimization/ExpenditureMinimization/CandidateUtility.lean` |
| [ClassicDemandTheory/Expenditure/Shephard.lean](ClassicDemandTheory/Expenditure/Shephard.lean) | `Volume1/10_ExpenditureMinimization/ExpenditureMinimization/Shephard.lean` |
| [ClassicDemandTheory/Expenditure/DemandContinuity.lean](ClassicDemandTheory/Expenditure/DemandContinuity.lean) | `Volume1/10_ExpenditureMinimization/ExpenditureMinimization/DemandContinuity.lean` |
| [ClassicDemandTheory/Expenditure/JacksonRecovery.lean](ClassicDemandTheory/Expenditure/JacksonRecovery.lean) | `Volume1/10_ExpenditureMinimization/ExpenditureMinimization/JacksonRecovery.lean` |
| [ClassicDemandTheory/RevealedPreference/Basic.lean](ClassicDemandTheory/RevealedPreference/Basic.lean) | `Volume1/04_RevealedPreference/RevealedPreference/Basic.lean` |
| [ClassicDemandTheory/RevealedPreference/RevealedChains.lean](ClassicDemandTheory/RevealedPreference/RevealedChains.lean) | `Volume1/04_RevealedPreference/RevealedPreference/RevealedChains.lean` |

`CandidateInverse` derives every expenditure hypothesis from the primitive candidate
indirect utility before using the Chapter 10 construction. `RevealedDemand` connects
its demand-system definitions to the existing Chapter 4 matrix condition and MWG
WARP/Slutsky theorem. `LocalDemandContinuity` uses the existing Chapter 3 upper
hemicontinuity theorem through an explicit ambient/subtype bridge. The envelope
support, within-domain, budget-repair and coordinate-formula modules are original
proofs developed cooperatively with OpenAI Codex under the user's direction.

`LiteralLogDemand` adapts only the names of the two scalar logarithmic tangent
proofs `log_sub_log_le_tangent` and `log_sub_log_lt_tangent` from
`Volume1/03_ConsumerDemand/ConsumerDemand/LogarithmicSupport.lean` at revision
`e7354d5fea2ab59de2b0aab0e2970354c0d1f1e5`. They retain the Apache 2.0 license
and KrepsFoundations contributors attribution. These are selected proofs, not
additional whole-module copies. The ambient-domain optimizer and literal
income/second-price examples are new.

`HessianConcavity` includes selected excerpts from
`MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/AppendixMJ.lean`
(`hessianMatrix`, `hessianMatrix_quad`, `mj_line_second_deriv`,
`mj_line_deriv_eventually`) and `AppendixMCHessian.lean`
(`mc_line_second_deriv_at`, `mc_eventually_gt_of_quad_pos`, `theorem_M_C_2`,
`theorem_M_C_2_strict`) at revision
`9fa10bffa67d6e9286dd41d9274a5539799bb1f7`. The Apache 2.0 license and
KrepsFoundations contributors attribution are preserved. These seven proofs and
one definition are selected excerpts, not whole-module copies. The C² wrappers
and nonconvex-domain counterexample are new.

The `Expenditure/ParabolicContours`, `Expenditure/FigureExpenditure` and
`Expenditure/FigureUtility` modules are attributed whole-file copies from Chapter
10. Their headers record the exact repository revision; `consistency/copies.json`
checks the declared namespace/import adaptations. They realize the book's
qualitative Figure 10.2 without reproducing the printed figure.
