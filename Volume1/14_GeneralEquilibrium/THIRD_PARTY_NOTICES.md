# Attributed local sources

The chapter remains an independent Lake package. All source copies are included
in its fresh elaboration and axiom audit; their source bodies are checked by the
root consistency audit after declared namespace/import substitutions.

- `Consumer/Prerequisites`, `BudgetSets`, `ConsumerProblem`, `CorrespondenceMaximum`,
  `BudgetContinuity`, and `IndirectUtility` are full local copies of the corresponding
  Chapter 3 modules at `7c3d95a251897b82025e82046b896ea5808e1e04`.
- `ProductionAggregationTopology` is a full local copy of Chapter 13's
  `CorrespondenceAggregation` at `b56b88880da7dbd3f63473c45e5674ce0a554405`.
- `ProductionRecession` adapts selected Chapter 9 results from `Recession`,
  `ProductionProperties`, and `ClassicalDemand/DualitySupport` at
  `7c3d95a251897b82025e82046b896ea5808e1e04`. `ProductionSupply` adapts the
  local upper-section bound from Chapter 9's `ProfitContinuity` at that revision.
  These selected/adapted proofs are not counted as whole-module copies.
- The five fixed-point source modules and their separate fingerprints remain
  documented in `fixed-point-provenance.json` and the existing provenance files.

`ProductionExcessDemand` bridges these ingredients to the existing Chapter 14
economy, ownership, endogenous wealth and equilibrium definitions. The positive-profit
witness is native Chapter 14 work. All files retain the Apache 2.0 headers.
