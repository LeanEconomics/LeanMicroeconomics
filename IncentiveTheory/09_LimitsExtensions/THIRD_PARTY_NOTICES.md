# Third-party notices

Original code and documentation are released under Apache 2.0; see `LICENSE`.
Lean, Mathlib and their dependencies retain their upstream licenses.

The verifier and its tests are copied from LeanEconomics/DynamicProgramming,
commit `d39805f553dfb9619271b32bbf858d3162ca7e4e`,
`RecursiveMethods/DeterministicDP/scripts/`, under Apache 2.0. Copyright and
attribution belong to their original contributors. The Lake configuration, dependency
pins and CI conventions follow the same repository.

It depends, through Lake `path` requirements, on `IncentivesRentExtraction`,
`IncentivesMoralHazardConstraints`, `IncentivesNonVerifiability` and `IncentivesMixedModels`.
Their results are imported, not copied; their notices apply to them.

Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent Model*
(draft of 6 February 2001), is cited by page and item of that draft.
 Its text and figures are not distributed. The local copy is excluded from version control.

Original formalization is developed with Claude Code under the user's direction;
mathematical coverage and verification status are recorded separately.
