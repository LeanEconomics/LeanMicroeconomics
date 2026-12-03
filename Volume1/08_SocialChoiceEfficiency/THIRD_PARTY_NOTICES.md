# Third-party notices

Original code and documentation are released under Apache 2.0. See `LICENSE`.
Lean, Mathlib and their dependencies retain their upstream licenses.

The verifier and its tests are unchanged copies from LeanEconomics/DynamicProgramming,
commit `d39805f553dfb9619271b32bbf858d3162ca7e4e`,
`RecursiveMethods/DeterministicDP/scripts/`. The chapter follows its pinned Lake
configuration and independent-package verification conventions.

The following local prerequisites come from this repository at commit
`1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.

- `Basic.lean` and `StrictPreference.lean` copy Kreps Chapter 1's corresponding modules.
- `Aggregation.lean`, `Arrow.lean`, `Borda.lean`, `WeakRationality.lean` and
  `SinglePeaked.lean` copy the corresponding MWG Chapter 21 modules.
- `PreferenceRelations.lean` selects two general preference proofs and the Condorcet rank
  table from MWG Chapter 1's `PreferenceRelations.lean`.
- `SequentialDictatorship.lean` selects the sequential-dictatorship section of MWG
  Chapter 21's `ArrowConditions.lean`.
- `ParetoSeparation.lean` selects the generic utility frontier and the positive-weight and
  supporting-weight proofs from MWG Chapter 16's `SocialWelfare.lean`.

Copies use local imports and the namespace `Kreps.SocialChoiceEfficiency`. The selected
proofs retain their original result labels to make attribution and comparison explicit.
Chapter-specific wrappers identify their exact correspondence with Kreps.

In `SinglePeaked.majority_of_supporters`, the finite-set membership lemmas carry
explicit `Finset` qualifiers so that a combined audit resolves the same declarations
as the standalone package. These namespace qualifications are recorded in the copy map.

`CompactPareto.lean` adapts Chapter 1's compact preference-maximization finite-intersection
argument at the revision above, then iterates compact maximizing subsets across households.
`ParetoSeparation.lean` extends the selected MWG separating-hyperplane proof to the absence
of a strict improvement in every coordinate (`weak_frontier_support`); the original
strong-frontier statement is retained as a consequence. The syndicate transfer,
statewise, existence, uniqueness and invariance proofs are chapter-specific additions.

`CARAUtility.lean` selects the definition and three analytic proofs for exponential utility
from Chapter 6's `ConstantAbsoluteRisk.lean` at the revision above. `SharingCalculus.lean`
copies the concave tangent proof from Chapter 6's `ImperfectInsurance.lean` with local
names. `InsufficientConcavity.lean` adapts its balanced-marginal utility construction,
adding a linear term to keep marginal utility bounded away from zero. These selected
adaptations introduce no new whole-file copy mappings.

The final voting, Figure 8.1, pillow, welfare-geometry, normalization, discontinuous-selector
and logarithmic-division modules are chapter-specific proofs. `KrepsBorda.lean` uses the
attributed Borda infrastructure to prove the exact Kreps score conversion, footnote example
and additional aggregation properties. No additional whole-file copies were introduced.
