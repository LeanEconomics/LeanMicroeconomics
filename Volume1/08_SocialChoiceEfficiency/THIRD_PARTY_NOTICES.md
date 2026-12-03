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
