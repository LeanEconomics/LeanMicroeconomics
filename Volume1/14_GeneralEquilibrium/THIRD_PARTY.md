# Third-party material

This project uses Mathlib at the revision pinned in `lake-manifest.json`, under
Apache 2.0. Project conventions and audit scripts follow the repository's recorded
LeanEconomics/DynamicProgramming provenance. The verifier and its tests are copied
unchanged from Chapter 6.

## Fixed-point proofs

The five `GeneralEquilibrium/FixedPoint/` modules are attributed local adaptations of
Robert Kirkby's Apache-2.0-licensed proofs in
[LeanEconomics/LeanEconomics](https://github.com/LeanEconomics/LeanEconomics/tree/04deccaf63f7e95d0d23c50fed44c7ea69f57e5a/LeanEconomics/FixedPoint),
revision `04deccaf63f7e95d0d23c50fed44c7ea69f57e5a`:

| Local module | Upstream source |
| --- | --- |
| `FixedPoint/BrouwerRetraction` | `LeanEconomics/FixedPoint/BrouwerRetraction.lean` |
| `FixedPoint/BrouwerBall` | `LeanEconomics/FixedPoint/BrouwerBall.lean` |
| `FixedPoint/Brouwer` | `LeanEconomics/FixedPoint/Brouwer.lean` |
| `FixedPoint/Schauder` | `LeanEconomics/FixedPoint/Schauder.lean` |
| `FixedPoint/Kakutani` | `LeanEconomics/FixedPoint/Kakutani.lean` |

Copyright/author headers and the upstream mathematical documentation are preserved.
Only namespaces, import paths, focused Mathlib imports and explanatory comments are
adapted. The declarations and proofs are identical after those normalizations.
The upstream project uses the same Lean 4.34.0 and Mathlib revision as this chapter.
The independent chapter directly compiles and audits these local proofs; it does not
require the external repository as a Lake dependency or assume any fixed-point axiom.

[The reproducibility record](docs/fixed-point-provenance.json) gives immutable raw
source URLs, original and local SHA-256 fingerprints, and both import lists. Original
source hashes are for the git blob (LF), independent of a Windows checkout's line
endings. A source comparison removed comments/imports/whitespace and inverted only
the namespace substitution; all five declaration/proof comparisons passed.

## Related results reviewed

The MWG Appendix M.I implementation in Chapter 8 and the equilibrium-existence
proofs in MWG Chapter 17 were inspected for exact hypotheses and dependency costs.
They refer to the same external fixed-point foundation. No MWG dependency closure
is imported here. The finite simplex-vertex observation also appears in MWG17;
the local elementary proof uses the same standard Mathlib identities.

The budget-exhaustion argument follows the neighborhood proof already used in
Kreps Chapter 3, generalized here to arbitrary real prices and consumption sets.
`Economy`, its utility-based equilibrium notion and the generalized-game proof are
chapter-local definitions/proofs. Cross-chapter semantic bridges are coordinated at
the repository root, preserving independent Lake packages.

`EquilibriumContinuity.budgetSequence_companion` adapts this chapter's own
`BoundedBudgetContinuity.linearBudget_companion` to independently varying price and
wealth sequences. This is a local generalization, with no additional external source
or Lake dependency.

The Chapter 2 `SemiStrictlyQuasiConcaveUtility` and Chapter 9 constant-returns
definitions were inspected when formalizing 14.10 and the zero-profit observation.
The local assumptions use Mathlib quasi-concavity plus the same strict-mixture clause
in ambient coordinates, and explicit ray closure, respectively. These are native
chapter statements; no additional chapter dependency or full-file copy is introduced.
