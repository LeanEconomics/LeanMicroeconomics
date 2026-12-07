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

`GeneralEquilibrium/BallRayRetraction.lean` also adapts the quadratic identities and
sphere-intersection calculation from
[`BrouwerBall.lean` at that same revision](https://github.com/LeanEconomics/LeanEconomics/blob/04deccaf63f7e95d0d23c50fed44c7ea69f57e5a/LeanEconomics/FixedPoint/BrouwerBall.lean).
Its header retains Robert Kirkby's copyright and authorship. This adaptation exports
the coefficients for arbitrary pairs of points, derives the outward-ray property,
and proves continuity for the original continuous map instead of a smooth
approximation. These are modified excerpts, not another normalized full-file copy;
their exact local declarations and source hash are covered by the chapter audit.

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

`LogExchangeDemand.lean` adapts the four elementary logarithmic support arguments
from Chapter 15's `LogSupport.lean`, at repository revision
`6bc0e45b7758f02d56449ad9ebf6c6b8572b4ddd`, to positive-weight ambient-coordinate
utilities. Its share-demand formula was checked against Chapter 3's
`PositiveLogDemand.lean` and `CobbDouglasDemand.lean`; both use the same explicitly
positive domain for ordinary logarithms. These are attributed excerpt adaptations,
not full-file copies or added Lake dependencies.

The native definitions in `ExchangeWelfare.lean` were compared with Chapter 15's
`Core.lean` at revision `25f4ac4ae9c831080f46756a37acc98164f7fa0c` and its welfare
definitions. `ExchangeCore` is the pure-exchange no-blocking characterization in
`definition_15_7`, and `ExchangeEfficient` is the equivalent no-Pareto-improvement
form. The economy type and disposal feasibility remain the original Chapter 14 ones.

`TwoOutputUtility` and `TwoOutputDemand` follow the same full-orthant versus
positive-log-domain convention as Chapter 3's `CobbDouglasDemand` and
`PositiveLogDemand`, reviewed above. Their native three-good statements derive
output positivity and zero consumption of the irrelevant input from global
optimality, and use this chapter's already proved `LogExchangeDemand` formula.
No additional source module is copied or imported as an external package.
