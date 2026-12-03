# Chapter 14: General Equilibrium

This independent Lean project formalizes Kreps, *Microeconomic Foundations I*,
Chapter 14 (pp. 329–357) and Appendix 8 (pp. 535–542).

**Status: audited partial checkpoint.** Economic existence from primitives
(Propositions 14.9–14.10), the excess-demand existence results (14.11–14.12),
Mas-Colell's realization theorem (14.13), and several examples and exercises remain
open. The complete [source map](docs/source-map.md) separates these obligations
from the proved material. The [corrections](docs/corrections.md) explain the
unnormalized-price issue in Proposition 14.14.

## Library map

| Module | Checked result |
| --- | --- |
| `Basic` | Proves equilibrium feasibility, price homogeneity, budget exhaustion, nonzero prices, and aggregate Walras' law. |
| `PriceProperties` | Proves nonnegative and strictly positive price conditions and complementary slackness. |
| `GeneralizedGames` | Proves generalized-game existence, the product-correspondence construction, and the heads/tails pathology. |
| `EquilibriumSets` | Proves the literal distance-ratio construction requested in Problem 14.10. |
| `LiteralExamples` | Proves that every price in the closed simplex supports the literal Leontief economy. |
| `CorrespondenceCounterexample` | Proves the zero-price-limit counterexample to the unqualified Proposition 14.14. |
| `Appendix8` | Proves interval fixed points, Brouwer, Kakutani, homeomorphic transport, Banach, Tarski, and Zhou. |
| `Nadler` | Proves the compact-valued contraction theorem on arbitrary complete metric spaces. |
| `FixedPoint/BrouwerRetraction` | Proves the analytic obstruction to retracting a ball onto its sphere. |
| `FixedPoint/BrouwerBall` | Proves Brouwer's theorem on the closed ball. |
| `FixedPoint/Brouwer` | Proves Brouwer's theorem on compact convex finite-dimensional sets. |
| `FixedPoint/Schauder` | Proves Schauder's theorem through finite approximations. |
| `FixedPoint/Kakutani` | Proves Kakutani's theorem through approximate continuous selections. |

## Mathematical conventions

`Economy H F k` has finite household and firm index types; `F` may be empty.
Commodity bundles are `Fin k → ℝ`. Consumption spaces are sets, allowing the
bounded economies of the existence argument. Endowments belong to the relevant
consumption spaces; ownership shares are nonnegative and sum to one per firm.
`WalrasianEquilibrium` leaves prices unrestricted and uses the book's inequality
market clearing. Utility continuity, monotonicity and nonsatiation are stated
where they are used rather than silently built into the equilibrium definition.

Generalized games allow different action dimensions for each player. Constraints
use the closed-graph and companion-sequence forms of upper and lower continuity;
utility is continuous on the actual strategy domain and quasi-concave in the
candidate own action. No Nash equilibrium or fixed-point conclusion is assumed.

The local fixed-point foundation is attributed in [THIRD_PARTY.md](THIRD_PARTY.md).
There is no dependency on another chapter or on the external LeanEconomics package.
The external proofs have the same Lean and Mathlib pins as this project.

## Verification

From this directory:

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```

The verified checkpoint passes all 14 verifier tests, the full build, fresh elaboration
of all 13 modules, and transitive-axiom audits of all 127 declarations (85 theorems).
Only `propext`, `Classical.choice` and `Quot.sound` occur. The checked snapshot
and exact counts are in [verification/verification.json](verification/verification.json).
Passing these checks does not claim completion of the outstanding source inventory.
