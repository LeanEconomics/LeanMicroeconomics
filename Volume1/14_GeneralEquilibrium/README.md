# Chapter 14: General Equilibrium

This independent Lean project formalizes Kreps, *Microeconomic Foundations I*,
Chapter 14 (pp. 329–357) and Appendix 8 (pp. 535–542).

**Status: audited partial checkpoint.** Bounded-economy existence from primitives
(Proposition 14.9), the correspondence-valued DGKN lemma (14.11), and interior
existence under boundary divergence (14.12) are proved. Resource-bounded existence
(14.10) is proved with closed consumption sets explicit, together with a counterexample
on the printed nonclosed domain. All exercises have proofs or explicit source corrections.
Mas-Colell's realization theorem (14.13) remains open. Production excess-demand
assembly is proved with zero production as an explicit sufficient budget-viability hypothesis. The general Edgeworth geometry and Appendix 8 inventory are complete, including
the literal rational interval and disk-ray constructions. The complete
[source map](docs/source-map.md) separates the remaining economic obligations
from the proved material. The [corrections](docs/corrections.md) explain the
consumption-set issue in 14.10 and price/wealth issues in 14.14, with proved corrections.

## Library map

| Module | Checked result |
| --- | --- |
| `ProductionExcessDemand` | Proves nonempty convex homogeneous aggregate excess demand, exact Walras law, both upper-continuity conventions, and equivalence to the original equilibrium definition with distributed profits. |
| `ProductionRecession`, `ProductionProfit`, `ProductionSupply` | Proves finite continuous profits, actual supply attainment and local compact bounds from recession hypotheses. |
| `ProductionAggregationTopology`, `Consumer/` | Reuses attributed Chapter 13 aggregation topology and Chapter 3 consumer foundations. |
| `ProductionAggregationExample` | Proves all hypotheses and equilibrium for an explicit household/firm economy with positive profits. |
| `Basic` | Proves equilibrium feasibility, price homogeneity, budget exhaustion, nonzero prices, and aggregate Walras' law. |
| `PriceProperties` | Proves nonnegative and strictly positive price conditions and complementary slackness. |
| `GeneralizedGames` | Proves generalized-game existence, the product-correspondence construction, and the heads/tails pathology. |
| `ExcessDemandExistence` | Proves correspondence-valued DGKN existence on the closed simplex under the weak Walras inequality. |
| `InteriorExcessDemand` | Proves correspondence-valued interior existence from Walras' law, a uniform lower bound, and Euclidean boundary divergence. |
| `InteriorExcessDemandExamples` | Proves the function specialization and ratio-function witnesses with a prescribed unique interior equilibrium. |
| `BrouwerPriceUpdate` | Proves the literal maximum-and-normalization price construction and Brouwer argument in Problem 14.8. |
| `BoundaryPriceMap` | Proves the literal interior/boundary correspondence, upper semicontinuity, and Kakutani argument in Problem 14.9. |
| `BoundedBudgetContinuity` | Proves closed budget graphs and companion sequences from strict feasibility, including binding budgets. |
| `BoundedEconomy` | Proves profit attainment, continuous maximized-profit wealth, and strict budget feasibility for the bounded game. |
| `BoundedEquilibriumExistence` | Proves bounded-economy equilibrium existence from economic primitives through the constructed generalized game. |
| `BoundedEconomyExample` | Proves a primitive-hypothesis witness and the empty-budget obstruction to current-profit constraints in Problem 14.7. |
| `ResourceBoundedExistence` | Proves corrected 14.10 from primitive bounded resources and extends truncated optima to the original economy. |
| `ResourceBoundedExamples` | Proves the missing-closedness counterexample and an explicit witness for the corrected existence theorem. |
| `ProductionBounds` | Proves zero equilibrium profits under constant returns and failure of the resource bound in both reciprocal-production examples. |
| `EquilibriumSets` | Proves the literal distance-ratio construction requested in Problem 14.10. |
| `LiteralExamples` | Proves that every price in the closed simplex supports the literal Leontief economy. |
| `ExchangeWelfare` | Proves that the pure-exchange core implies Pareto efficiency under the chapter's disposal convention. |
| `EdgeworthGeometry` | Proves the exact general box representation, reflected budget line, relative-price slope and opposing excess demands. |
| `EdgeworthEfficiency` | Proves that efficiency excludes waste of desirable goods and characterizes the two-consumer core. |
| `EdgeworthWaste` | Proves that small disposal preserves strict improvements and supplies a continuous, strictly increasing explicit example. |
| `EdgeworthTangency` | Proves the common marginal-rate condition at regular interior efficient allocations through feasible improving trades. |
| `EdgeworthEquilibrium` | Proves equilibrium efficiency, individual rationality, core membership and regular interior price tangency. |
| `ExponentialUtility` | Proves continuity, strict monotonicity, strict concavity and global support for the exponential preferences used in Problem 14.1(a). |
| `UnitEdgeworthBox` | Proves the unit-box feasibility representation and global supporting-price certificates for efficient divisions. |
| `BoundaryEfficientExchange` | Proves an explicit strictly increasing, strictly concave economy whose efficient divisions all lie on the box boundary. |
| `MixedEfficientExchange` | Proves that another such economy has both an efficient southeast corner and an explicitly computed interior efficient division. |
| `SpecialGoodsExchange` | Proves the complete box, efficient-set, core and equilibrium characterizations in Problem 14.1(b). |
| `LogExchangeDemand` | Proves the unique positive-domain logarithmic demand formula from global utility maximization. |
| `AliceBobExchange` | Proves all equilibria of the literal Problem 14.2 economy, including its unique allocation and every positive price scale. |
| `TwoOutputUtility` | Proves the continuous Cobb–Douglas representation and its exact positive-domain logarithmic preference bridge. |
| `TwoOutputDemand` | Proves output-consumption positivity and unique global demand with zero consumption of the input good. |
| `TwoFirmEconomy` | Proves positive prices, positive wealth and the consumer-demand implications from primitive production assumptions. |
| `LinearProductionPrimitives` | Proves the literal technologies' properties, zero profits, unit-cost inequalities and exact market clearing. |
| `LinearProductionCharacterization` | Proves that both firms must be active and derives the unique relative prices, allocations and production plans. |
| `LinearProductionEquilibrium` | Proves all equilibria in Problems 14.3–14.4, including every positive price scale and reversed ownership. |
| `NonlinearProductionPrimitives` | Proves the exact cube-root and square-root technologies' closedness and productive-input properties. |
| `RootProfitBounds` | Proves global profit bounds and unique optimal production plans by exact polynomial factorizations. |
| `NonlinearProductionEconomy` | Proves positive equilibrium prices, endogenous wealth, consumer demands and exact market clearing. |
| `NonlinearProductionCharacterization` | Proves the unique input split and real-root parameters for both ownership arrangements. |
| `NonlinearProductionCandidate` | Proves feasibility, profit optimality, demand identities and exact clearing for the displayed quantities. |
| `NonlinearProductionEquilibrium` | Proves every equilibrium in Problem 14.5 and the change in production caused by reversing ownership. |
| `CorrespondenceCounterexample` | Proves the zero-price-limit counterexample to the unqualified Proposition 14.14. |
| `NormalizedCounterexample` | Proves that normalized nonzero prices also fail to preserve equilibrium when limiting wealth vanishes. |
| `EquilibriumContinuity` | Proves equilibrium limits under strict budget feasibility, with positive-wealth and positive-endowment specializations. |
| `Appendix8` | Proves interval fixed points, Brouwer, Kakutani, homeomorphic transport, Banach, Tarski, and Zhou. |
| `Nadler` | Proves the compact-valued contraction theorem on arbitrary complete metric spaces. |
| `RationalTarskiExample` | Proves the literal rational π/4 step map, its missing supremum, and a strictly increasing fixed-point-free modification. |
| `FixedPointRelations` | Proves Brouwer from Kakutani by constructing the singleton correspondence and checking its hypotheses. |
| `BallRayRetraction` | Proves the literal disk-ray construction, its continuity and boundary behavior, and the no-retraction contradiction. |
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

`BoundedEconomyHyp` requires compact convex consumption and production sets,
interior endowments, continuous quasi-concave utility, and zero production feasibility.
The proof derives attained continuous profit functions, strictly feasible budgets,
the generalized game's hypotheses, and market clearing. A positive number of goods
is explicit in the simplex existence results. The bounded-economy theorem also permits
consumption sets beyond the nonnegative orthant; the book's case is included.

For Proposition 14.10, `ResourceBoundedEconomyHyp` makes closed consumption sets
explicit. The original Euclidean bound on resource-feasible production plans yields
a slack common bound for consumers and firms. Compactness, the bounded-economy
equilibrium, and its extension to the original economy are derived. Semi-strict
preferences are expressed as `QuasiconcaveOn` plus `SemiStrictImprovement`, the
ambient-coordinate strict-mixture clause from Chapter 2.

For Proposition 14.12, excess demand may be set-valued and unbounded near the
boundary. The proof constructs fixed points on truncated price simplices, derives
a common bound on their demands, and passes to an interior limit. Its divergence
condition uses explicit Euclidean length. The ratio-function examples verify every
hypothesis in arbitrary positive dimension; they do not claim economic realization.

For Proposition 14.14, normalization alone does not repair the printed claim on its
nonnegative-endowment domain. The corrected theorem derives equilibrium limits from
closed consumption and production sets, continuous utility, convex consumption sets,
and a strictly affordable bundle for each consumer at the limit. Positive wealth
suffices on the orthant. A further wrapper derives positive wealth from strictly
positive endowments, feasible zero production and nonzero nonnegative limiting prices.

The local fixed-point foundation is attributed in [THIRD_PARTY.md](THIRD_PARTY.md).
There is no dependency on another chapter or on the external LeanEconomics package.
The external proofs have the same Lean and Mathlib pins as this project.

The disk-ray formula is proved directly for continuous maps. Its intersection,
continuity and boundary properties do not use a fixed-point assumption or conclusion.
The no-retraction obstruction is then derived from the independently proved analytic
Brouwer foundation; this presentation does not claim another independent foundation.
The rational interval example constructs both bracketing sequences from density,
including their prescribed initial values, and verifies the exact next-interval rules.

Problem 14.1(b) uses the full nonnegative orthant and permits disposal. Its box is
twenty by twenty; Alice's indifference lines are vertical and Bob's horizontal.
The only efficient or core allocation gives each consumer twenty units of her
desired good. Equilibrium prices are precisely equal strictly positive prices.
The native coalition definitions match Chapter 15's weak-blocking convention.

The general Edgeworth results use arbitrary nonnegative initial endowments. Reflection
in their sum gives Bob's coordinates, and both endowment budget lines coincide exactly.
The core equals the efficient, individually rational set under monotonicity. Efficiency
excludes waste if every good is strictly desirable to at least one consumer, whereas
continuity permits small disposal from any strict Pareto improvement. Interior tangency
is a necessary local condition with differentiability and the relevant positive marginal
utilities explicit; it is not asserted at a box boundary. Equilibrium efficiency is proved
from local insatiability and nonnegative prices, without a convexity assumption.

Problem 14.1(a) supplies two distinct preference examples on the full nonnegative
orthant. In the first, any division off the south and east edges permits an explicit
trade that benefits both consumers. In the second, both the southeast corner and
the interior point `(log 2 / 3, log 2 / 3)` are efficient. Continuity, strict monotonicity
and strict concavity of both consumers' utilities are proved globally, as are the
supporting inequalities that certify the two efficient allocations. Strict concavity
is also bridged to the strict quasi-concavity inequality required by the exercise.

Problem 14.2 uses ordinary logarithms on strictly positive bundles, following the
same explicit domain convention as Chapter 3. Prices are exactly positive multiples
of `(18,17)`. Alice consumes `(70/9,210/17)` and Bob `(65/9,130/17)`.
Optimality and uniqueness are proved globally using logarithmic support inequalities;
the result does not assume first-order conditions or market-clearing conclusions.

Problems 14.3–14.4 admit zero initial output endowments. They use the continuous
Cobb–Douglas representation on the full orthant, with an exact logarithmic order
bridge on positive output bundles. Positive wealth and output consumption are
derived before using that bridge. Both exercises have prices proportional to
`(4,3,12)`. The results characterize every consumption and production coordinate
and prove that reversing ownership leaves the equilibrium set unchanged because
profits are zero. A common primitive theorem covers endowments `(b,b,5)` for
`0 ≤ b ≤ 5`, with the two source exercises as exact numerical specializations.

Problem 14.5 preserves the source's distinct powers: the first technology is
`3s^(1/3)` and the second is `2s^(1/2)`. With input price one, first-firm input is
`A = 95/27` and second-firm input is `B = 175/27`; reversing ownership changes them
to `A = 85/24` and `B = 155/24`. Put `r = A^(1/3)` and `s = sqrt B`. Prices are
positive multiples of `(r²,s,1)` and firm plans are `(3r,0,-A)` and `(0,2s,-B)`.
Original consumption is Alice `(26r/19,39s/35,0)` and Bob `(31r/19,31s/35,0)`;
reversed ownership gives `(22r/17,33s/31,0)` and `(29r/17,29s/31,0)`.
Exact factorizations prove global firm optimality and uniqueness. Positive prices,
the input split and demand equations are derived from primitive equilibrium.

## Verification

From this directory:

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```

The verified checkpoint passes all 14 verifier tests, the full build, fresh elaboration
of the manifest-listed modules, and transitive-axiom audits of every declaration.
The current counts and source hashes are recorded in `verification/verification.json`.
Only `propext`, `Classical.choice` and `Quot.sound` occur. The checked snapshot
and exact counts are in [verification/verification.json](verification/verification.json).
Passing these checks does not claim completion of the outstanding source inventory.

The production aggregation proof reuses the same budget and Marshallian-demand definitions
as Chapter 3 and the finite-product/image arguments from Chapter 13. See
[third-party notices](THIRD_PARTY_NOTICES.md) for precise source revisions.
