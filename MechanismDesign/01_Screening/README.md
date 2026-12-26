# BorgersScreening

A Lean formalisation of Chapter 2 of Tilman Börgers, *An Introduction to the Theory of Mechanism
Design* (2015): the revelation principle and the characterisation of incentive-compatible
mechanisms for one buyer; the optimality of a posted price for every distribution of types, by
the extreme points of the set of increasing functions; optimal nonlinear pricing; the optimal
bundle prices for two goods; and Problems (a)-(f).

The library has **280 theorems** (441 declarations). It depends on Mathlib and
`../../MicroeconomicTheory/23_MechanismDesign`. `../../AuctionTheory/05_MechanismDesign` is
available to it for related results on auctions, but is not imported.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [SingleAgent](BorgersScreening/SingleAgent.lean) | 30 | direct mechanisms, IC and IR for one agent and any type set; Lemmas 2.1-2.4, Propositions 2.2, 2.3; envelope formula for allocations with any real values; extension of a mechanism to more types |
| [RevelationPrinciple](BorgersScreening/RevelationPrinciple.lean) | 12 | lotteries, selling procedures, randomising buyers, games with several stages; Proposition 2.1; equivalence of indirect mechanisms |
| [SellerRevenue](BorgersScreening/SellerRevenue.lean) | 26 | expected revenue, posted prices, existence of an optimal price, Lemma 2.5, formula (2.15), threshold allocations |
| [MonotoneCompactness](BorgersScreening/MonotoneCompactness.lean) | 9 | Helly's selection theorem; Lemma 2.6 |
| [ExtremePoints](BorgersScreening/ExtremePoints.lean) | 16 | Definition 2.4, Proposition 2.4, Lemma 2.7 |
| [PostedPriceOptimal](BorgersScreening/PostedPriceOptimal.lean) | 28 | Proposition 2.5 by extreme points and by mixtures of posted prices; all mechanisms; uniqueness; uniform instance |
| [RevenueContinuity](BorgersScreening/RevenueContinuity.lean) | 4 | continuity of expected revenue in the allocation: true on `M`, false on all bounded functions |
| [ScreeningProblems](BorgersScreening/ScreeningProblems.lean) | 18 | Problems (a), (b), (c) of Section 2.6 |
| [NonlinearMechanisms](BorgersScreening/NonlinearMechanisms.lean) | 15 | Section 2.3: assumptions on `ν`, direct mechanisms, revelation principle, (2.18), (2.19), Problem (e) |
| [NonlinearPointwise](BorgersScreening/NonlinearPointwise.lean) | 11 | (2.25)-(2.32): first-order condition, existence, uniqueness and monotonicity of the pointwise optimum |
| [NonlinearReduction](BorgersScreening/NonlinearReduction.lean) | 10 | (2.22)-(2.24): change of the order of integration, expected virtual surplus, the optimality theorem on any type interval |
| [NonlinearPricing](BorgersScreening/NonlinearPricing.lean) | 25 | Assumption 2.1, Proposition 2.6, (2.20), hazard rate, no distortion at the top, downward distortion |
| [NonlinearStochastic](BorgersScreening/NonlinearStochastic.lean) | 5 | Note 7: random quantities do not help the seller |
| [NonlinearExample](BorgersScreening/NonlinearExample.lean) | 16 | Example 2.1: square-root utility, uniform types, the optimal tariff and the quantity discount |
| [NonlinearExponential](BorgersScreening/NonlinearExponential.lean) | 12 | Problem (d): exponential types and power utility |
| [BundlingMechanisms](BorgersScreening/BundlingMechanisms.lean) | 8 | Section 2.4: direct mechanisms for two goods, revenue in terms of the buyer's utility |
| [BundlingBound](BorgersScreening/BundlingBound.lean) | 18 | The largest revenue among all mechanisms, `(12 + 2√2)/27`, and the utility that attains it |
| [BundlingPrices](BorgersScreening/BundlingPrices.lean) | 17 | (2.42) and Problem (f): optimal prices, uniqueness, Figure 2.3, efficiency, optimal allocation |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
