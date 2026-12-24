# KrishnaRevenueEquivalence

A Lean formalisation of Chapter 3 of Vijay Krishna, *Auction Theory* (2nd edition, 2010): the
revenue equivalence principle for standard auctions, proved from incentive constraints without
differentiability, and its use to find the equilibria of the all-pay auction, the third-price
auction, auctions with an uncertain number of bidders, the war of attrition and the losers-pay
auction.

The library has **253 theorems** (310 declarations). It depends, through a Lake `path`
requirement, on `KrishnaPrivateValues`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Envelope](KrishnaRevenueEquivalence/Envelope.lean) | 19 | Payments determined by winning probabilities, from incentive constraints without differentiability; optimality of truthful reports |
| [StandardAuctions](KrishnaRevenueEquivalence/StandardAuctions.lean) | 30 | Standard rules, the lottery, increasing equilibria on `[0, ω)`, and a general verification theorem |
| [RevenueEquivalence](KrishnaRevenueEquivalence/RevenueEquivalence.lean) | 23 | Proposition 3.1, (3.1), (3.2), Example 3.1, and counterexamples without the implicit assumptions |
| [AllPay](KrishnaRevenueEquivalence/AllPay.lean) | 15 | The all-pay auction: derivation, equilibrium against all bids, uniqueness |
| [RivalOrderStatistics](KrishnaRevenueEquivalence/RivalOrderStatistics.lean) | 13 | The second-highest rival value given that the highest is below `x` |
| [ThirdPrice](KrishnaRevenueEquivalence/ThirdPrice.lean) | 20 | The third-price auction: rules, dominance, (3.3) and (3.4) |
| [ThirdPriceEquilibrium](KrishnaRevenueEquivalence/ThirdPriceEquilibrium.lean) | 20 | Log-concavity, (3.5), Proposition 3.2, uniqueness, the exact existence condition, ranking of bids |
| [ThirdPriceExamples](KrishnaRevenueEquivalence/ThirdPriceExamples.lean) | 4 | A distribution that is not log-concave: no equilibrium for three bidders, one for four or more |
| [ThirdPriceOverbidding](KrishnaRevenueEquivalence/ThirdPriceOverbidding.lean) | 15 | Gain and loss from bidding above the value, and their orders |
| [UncertainBidders](KrishnaRevenueEquivalence/UncertainBidders.lean) | 26 | A random set of bidders: beliefs, independent entry, revenue equivalence |
| [UncertainBiddersAuctions](KrishnaRevenueEquivalence/UncertainBiddersAuctions.lean) | 33 | First- and second-price auctions with an uncertain number of bidders |
| [WarOfAttrition](KrishnaRevenueEquivalence/WarOfAttrition.lean) | 18 | Problem 3.1 |
| [LosersPay](KrishnaRevenueEquivalence/LosersPay.lean) | 17 | Problem 3.2 |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
