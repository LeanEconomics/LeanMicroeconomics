# KrishnaMultiunitRevenue

A Lean formalisation of Chapter 14 of Vijay Krishna, *Auction Theory* (2nd edition, 2010):
revenue equivalence when values are vectors, examples showing that the discriminatory,
uniform-price and Vickrey auctions have no general revenue ranking, and the equilibria and
revenues of the three auctions when each bidder is assured of one unit.

The library has **236 theorems** (298 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations`, `KrishnaPrivateValues` and `KrishnaMultiunitPrivate`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [SubgradientIntegrals](KrishnaMultiunitRevenue/SubgradientIntegrals.lean) | 9 | Functions with bounded subgradients: convexity, integrals along paths, independence of the selection; (14.4) |
| [AuctionForms](KrishnaMultiunitRevenue/AuctionForms.lean) | 16 | Auction forms for `K` units, allocation probabilities `q`, expected payments `m`, footnote 1, the auctions of Chapter 12 as auction forms |
| [PayoffEquivalence](KrishnaMultiunitRevenue/PayoffEquivalence.lean) | 23 | (14.1)-(14.5), Proposition 14.1, expected revenue, path independence |
| [UniformBidFunction](KrishnaMultiunitRevenue/UniformBidFunction.lean) | 29 | The solution of (14.9), its uniqueness, (14.10) corrected |
| [SecondUnitModel](KrishnaMultiunitRevenue/SecondUnitModel.lean) | 20 | The distribution of the value of the second unit; Example 14.1 as an instance |
| [TwoBidAuctions](KrishnaMultiunitRevenue/TwoBidAuctions.lean) | 24 | Three units and two bidders with two bids each: allocation, payments, revenue equivalence |
| [UniformPriceEquilibrium](KrishnaMultiunitRevenue/UniformPriceEquilibrium.lean) | 9 | Vickrey and uniform-price auction of §14.2: equilibria, (14.6)-(14.8), uniqueness |
| [DiscriminatoryEquilibrium](KrishnaMultiunitRevenue/DiscriminatoryEquilibrium.lean) | 15 | Discriminatory auction of §14.2: flat demands, equilibrium, (14.11)-(14.13), uniqueness |
| [ThreeBidAuctions](KrishnaMultiunitRevenue/ThreeBidAuctions.lean) | 11 | The equilibria of §14.2 in the auctions of Chapter 12 with three bids |
| [UniformExample](KrishnaMultiunitRevenue/UniformExample.lean) | 18 | Example 14.1: bid functions, payments, all revenues equal to 1/5; two misprints |
| [PositiveRevenue](KrishnaMultiunitRevenue/PositiveRevenue.lean) | 10 | Zero and positive revenues in Example 13.1 |
| [UniformSignals](KrishnaMultiunitRevenue/UniformSignals.lean) | 8 | Tools for signals that are uniform on `[0, 1]` |
| [SingleUnitRevenue](KrishnaMultiunitRevenue/SingleUnitRevenue.lean) | 10 | Revenue equivalence of the three auctions with single-unit demand |
| [TwoUnitOutcomes](KrishnaMultiunitRevenue/TwoUnitOutcomes.lean) | 10 | Outcomes for two units and two bidders, flat demands, bounds for deviations |
| [StrongBidderExample](KrishnaMultiunitRevenue/StrongBidderExample.lean) | 13 | An example with the revenues 4 (discriminatory), 3 (uniform-price) and 2 (Vickrey) |
| [FlatDemandExample](KrishnaMultiunitRevenue/FlatDemandExample.lean) | 11 | An example with the revenues 14/15 (discriminatory) and 103/90 (uniform-price, Vickrey); no general ranking |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
