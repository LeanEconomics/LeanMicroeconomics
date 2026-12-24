# KrishnaAsymmetries

A Lean formalisation of Chapter 8 of Vijay Krishna, *Auction Theory* (2nd edition, 2010):
failures of the revenue ranking and of the public-information result with asymmetric bidders,
asymmetric and discontinuous equilibria of symmetric second-price auctions, the first-price
auction with an informed and an uninformed bidder, reserve prices and entry fees with affiliated
values, and the problems of the chapter.

The library has **319 theorems** (429 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations`, `KrishnaPrivateValues`, `KrishnaInterdependentValues` and
`KrishnaEnglishEfficiency` (Chapter 9, whose three-bidder English auction is used for Example
8.1).

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [UniformSignals](KrishnaAsymmetries/UniformSignals.lean) | 24 | expectations over independent uniform signals as iterated integrals; expectations from distribution functions |
| [TwoBidderSecondPrice](KrishnaAsymmetries/TwoBidderSecondPrice.lean) | 22 | second-price auctions with two bidders and interdependent values: ex post equilibria, undominated strategies, the bidder who never drops out (§8.2) |
| [ThreeBiddersSecondPrice](KrishnaAsymmetries/ThreeBiddersSecondPrice.lean) | 15 | Example 8.1, second-price auction: payoffs, equilibrium, price distribution, revenue |
| [ThreeBiddersEnglish](KrishnaAsymmetries/ThreeBiddersEnglish.lean) | 22 | Example 8.1, English auction: equilibrium, outcomes, payments, comparison of revenues |
| [PublicInformation](KrishnaAsymmetries/PublicInformation.lean) | 14 | Example 8.2: public information may lower the revenue |
| [CommonValueEquilibria](KrishnaAsymmetries/CommonValueEquilibria.lean) | 11 | Example 8.3: a continuum of asymmetric undominated equilibria with a common value |
| [DiscontinuousEquilibria](KrishnaAsymmetries/DiscontinuousEquilibria.lean) | 20 | Example 8.4: discontinuous and inefficient undominated equilibria |
| [InformedBidder](KrishnaAsymmetries/InformedBidder.lean) | 22 | §8.3 and Proposition 8.1: first-price auctions with an informed and an uninformed bidder |
| [ExclusionPrinciple](KrishnaAsymmetries/ExclusionPrinciple.lean) | 29 | Example 8.5: with affiliated values the optimal reserve price can be zero |
| [ReserveBenefits](KrishnaAsymmetries/ReserveBenefits.lean) | 17 | p. 124: when affiliation makes the gain from a reserve price less likely, and when not |
| [EntryFeeEquilibria](KrishnaAsymmetries/EntryFeeEquilibria.lean) | 22 | Example 8.6: entry fees and the failure of monotonic equilibria |
| [EntryFeeExclusion](KrishnaAsymmetries/EntryFeeExclusion.lean) | 11 | p. 124: entry fees and the exclusion principle |
| [ReservePriceBids](KrishnaAsymmetries/ReservePriceBids.lean) | 16 | Problem 8.1: first-price equilibrium with a reserve price and affiliated private values |
| [MixtureValues](KrishnaAsymmetries/MixtureValues.lean) | 12 | private values that are independent given a random variable with two values |
| [BidderNumberModel](KrishnaAsymmetries/BidderNumberModel.lean) | 21 | the model of Problem 8.2: affiliation, regularity, closed form of the equilibrium bids |
| [BidderNumberBids](KrishnaAsymmetries/BidderNumberBids.lean) | 17 | Problem 8.2: for every number of bidders some bids fall when one more bidder arrives |
| [NoMonotoneEquilibrium](KrishnaAsymmetries/NoMonotoneEquilibrium.lean) | 24 | Problem 8.3: a second-price auction without a monotone equilibrium |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
