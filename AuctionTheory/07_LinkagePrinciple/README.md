# KrishnaLinkagePrinciple

A Lean formalisation of Chapter 7 of Vijay Krishna, *Auction Theory* (2nd edition, 2010): the
linkage principle in its two versions, revenue equivalence for independent signals with
interdependent values, the effect of public information on the revenue of the first-price,
second-price and English auctions, and the all-pay auction with affiliated signals.

The library has **269 theorems** (355 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations`, `KrishnaPrivateValues` and `KrishnaInterdependentValues`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ExpectedPayments](KrishnaLinkagePrinciple/ExpectedPayments.lean) | 14 | expected payments `M^A(z, x)`, expected prices on winning `W^A(z, x)`, symmetric increasing equilibria, incentive constraints, revenue as an integral of payments |
| [LinkagePrinciple](KrishnaLinkagePrinciple/LinkagePrinciple.lean) | 16 | first-order conditions, equations (7.1)-(7.3) and (7.7), Propositions 7.1 and 7.2 |
| [DiagonalRates](KrishnaLinkagePrinciple/DiagonalRates.lean) | 5 | growth of `G(· given z)` at the diagonal for almost every signal |
| [FirstPriceLowest](KrishnaLinkagePrinciple/FirstPriceLowest.lean) | 13 | the linkage principle against the first-price auction without derivatives |
| [StandardAuctions](KrishnaLinkagePrinciple/StandardAuctions.lean) | 22 | first-price and second-price auctions, linkage from affiliation, the first-price auction yields the lowest revenue |
| [IndependentEquivalence](KrishnaLinkagePrinciple/IndependentEquivalence.lean) | 10 | independent signals: revenue equivalence with interdependent values |
| [AllPayAuction](KrishnaLinkagePrinciple/AllPayAuction.lean) | 16 | all-pay auctions: payment linkage, ranking against the first-price auction, equilibrium |
| [PublicModel](KrishnaLinkagePrinciple/PublicModel.lean) | 29 | the model with a public signal, the model given the signal, `v̂`, equations (7.4)-(7.6) |
| [PublicRevenue](KrishnaLinkagePrinciple/PublicRevenue.lean) | 12 | expected revenue with public information, English auctions |
| [PublicSecondPrice](KrishnaLinkagePrinciple/PublicSecondPrice.lean) | 14 | public information in second-price auctions |
| [ModelComparison](KrishnaLinkagePrinciple/ModelComparison.lean) | 4 | first-price bids in two models ordered by likelihood ratio |
| [PublicFirstPrice](KrishnaLinkagePrinciple/PublicFirstPrice.lean) | 25 | the first-price equilibrium with public information, its expected price and linkage |
| [PublicFirstRevenue](KrishnaLinkagePrinciple/PublicFirstRevenue.lean) | 3 | public information in first-price auctions: the revenue |
| [HiddenModel](KrishnaLinkagePrinciple/HiddenModel.lean) | 6 | the model without the public signal as a symmetric model |
| [BilinearSignals](KrishnaLinkagePrinciple/BilinearSignals.lean) | 24 | two bidders with a bilinear density of the signals: distribution, regularity, all-pay condition |
| [LinkageExamples](KrishnaLinkagePrinciple/LinkageExamples.lean) | 20 | instances of Propositions 7.1 and 7.2, all-pay auctions with affiliated and with independent signals |
| [PublicExample](KrishnaLinkagePrinciple/PublicExample.lean) | 36 | an example with public information, and the printed formula for the expected price refuted |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
