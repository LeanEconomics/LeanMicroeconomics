# KrishnaPrivateValues

A Lean formalisation of Chapters 1 and 2 of Vijay Krishna, *Auction Theory* (2nd edition, 2010):
sealed-bid auctions, the Dutch auction and the English auction as games of incomplete
information, their equilibria with independent private values, the comparison of revenues and
price distributions, reserve prices, entry fees, and the problems of Chapter 2.

The library has **365 theorems** (464 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations` and on the game theory manual of Tirole's *The Theory of
Industrial Organization* (`TIOGameTheoryManual`).

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Auctions](KrishnaPrivateValues/Auctions.lean) | 43 | highest bidders and winning probability with random ties, highest rival bid, standard auctions with a reserve price (`Format`), first- and second-price payoffs, anonymity, ex post efficiency and revenue |
| [SymmetricModel](KrishnaPrivateValues/SymmetricModel.lean) | 22 | the private values game, interim payoffs and payments with independent values, winning probabilities, symmetric equilibrium, expected revenue |
| [HighestRivalValue](KrishnaPrivateValues/HighestRivalValue.lean) | 30 | the distribution of `Y₁` as a value distribution, conditional means given `X < x`, the strategy `β^I` and its properties |
| [SecondPrice](KrishnaPrivateValues/SecondPrice.lean) | 17 | §2.2: Proposition 2.1 for any joint distribution, ex post equilibrium, (2.1) |
| [FirstPrice](KrishnaPrivateValues/FirstPrice.lean) | 24 | §2.3: Proposition 2.2, (2.2)-(2.3), uniqueness among increasing equilibria, Figure 2.1, shading |
| [FirstPriceExamples](KrishnaPrivateValues/FirstPriceExamples.lean) | 13 | Examples 2.1 and 2.2 with the bounds in the text, link to Tirole's uniqueness theorem |
| [DutchAuction](KrishnaPrivateValues/DutchAuction.lean) | 9 | §1.3: strategic equivalence of games, the Dutch clock auction and the first-price auction |
| [EnglishAuction](KrishnaPrivateValues/EnglishAuction.lean) | 35 | §1.3: the English clock auction with observed exits, optimality of staying in until one's value, the second-price outcome, limits of the equivalence |
| [ThresholdAuctions](KrishnaPrivateValues/ThresholdAuctions.lean) | 16 | expected payments when those with values above `r` take part, a general equilibrium criterion for auctions with such payments |
| [ReservePrices](KrishnaPrivateValues/ReservePrices.lean) | 17 | §2.5: equilibria with a reserve price in both auctions, (2.9), (2.10), uniqueness above the reserve price |
| [RevenueComparison](KrishnaPrivateValues/RevenueComparison.lean) | 31 | §2.4: (2.5)-(2.7), Proposition 2.3 with and without a reserve price, Figure 2.3, which auction yields more at given values |
| [PriceDistributions](KrishnaPrivateValues/PriceDistributions.lean) | 17 | §2.4: the distributions of prices, (2.8), Proposition 2.4, second-order dominance, Figure 2.4 |
| [OptimalReserve](KrishnaPrivateValues/OptimalReserve.lean) | 37 | §2.5: the seller's payoff, (2.11), exclusion principle, (2.12), existence of an optimal reserve price, Figure 2.5, inefficiency |
| [EntryFees](KrishnaPrivateValues/EntryFees.lean) | 17 | §2.5: equilibria with an entry fee, equivalence with reserve prices |
| [PrivateValueProblems](KrishnaPrivateValues/PrivateValueProblems.lean) | 19 | Problems 2.1-2.4 |
| [ResaleProblem](KrishnaPrivateValues/ResaleProblem.lean) | 18 | Problem 2.5: the first-price auction with resale |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
