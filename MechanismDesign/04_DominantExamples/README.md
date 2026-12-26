# BorgersDominantExamples

A Lean formalisation of Chapter 4 of Tilman Börgers, *An Introduction to the Theory of Mechanism
Design* (2015): dominant strategy incentive compatibility and ex post individual rationality in
linear environments; canonical auctions; public goods with fixed cost shares; bilateral trade at
a fixed price (Hagerty and Rogerson), with an extension to random rules; and Problems (a)-(e).
The book leaves most proofs to the reader; they are given here.

The library has **230 theorems** (304 declarations). It depends on Mathlib, `../01_Screening`,
`../03_BayesianExamples`, `../../MicroeconomicTheory/23_MechanismDesign` and
`../../AuctionTheory/05_MechanismDesign`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [DominantSetup](BorgersDominantExamples/DominantSetup.lean) | 22 | Definitions 4.1 and 4.2, revelation principle, Propositions 4.2 and 4.3, one-agent threshold lemma |
| [CanonicalAuctions](BorgersDominantExamples/CanonicalAuctions.lean) | 30 | Definition 4.3, Proposition 4.4, the price and the utility of a sure winner, an auction that is not canonical |
| [BayesianComparison](BorgersDominantExamples/BayesianComparison.lean) | 5 | Dominant strategies imply the Bayesian conditions of Chapter 3; the converse fails |
| [OptimalAuctions](BorgersDominantExamples/OptimalAuctions.lean) | 17 | Revenue- and welfare-maximising dominant strategy auctions, the second-price auction, the word "dominant" |
| [PublicGoodMechanisms](BorgersDominantExamples/PublicGoodMechanisms.lean) | 23 | Propositions 4.5-4.7, Definition 4.4, Problem (b) |
| [PublicGoodBalance](BorgersDominantExamples/PublicGoodBalance.lean) | 21 | Fixed cost shares, Proposition 4.8, the pledge game, Steg's example with three agents |
| [OptimalPublicGoods](BorgersDominantExamples/OptimalPublicGoods.lean) | 6 | Canonical mechanisms among the mechanisms of Propositions 3.8 and 3.9 |
| [DominantProblems](BorgersDominantExamples/DominantProblems.lean) | 8 | Problems (a), (c) and (d) of Section 4.6 |
| [TradeDominant](BorgersDominantExamples/TradeDominant.lean) | 16 | Bilateral trade: the three requirements, Propositions 4.9 and 4.10, the revelation principle |
| [TradeCanonical](BorgersDominantExamples/TradeCanonical.lean) | 25 | Definition 4.5, Proposition 4.11, canonical mechanisms among those of Chapter 3 |
| [TradeFixedPrice](BorgersDominantExamples/TradeFixedPrice.lean) | 12 | Proposition 4.12 with and without closedness, weak budget balance, the deficit of the pivot mechanism |
| [TradeRandomRules](BorgersDominantExamples/TradeRandomRules.lean) | 14 | Balanced mechanisms with random trading rules: the rule is additive |
| [TradeRandomPrices](BorgersDominantExamples/TradeRandomPrices.lean) | 11 | Balanced mechanisms with random trading rules are mixtures of fixed prices |
| [TradeUniformPrices](BorgersDominantExamples/TradeUniformPrices.lean) | 8 | Fixed prices for uniform types, compared with the second best and the first best |
| [TradeNamedValues](BorgersDominantExamples/TradeNamedValues.lean) | 12 | Problem (e): the agent who names the higher value gets the good |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
