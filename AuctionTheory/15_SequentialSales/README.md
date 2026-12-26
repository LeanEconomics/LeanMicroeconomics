# KrishnaSequentialSales

A Lean formalisation of Chapter 15 of Vijay Krishna, *Auction Theory* (2nd edition, 2010): the
sale of identical objects one at a time by first-price or second-price auctions, as a game in
which bidders see the past prices. It covers the equilibrium strategies, the martingale property
of the prices, the equality of expected payments in the two formats, and the problems with
multiunit demand.

The library has **383 theorems** (480 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations` and `KrishnaPrivateValues`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [SequentialGame](KrishnaSequentialSales/SequentialGame.lean) | 37 | the sequential auction as a game: records, price rules, random ties, plans contingent on all announced prices, payoffs as integrals, symmetric equilibrium |
| [HighestRemoved](KrishnaSequentialSales/HighestRemoved.lean) | 33 | independent draws after the highest one has been removed; order statistics of the active rivals |
| [BidFunctions](KrishnaSequentialSales/BidFunctions.lean) | 32 | the bids `β^I_k` and `β^II_k`: recursion, continuity, monotonicity, comparison |
| [CappedStrategies](KrishnaSequentialSales/CappedStrategies.lean) | 13 | values revealed by the announced prices; the strategy that bids at the smallest of the own value and the revealed values |
| [FirstPriceSequential](KrishnaSequentialSales/FirstPriceSequential.lean) | 18 | the first-price equilibrium against all plans, and its optimality after every record |
| [SecondPriceSequential](KrishnaSequentialSales/SecondPriceSequential.lean) | 20 | the second-price equilibrium against all plans, and its optimality after every record |
| [EquilibriumPath](KrishnaSequentialSales/EquilibriumPath.lean) | 23 | who wins and at which price on the path of play; efficiency |
| [Beliefs](KrishnaSequentialSales/Beliefs.lean) | 11 | the beliefs of the two formats are the conditional distributions given by Bayes' rule |
| [PriceMartingale](KrishnaSequentialSales/PriceMartingale.lean) | 21 | equilibrium prices as conditional expectations of the highest losing value; the martingale property |
| [SalePeriods](KrishnaSequentialSales/SalePeriods.lean) | 15 | the event of winning auction `k`; conditional expectations given this event |
| [BidFormulas](KrishnaSequentialSales/BidFormulas.lean) | 27 | (15.1)-(15.6), (15.9)-(15.11), the differential equations, Propositions 15.1-15.3 |
| [ExpectedPayments](KrishnaSequentialSales/ExpectedPayments.lean) | 17 | expected payments auction by auction, their equality in the two formats, expected revenue |
| [PaymentEquivalence](KrishnaSequentialSales/PaymentEquivalence.lean) | 13 | the revenue equivalence principle for efficient equilibria of arbitrary sequential formats |
| [TwoUnits](KrishnaSequentialSales/TwoUnits.lean) | 18 | two units: payoffs of deviations, first-order conditions, necessity of (15.1) and (15.4) |
| [MarginalBids](KrishnaSequentialSales/MarginalBids.lean) | 5 | (15.7), (15.8) and the second-order event of p. 218 |
| [OptionValue](KrishnaSequentialSales/OptionValue.lean) | 8 | dominance of the value in the last second-price auction; no dominant plan in earlier ones |
| [UncertainSupply](KrishnaSequentialSales/UncertainSupply.lean) | 8 | an uncertain second unit: equilibrium and declining prices (chapter notes) |
| [SequentialExamples](KrishnaSequentialSales/SequentialExamples.lean) | 18 | Examples 15.1 and 15.2, Problem 15.1, the prices of the second-price format are riskier |
| [TwoUnitDemand](KrishnaSequentialSales/TwoUnitDemand.lean) | 22 | two bidders with two-unit demand: game, types, optimal second bids, prices |
| [MultiunitDemandProblems](KrishnaSequentialSales/MultiunitDemandProblems.lean) | 24 | Problems 15.2 and 15.3 |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
