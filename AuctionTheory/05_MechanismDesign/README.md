# KrishnaMechanismDesign

A Lean formalisation of Chapter 5 of Vijay Krishna, *Auction Theory* (2nd edition, 2010): the
revelation principle, incentive compatibility and revenue equivalence with asymmetric buyers,
optimal mechanisms, auctions compared with negotiations, efficient mechanisms and budget
balance, the impossibility of efficient bilateral trade, and the problems of the chapter.

The library has **347 theorems** (517 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations`, `KrishnaPrivateValues` and MWG Chapter 23
(`MWGMechanismDesign`).

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [DirectMechanisms](KrishnaMechanismDesign/DirectMechanisms.lean) | 36 | environments with independent values, direct mechanisms, incentive compatibility, (5.1)-(5.8), Proposition 5.2, individual rationality |
| [RevelationPrinciple](KrishnaMechanismDesign/RevelationPrinciple.lean) | 12 | general mechanisms and their equilibria, Proposition 5.1, first- and second-price auctions as mechanisms |
| [IncentiveExamples](KrishnaMechanismDesign/IncentiveExamples.lean) | 3 | monotone `q_i` do not imply incentive compatibility; absolute continuity of the payoff function |
| [VirtualValues](KrishnaMechanismDesign/VirtualValues.lean) | 21 | virtual valuations, regularity, (5.10), (5.11), reserve prices, marginal revenue, disadvantaged buyers |
| [ExpectedRevenue](KrishnaMechanismDesign/ExpectedRevenue.lean) | 19 | expected payments and revenue, (5.9), (5.12), (5.13), the bound (5.16) for every mechanism |
| [EnvelopePayments](KrishnaMechanismDesign/EnvelopePayments.lean) | 10 | the payment rule (5.15) and its properties for monotone allocation rules |
| [OptimalMechanism](KrishnaMechanismDesign/OptimalMechanism.lean) | 21 | (5.14), smallest winning values, Proposition 5.3, all optimal mechanisms |
| [OptimalSymmetric](KrishnaMechanismDesign/OptimalSymmetric.lean) | 11 | Proposition 5.4: the second-price auction with the optimal reserve price |
| [RevenueEquivalenceRedux](KrishnaMechanismDesign/RevenueEquivalenceRedux.lean) | 3 | revenue equivalence for standard auctions with symmetric buyers, from Proposition 5.2 |
| [OptimalDiscussion](KrishnaMechanismDesign/OptimalDiscussion.lean) | 15 | inefficiency of the optimal mechanism, discrimination, informational rents |
| [AuctionsNegotiations](KrishnaMechanismDesign/AuctionsNegotiations.lean) | 14 | take-it-or-leave-it offers, (5.17), (5.18), an auction with two buyers beats negotiation with one |
| [EfficientMechanisms](KrishnaMechanismDesign/EfficientMechanisms.lean) | 33 | efficient rules, (5.19)-(5.22), the VCG mechanism, Proposition 5.5 |
| [BudgetBalance](KrishnaMechanismDesign/BudgetBalance.lean) | 12 | the AGV mechanism (5.23), Proposition 5.6 |
| [VCGSecondPrice](KrishnaMechanismDesign/VCGSecondPrice.lean) | 8 | the VCG mechanism for the sale of an object is the second-price auction |
| [BilateralTrade](KrishnaMechanismDesign/BilateralTrade.lean) | 26 | the bilateral trade problem, Proposition 5.7 (Myerson and Satterthwaite) |
| [TradeVCG](KrishnaMechanismDesign/TradeVCG.lean) | 13 | the VCG mechanism for bilateral trade: strategies, payoffs and deficit |
| [UniformValues](KrishnaMechanismDesign/UniformValues.lean) | 6 | computations with uniform values for the problems |
| [ProblemSurplus](KrishnaMechanismDesign/ProblemSurplus.lean) | 2 | Problem 5.1: the whole surplus cannot be extracted |
| [ProblemOptimalAuction](KrishnaMechanismDesign/ProblemOptimalAuction.lean) | 16 | Problem 5.2: optimal reserve price and optimal auction with two asymmetric uniform values |
| [ProblemOffers](KrishnaMechanismDesign/ProblemOffers.lean) | 14 | Problem 5.5: successive take-it-or-leave-it offers |
| [TwoAgents](KrishnaMechanismDesign/TwoAgents.lean) | 16 | two agents with values uniform on `[0, 1]`: who has the higher value, expected payoffs |
| [ProblemPartnership](KrishnaMechanismDesign/ProblemPartnership.lean) | 18 | Problem 5.3: dissolving a partnership |
| [ProblemExternality](KrishnaMechanismDesign/ProblemExternality.lean) | 18 | Problem 5.4: a license with a negative externality |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
