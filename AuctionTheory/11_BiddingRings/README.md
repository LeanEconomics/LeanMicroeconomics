# KrishnaBiddingRings

A Lean formalisation of Chapter 11 of Vijay Krishna, *Auction Theory* (2nd edition, 2010):
bidding rings in second-price and English auctions, efficient collusion mechanisms (the
preauction knockout and a mechanism with a balanced budget), reserve prices against a ring, and
collusion in first-price auctions.

The library has **269 theorems** (317 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations`, `KrishnaPrivateValues`, `KrishnaRevenueEquivalence` and
`KrishnaMechanismDesign`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [RingAuction](KrishnaBiddingRings/RingAuction.lean) | 54 | §11.1: the ring at a second-price auction, prices and profits at every profile of values, gains of the ring and loss of the seller, larger rings, self-enforcement |
| [RingGains](KrishnaBiddingRings/RingGains.lean) | 31 | §11.1: expected payments with and without a ring, (11.1), the spoils of collusion, larger rings in expectation |
| [EfficientCollusion](KrishnaBiddingRings/EfficientCollusion.lean) | 8 | §11.1.1: internal mechanisms, (11.2) and Proposition 11.1, counterexample for the payments to the seller alone |
| [Knockout](KrishnaBiddingRings/Knockout.lean) | 27 | §11.1.1: the second-price preauction knockout: dominant strategies, participation, expected budget balance, deficits |
| [BalancedRing](KrishnaBiddingRings/BalancedRing.lean) | 25 | §11.1.1: the ticket and the balanced budget mechanism from Proposition 5.6 |
| [ReserveRing](KrishnaBiddingRings/ReserveRing.lean) | 29 | §11.1.2: `Z^I`, the expected selling price with a ring, (11.4), the comparison of `Z^J` and `Z^I` |
| [ReserveComparison](KrishnaBiddingRings/ReserveComparison.lean) | 19 | §11.1.2: existence of optimal reserve prices, Proposition 11.2, different supports, Example 11.1 |
| [FirstPriceKnockout](KrishnaBiddingRings/FirstPriceKnockout.lean) | 18 | §11.2: cheating in a first-price auction, the first-price knockout, its budget, the strategy of Proposition 11.3 |
| [KnockoutEquilibrium](KrishnaBiddingRings/KnockoutEquilibrium.lean) | 15 | §11.2: Proposition 11.3, with a reserve price, against all bids; efficiency and participation |
| [ProblemMaximalLoss](KrishnaBiddingRings/ProblemMaximalLoss.lean) | 7 | Problem 11.1: optimal revenue with and without collusion for `N` uniform bidders |
| [ProblemDiscreteValues](KrishnaBiddingRings/ProblemDiscreteValues.lean) | 28 | Problem 11.2: mixed equilibria of a first-price auction with discrete values, with and without a cartel |
| [ProblemKnockout](KrishnaBiddingRings/ProblemKnockout.lean) | 3 | Problem 11.3: both preauction knockouts for two uniform bidders |
| [ProblemCollusionProof](KrishnaBiddingRings/ProblemCollusionProof.lean) | 5 | Problem 11.4: a mechanism that is immune to collusion |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
