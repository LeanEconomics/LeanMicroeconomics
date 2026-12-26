# KrishnaMultiunitPrivate

A Lean formalisation of Chapters 12 and 13 of Vijay Krishna, *Auction Theory* (2nd edition,
2010): the discriminatory, uniform-price and Vickrey auctions of identical objects and their
open counterparts (Dutch, English and Ausubel), which strategies are efficient, demand reduction
in the uniform-price auction, and equilibrium bidding in the discriminatory auction.

The library has **665 theorems** (881 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations`, `KrishnaPrivateValues` and `KrishnaMechanismDesign`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [DemandFunctions](KrishnaMultiunitPrivate/DemandFunctions.lean) | 29 | Demand functions and bid vectors, (12.1)-(12.3), the market-clearing price, residual supply, competing bids |
| [WinningBids](KrishnaMultiunitPrivate/WinningBids.lean) | 32 | Sets of `K` winning bids, the random tie rule, the winning condition and the price formulas of pp. 177-178 |
| [MultiunitWelfare](KrishnaMultiunitPrivate/MultiunitWelfare.lean) | 23 | Total values, efficient allocations of `K` units, the externality that a bidder exerts |
| [SealedBidAuctions](KrishnaMultiunitPrivate/SealedBidAuctions.lean) | 29 | The `K`-unit sealed-bid model: standard auctions, the three payment rules, payoffs, revenue, games; the case `K = 1` |
| [PaymentAreas](KrishnaMultiunitPrivate/PaymentAreas.lean) | 6 | The payments as areas under demand and residual supply (Figure 12.3) |
| [SealedBidExample](KrishnaMultiunitPrivate/SealedBidExample.lean) | 12 | The numerical example of Chapter 12 for all three auctions and bidders |
| [UnitClock](KrishnaMultiunitPrivate/UnitClock.lean) | 21 | A price clock on which claims to units are closed one after the other |
| [OpenAuctions](KrishnaMultiunitPrivate/OpenAuctions.lean) | 23 | The multiunit Dutch, English and Ausubel auctions as clock games; outcome equivalence with the sealed-bid auctions |
| [AusubelExample](KrishnaMultiunitPrivate/AusubelExample.lean) | 10 | The course of the Ausubel auction in the example (Figure 12.4) |
| [OtherFormats](KrishnaMultiunitPrivate/OtherFormats.lean) | 5 | Average-price auctions, voucher auctions and lotteries (pp. 179, 184) |
| [VickreyAuction](KrishnaMultiunitPrivate/VickreyAuction.lean) | 18 | Propositions 13.1 and 13.2, the prices of successive units, the unfairness example |
| [AusubelEquilibrium](KrishnaMultiunitPrivate/AusubelEquilibrium.lean) | 5 | The Ausubel auction with private values: ex post equilibrium, efficiency, Vickrey equilibria; footnote 3 of Chapter 12 |
| [WeakEquivalences](KrishnaMultiunitPrivate/WeakEquivalences.lean) | 8 | The three equivalences between open and sealed-bid auctions are not strategic |
| [EnglishInformation](KrishnaMultiunitPrivate/EnglishInformation.lean) | 9 | Information in the English auction matters with private values |
| [DutchEquilibrium](KrishnaMultiunitPrivate/DutchEquilibrium.lean) | 20 | An equilibrium of the discriminatory auction with single-unit demand |
| [DutchInformation](KrishnaMultiunitPrivate/DutchInformation.lean) | 30 | That equilibrium has no counterpart in the multiunit Dutch auction |
| [ValueVectors](KrishnaMultiunitPrivate/ValueVectors.lean) | 15 | The model of §13.1: (13.1), (13.2), distributions with full support, limited demand, the multiuse model |
| [EfficientStrategies](KrishnaMultiunitPrivate/EfficientStrategies.lean) | 15 | §13.3: (13.4) corrected, efficient strategies up to countably many values, and continuous ones |
| [EfficientCounterexample](KrishnaMultiunitPrivate/EfficientCounterexample.lean) | 18 | Proposition 13.3 and (13.4) fail as printed |
| [EfficientAlmostSurely](KrishnaMultiunitPrivate/EfficientAlmostSurely.lean) | 15 | Proposition 13.3 for allocations that are efficient with probability one |
| [UniformPriceBids](KrishnaMultiunitPrivate/UniformPriceBids.lean) | 12 | Comparison of payoffs for different bid vectors in the uniform-price auction |
| [BidDominance](KrishnaMultiunitPrivate/BidDominance.lean) | 18 | Weak dominance between bid vectors; bids above the marginal values |
| [FirstUnitBids](KrishnaMultiunitPrivate/FirstUnitBids.lean) | 11 | First bids below the value are dominated; the undominated bid vectors |
| [BidDominanceTies](KrishnaMultiunitPrivate/BidDominanceTies.lean) | 5 | The statements on dominated bids fail for some tied bids |
| [DemandShading](KrishnaMultiunitPrivate/DemandShading.lean) | 13 | The gain from lowering a truthful bid for a later unit |
| [DemandReduction](KrishnaMultiunitPrivate/DemandReduction.lean) | 11 | Propositions 13.4 (corrected) and 13.5 |
| [UniformPricePayoffs](KrishnaMultiunitPrivate/UniformPricePayoffs.lean) | 6 | The payoff in the uniform-price auction as a sum over the units |
| [TwoUnitPayoff](KrishnaMultiunitPrivate/TwoUnitPayoff.lean) | 11 | The expected payoffs of pp. 192-193, (13.5) and the derivative at the value |
| [TwoBidderUniform](KrishnaMultiunitPrivate/TwoBidderUniform.lean) | 14 | A criterion for symmetric equilibria with two bidders; order statistics of uniform draws |
| [ZeroPriceExample](KrishnaMultiunitPrivate/ZeroPriceExample.lean) | 18 | Example 13.1; low revenue equilibria and the number of bidders |
| [UnshadedBids](KrishnaMultiunitPrivate/UnshadedBids.lean) | 7 | An undominated equilibrium with a truthful second bid: Proposition 13.4 fails as printed |
| [SingleUnitUniform](KrishnaMultiunitPrivate/SingleUnitUniform.lean) | 14 | The uniform-price auction with single-unit demand (§13.4.2) and Problem 13.2 |
| [UniformPriceProblems](KrishnaMultiunitPrivate/UniformPriceProblems.lean) | 14 | Problems 13.1 and 13.3 |
| [DiscriminatoryPayoffs](KrishnaMultiunitPrivate/DiscriminatoryPayoffs.lean) | 14 | The payoff in the discriminatory auction, (13.7), convexity of the sets of values with the same bids |
| [CommonBidFunction](KrishnaMultiunitPrivate/CommonBidFunction.lean) | 5 | A bid function that is a best reply to two distributions makes them proportional |
| [DiscriminatoryInefficiency](KrishnaMultiunitPrivate/DiscriminatoryInefficiency.lean) | 14 | Proposition 13.7 |
| [DiscriminatoryConditions](KrishnaMultiunitPrivate/DiscriminatoryConditions.lean) | 11 | The first-order conditions (13.8)-(13.10), separability, iso-bid lines |
| [TwoBidderDiscriminatory](KrishnaMultiunitPrivate/TwoBidderDiscriminatory.lean) | 13 | Symmetric equilibria of the two-unit discriminatory auction, (13.6) |
| [BestBids](KrishnaMultiunitPrivate/BestBids.lean) | 19 | Best bids against a distribution of competing bids: single crossing and the envelope theorem |
| [SecondUnitAggression](KrishnaMultiunitPrivate/SecondUnitAggression.lean) | 10 | Bids on the second unit are more aggressive (p. 198); the multiuse model |
| [FlatDemands](KrishnaMultiunitPrivate/FlatDemands.lean) | 10 | Proposition 13.6 |
| [ConditionalMeanBid](KrishnaMultiunitPrivate/ConditionalMeanBid.lean) | 10 | Bidding the conditional mean of the value to be defeated |
| [DiscriminatorySingleUnit](KrishnaMultiunitPrivate/DiscriminatorySingleUnit.lean) | 14 | The discriminatory auction with single-unit demand (§13.5.2) |
| [LearningExample](KrishnaMultiunitPrivate/LearningExample.lean) | 14 | A uniform-price equilibrium of bidders with four kinds of values |
| [EnglishTwoUnits](KrishnaMultiunitPrivate/EnglishTwoUnits.lean) | 16 | English auctions of two units between two bidders with arbitrary strategies |
| [EnglishNonequivalence](KrishnaMultiunitPrivate/EnglishNonequivalence.lean) | 18 | No equilibrium of the English auction has the outcomes of that uniform-price equilibrium |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
