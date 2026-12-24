# KrishnaInterdependentValues

A Lean formalisation of Chapter 6 of Vijay Krishna, *Auction Theory* (2nd edition, 2010): the
symmetric model with interdependent values and affiliated signals, the equilibria of the
second-price, English and first-price auctions as games of incomplete information, the ranking
of their expected revenues, the winner's curse, efficiency under single crossing, and the
examples and problems of the chapter.

The library has **551 theorems** (771 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations` and `KrishnaPrivateValues`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [SymmetricModel](KrishnaInterdependentValues/SymmetricModel.lean) | 42 | the symmetric model with interdependent values and affiliated signals; types, laws and beliefs |
| [HighestSignal](KrishnaInterdependentValues/HighestSignal.lean) | 16 | the highest signal of the others: its law given the own signal, and conditional expectations given both |
| [ValueFunction](KrishnaInterdependentValues/ValueFunction.lean) | 26 | the function `v(x, y)` of (6.3), its monotonicity, and when `v(x, x)` is strictly increasing |
| [EnglishStrategies](KrishnaInterdependentValues/EnglishStrategies.lean) | 18 | the strategies (6.4)-(6.5), signals inferred from exits, and histories on the equilibrium path |
| [SealedBidGames](KrishnaInterdependentValues/SealedBidGames.lean) | 14 | sealed-bid auctions with interdependent values as games; symmetric equilibrium; expected profits |
| [EnglishEquilibrium](KrishnaInterdependentValues/EnglishEquilibrium.lean) | 16 | Proposition 6.2 as an ex post equilibrium; two bidders; private values |
| [HazardRates](KrishnaInterdependentValues/HazardRates.lean) | 40 | `g(y given x)`, `G(y given x)`, equation (6.1), and regularity for the first-price auction |
| [RateDistribution](KrishnaInterdependentValues/RateDistribution.lean) | 36 | the distribution function `exp(-∫ r)` for a rate `r`, and the differential equation of its means |
| [FirstPriceEquilibrium](KrishnaInterdependentValues/FirstPriceEquilibrium.lean) | 25 | equations (6.6)-(6.7) and Proposition 6.3 |
| [SecondPriceEquilibrium](KrishnaInterdependentValues/SecondPriceEquilibrium.lean) | 10 | Proposition 6.1, its uniqueness, and failure of dominance |
| [RevenueFormulas](KrishnaInterdependentValues/RevenueFormulas.lean) | 20 | expected revenues of the three auctions as expected payments |
| [RevenueRanking](KrishnaInterdependentValues/RevenueRanking.lean) | 35 | Propositions 6.4-6.6, (6.8)-(6.9), cases of equality, and the winner's curse in equilibrium |
| [WinnersCurse](KrishnaInterdependentValues/WinnersCurse.lean) | 11 | equations (6.1)-(6.2), the winner's curse, and its growth with the number of bidders |
| [GeneralValues](KrishnaInterdependentValues/GeneralValues.lean) | 4 | uncertain values `V_i` replaced by their conditional expectations given all signals |
| [IndependentSignals](KrishnaInterdependentValues/IndependentSignals.lean) | 24 | independent signals as a special case; Proposition 2.2 from Proposition 6.3 |
| [RegretAndUniqueness](KrishnaInterdependentValues/RegretAndUniqueness.lean) | 12 | regret in the sealed-bid auctions, uniqueness of the solution of (6.6), three-bidder example of nonequivalence |
| [TwoBidders](KrishnaInterdependentValues/TwoBidders.lean) | 22 | the symmetric model with two bidders and a joint density on a bounded square |
| [MineralRights](KrishnaInterdependentValues/MineralRights.lean) | 4 | Bayes' rule for a common value, and signals uniform on `[0, cV]` |
| [ThreeBidderExample](KrishnaInterdependentValues/ThreeBidderExample.lean) | 19 | Example 6.1 |
| [NoisySignals](KrishnaInterdependentValues/NoisySignals.lean) | 20 | Examples 6.2 and 6.3 |
| [Efficiency](KrishnaInterdependentValues/Efficiency.lean) | 13 | Example 6.4, the single crossing condition (6.10), and Proposition 6.7 |
| [ParabolaProblem](KrishnaInterdependentValues/ParabolaProblem.lean) | 21 | Problem 6.1 |
| [TwoBidderBeliefs](KrishnaInterdependentValues/TwoBidderBeliefs.lean) | 13 | two-bidder auctions with an arbitrary joint density: beliefs and expected profits |
| [LackOfAffiliation](KrishnaInterdependentValues/LackOfAffiliation.lean) | 23 | Problem 6.2 |
| [BiddingGap](KrishnaInterdependentValues/BiddingGap.lean) | 32 | Problem 6.3 |
| [ParetoCommonValue](KrishnaInterdependentValues/ParetoCommonValue.lean) | 22 | Problem 6.4 |
| [DiscreteSignals](KrishnaInterdependentValues/DiscreteSignals.lean) | 13 | Problem 6.5 |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
