# KrishnaEnglishEfficiency

A Lean formalisation of Chapter 9 and Appendix E of Vijay Krishna, *Auction Theory* (2nd
edition, 2010): the English auction with asymmetric bidders and interdependent values as a game,
the single and average crossing conditions, the existence of an efficient ex post equilibrium,
the examples and problems, and the matrices with dominant averages of Appendix E.

The library has **218 theorems** (314 declarations). It depends, through a Lake `path`
requirement, on `KrishnaFoundations`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [DominantAverages](KrishnaEnglishEfficiency/DominantAverages.lean) | 21 | Appendix E: matrices with dominant averages, Lemma E.1 and its weighted version, dominant diagonals |
| [Valuations](KrishnaEnglishEfficiency/Valuations.lean) | 19 | Interdependent valuations; the single and average crossing conditions and their relation (Sections 9.1, 9.3) |
| [ValuationExamples](KrishnaEnglishEfficiency/ValuationExamples.lean) | 12 | Separable, private, common and linear values; Problem 9.2; Figure 9.3 |
| [BreakEvenLocal](KrishnaEnglishEfficiency/BreakEvenLocal.lean) | 11 | Generalised break-even conditions; comparison of solutions and local existence |
| [BreakEvenPath](KrishnaEnglishEfficiency/BreakEvenPath.lean) | 29 | Existence and uniqueness of break-even paths at all prices; exit prices |
| [BreakEvenEquation](KrishnaEnglishEfficiency/BreakEvenEquation.lean) | 6 | Lemma 9.2 and the differential equation; Figure 9.1 |
| [ClockAuction](KrishnaEnglishEfficiency/ClockAuction.lean) | 27 | The English auction as a game; ex post equilibrium and efficiency; outcomes with regular plans |
| [SecondPriceAuction](KrishnaEnglishEfficiency/SecondPriceAuction.lean) | 6 | The second-price auction and its equivalence to the English auction with two bidders |
| [PrivateBidders](KrishnaEnglishEfficiency/PrivateBidders.lean) | 11 | Bidders who know their values; efficiency with private values |
| [BreakEvenStrategies](KrishnaEnglishEfficiency/BreakEvenStrategies.lean) | 20 | Inference from exit prices; Lemmas 9.1 and 9.3; Propositions 9.1 and 9.2 |
| [BreakEvenCounterexample](KrishnaEnglishEfficiency/BreakEvenCounterexample.lean) | 3 | Lemma 9.1 is false as printed |
| [LinearExamples](KrishnaEnglishEfficiency/LinearExamples.lean) | 13 | Examples 9.2 and 9.4; Problem 9.1 (a); Lemma 9.2 is false as printed |
| [WaitAndSee](KrishnaEnglishEfficiency/WaitAndSee.lean) | 14 | Example 9.3: an efficient equilibrium without break-even conditions |
| [OrderOfExits](KrishnaEnglishEfficiency/OrderOfExits.lean) | 9 | Bidders leave in the order of their values with separable values and in the symmetric model |
| [SingleCrossingInsufficient](KrishnaEnglishEfficiency/SingleCrossingInsufficient.lean) | 6 | Example 9.1: single crossing is not sufficient with three bidders |
| [IteratedElimination](KrishnaEnglishEfficiency/IteratedElimination.lean) | 11 | Problem 9.1 (b): iterated elimination of weakly dominated strategies |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
