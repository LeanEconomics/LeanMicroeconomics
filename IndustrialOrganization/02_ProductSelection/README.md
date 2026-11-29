# TIOProductSelection

Formalization of Jean Tirole, *The Theory of Industrial Organization*, Chapter 2, "Product
Selection, Quality, and Advertising", pp. 95-131, with the Review Exercises whose first tag is
`[2]` (Exercises 7, 8 and 9, pp. 462-463): vertical and horizontal differentiation, the
characteristics and CES approaches (§2.1); Spence's quality distortion, Swan's durability theorem,
the Dorfman-Steiner condition, under- and overprovision of quality, and too few or too many
products (§2.2); moral hazard with informed consumers, the lemons problem, Wilson's used-car market
and the informational externality behind §2.3.3 (§2.3); and the supplementary section on repeat
purchases: goodwill and introductory offers, price and expenditure signalling, Klein-Leffler-Shapiro
quality premia and the Kreps-Milgrom-Roberts-Wilson reputation model in two and `T` periods
(§2.6), with every in-text exercise (2.1-2.9). The audit passed **169 theorems and 301
declarations across 14 modules**. Verbal, graphical and cited items (most of §2.3.2-§2.5) are
listed in the [source map](docs/source-map.md); departures are in
[corrections](docs/corrections.md). OPEN: p. 132 (end of the references) is not in the source copy.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirements, no copies) MWG Chapter 13 (`MWGAdverseSelection`: the conditional mean and the
acceptance sets of the lemons market, in `Lemons`), Tirole Chapter 1 (`TIOMonopoly`: monopoly
prices and their monotonicity in marginal cost, total and consumer surplus, Exercise 1.1) and,
through them, MWG Chapter 12 (`MWGMarketPower`: `monopolyProfit`) and the MWG and Kreps chapters
they require. See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ProductSpace](TIOProductSelection/ProductSpace.lean) | 15 | §2.1: vertical demand, two qualities, the linear city, Figure 2.2d, characteristics, CES |
| [QualityChoice](TIOProductSelection/QualityChoice.lean) | 10 | §2.2.1: (2.1)-(2.4), Spence's under- and oversupply, perfect-substitute services |
| [QualityApplications](TIOProductSelection/QualityApplications.lean) | 23 | §2.2.1.1: Swan, Dorfman-Steiner, footnotes 6 and 8, Exercises 2.1-2.2, under- and overprovision |
| [ProductDiversity](TIOProductSelection/ProductDiversity.lean) | 10 | §2.2.2: nonappropriability, Remarks 2 and 4, Exercise 2.3 |
| [MoralHazard](TIOProductSelection/MoralHazard.lean) | 14 | §2.3.1.1: moral hazard, informed consumers, footnotes 11-13, Exercise 2.4, §2.3.3.1 externality |
| [Lemons](TIOProductSelection/Lemons.lean) | 7 | §2.3.1.2: Robinson and Friday, footnote 16 |
| [UsedCars](TIOProductSelection/UsedCars.lean) | 18 | Exercise 2.5 (i)-(v) and the correction to the Answers |
| [Goodwill](TIOProductSelection/Goodwill.lean) | 15 | §2.6.1.1: goodwill, Figure 2.3, footnote 39, Exercise 2.6 |
| [Signaling](TIOProductSelection/Signaling.lean) | 10 | §2.6.1.2: revealing and pooling equilibria, footnote 42, the Remark |
| [SignalingTwoTypes](TIOProductSelection/SignalingTwoTypes.lean) | 6 | Exercise 2.7 (i)-(ii) |
| [QualityPremia](TIOProductSelection/QualityPremia.lean) | 10 | §2.6.2.1: Klein-Leffler-Shapiro, bootstrap and finite-horizon equilibria |
| [Reputation](TIOProductSelection/Reputation.lean) | 6 | §2.6.2.2: the two-period KMRW model, Exercise 2.8 |
| [ReputationT](TIOProductSelection/ReputationT.lean) | 7 | Exercise 2.9: the `T`-period model |
| [ReviewExercises](TIOProductSelection/ReviewExercises.lean) | 18 | Review Exercises 7, 8 and 9 |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
