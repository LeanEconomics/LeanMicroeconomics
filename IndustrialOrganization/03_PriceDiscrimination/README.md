# TIOPriceDiscrimination

Formalization of Jean Tirole, *The Theory of Industrial Organization*, Chapter 3, "Price
Discrimination", pp. 133-168, with the Answers and Hints and the Review Exercises whose first tag
is `[3]` (Exercises 10-18, pp. 463-465): perfect discrimination (§3.1); third-degree
discrimination, its welfare bounds, spatial discrimination and vertical controls (§3.2); two-part
tariffs, tie-in sales, fully nonlinear tariffs and quality discrimination (§3.3); and the
supplementary section on nonlinear prices with two types and with a continuum of types, Ramsey
prices, commodity bundling and monopoly insurance screening (§3.5), with every in-text exercise
(3.1-3.10). The audit passed **442 theorems and 630 declarations across 13 modules**. Verbal,
graphical and cited items are listed in the [source map](docs/source-map.md); departures and
book errors are in [corrections](docs/corrections.md). OPEN: items in the cropped right column of
pp. 141-147 of the source copy, and three results Tirole only cites (Chiang-Spatt,
Champsaur-Rochet, McAfee-McMillan-Whinston).

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirements, no copies) Tirole Chapter 1 (`TIOMonopoly`: monopoly pricing, surplus, elasticity,
the inverse-elasticity rule (1.1) and the constant-elasticity monopoly price, in
`PerfectDiscrimination`, `ThirdDegree` and `SpatialVertical`) and MWG Chapter 23
(`MWGMechanismDesign`: the optimal-contract problem of Example 23.F.1, `TypeDensity`, the
envelope and virtual-valuation machinery, in `NonlinearTwoType`, `NonlinearContinuum` and
`NonlinearTariffShape`) and, through them, MWG Chapters 12, 10, 22, 21 and the MWG and Kreps
chapters they require. See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [PerfectDiscrimination](TIOPriceDiscrimination/PerfectDiscrimination.lean) | 31 | §3.1: unit demands, two-part tariff extracting the surplus, personalised fees and prices, unknown valuations, footnote 4, Exercise 3.1 |
| [ThirdDegree](TIOPriceDiscrimination/ThirdDegree.lean) | 29 | §3.2.1-§3.2.2: inverse elasticities, (3.1)-(3.2), footnote 6, linear demands (Robinson, Schmalensee), the caveat |
| [SpatialVertical](TIOPriceDiscrimination/SpatialVertical.lean) | 17 | §3.2.3: spatial pass-through, arbitrage, Exercise 3.2, vertical controls |
| [TwoTypeModel](TIOPriceDiscrimination/TwoTypeModel.lean) | 26 | §3.3.1: the two-type model, the quadratic example, demands and surpluses |
| [TwoPartTariff](TIOPriceDiscrimination/TwoPartTariff.lean) | 47 | §3.3.1.1-§3.3.1.4: perfect, linear and two-part pricing, the comparison, footnote 19, Exercises 3.3-3.4 |
| [TieIn](TIOPriceDiscrimination/TieIn.lean) | 21 | §3.3.1.5: tie-in sales as two-part tariffs, footnotes 24 and 26, Exercise 3.5 |
| [NonlinearTwoType](TIOPriceDiscrimination/NonlinearTwoType.lean) | 47 | §3.3.2, §3.5.1.1: fully nonlinear tariffs, Conclusions 1-3, (3.3)-(3.6), upward-binding IR |
| [QualityDiscrimination](TIOPriceDiscrimination/QualityDiscrimination.lean) | 15 | §3.3.3: quality as quantity, Conclusion 3', footnote 33, IR for the lowest type, waiting time |
| [NonlinearContinuum](TIOPriceDiscrimination/NonlinearContinuum.lean) | 39 | §3.5.1.2: (3.7)-(3.15), envelope, necessity and sufficiency, a closed-form instance |
| [NonlinearTariffShape](TIOPriceDiscrimination/NonlinearTariffShape.lean) | 43 | §3.5.1.2-§3.5.1.3: concave tariffs, quantity discounts, footnote 56, hazard rates, general `V(q, θ)`, Exercise 3.7, quantity premia, Ramsey prices |
| [Bundling](TIOPriceDiscrimination/Bundling.lean) | 34 | §3.5.2: mixed and pure bundling, Schmalensee, footnotes 60, 62, 64, Exercises 3.8 and 3.10 |
| [InsuranceScreening](TIOPriceDiscrimination/InsuranceScreening.lean) | 47 | §3.5.3: Borch, (3.16)-(3.17), Stiglitz's conclusion, existence, Figure 3.8 |
| [ReviewExercises](TIOPriceDiscrimination/ReviewExercises.lean) | 46 | Review Exercises 10-18 |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
