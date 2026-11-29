# TIOProductDifferentiation

Formalization of Jean Tirole, *The Theory of Industrial Organization*, Chapter 7, "Product
Differentiation: Price Competition and Non-Price Competition", pp. 277-304, with the chapter's
Answers and Hints (pp. 300-301) and the Review Exercises whose first tag is `[7]` (Exercises 27
and 31, pp. 467-469): the linear city with linear and quadratic transport costs, price
equilibria and maximal differentiation (Hotelling, d'Aspremont-Gabszewicz-Thisse), and the
circular city with free entry (Salop) (§7.1); Hotelling's minimal differentiation (§7.1.3);
Chamberlin's monopolistic competition and excess capacity (§7.2); informative advertising
(Butters, Grossman-Shapiro) (§7.3); vertical differentiation and the Dixit-Stiglitz model
(§7.5), with every in-text exercise (7.1-7.4). The audit passed **375 theorems and 473
declarations across 13 modules**. Verbal, graphical and cited items are listed in the
[source map](docs/source-map.md); departures and book errors are in
[corrections](docs/corrections.md). OPEN: p. 300 (the end of §7.5.2 and the Answer to
Exercise 7.1) is not in the source copy; results Tirole only cites are recorded as OPEN in the
source map.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirements, no copies) Tirole Chapter 5 (`TIOShortRunPriceCompetition`: Nash equilibrium,
best responses, strategic complements, the Bertrand paradox), Tirole Chapter 2
(`TIOProductSelection`: the linear city and vertical-differentiation demands, the CES index) and,
through them, MWG Chapter 12 (`MWGMarketPower`: the linear city) and Tirole Chapter 1
(`TIOMonopoly`: elasticity and monopoly pricing). See
[third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [LinearCity](TIOProductDifferentiation/LinearCity.lean) | 57 | Introduction, §7.1.1.1: free entry, linear and quadratic transport, demands, (7.1)-(7.6), strategic complements, Bertrand at a common location (7.3)-(7.4) |
| [LinearCityGeneral](TIOProductDifferentiation/LinearCityGeneral.lean) | 13 | §7.1.1.1: general locations, price equilibrium (7.7)-(7.8), footnote 4, linear-cost discontinuity, Exercise 7.1 |
| [LocationChoice](TIOProductDifferentiation/LocationChoice.lean) | 38 | §7.1.1.2: reduced form (7.9), envelope decomposition (7.10)-(7.11), maximal differentiation, demand vs strategic effect, social optimum 1/4, 3/4 |
| [CostInvestment](TIOProductDifferentiation/CostInvestment.lean) | 6 | Exercise 7.2 (i)-(iii): asymmetric costs, reduced-form profits, direct and strategic effects of cost investment |
| [CircularCity](TIOProductDifferentiation/CircularCity.lean) | 52 | §7.1.2: Salop circular city, global price equilibrium, free entry, comparative statics, too many firms, footnote 7, Exercise 7.3, covered market |
| [CircularCityExercises](TIOProductDifferentiation/CircularCityExercises.lean) | 8 | Exercise 7.4: kinked residual demand and the kinked free-entry equilibrium |
| [MinimalDifferentiation](TIOProductDifferentiation/MinimalDifferentiation.lean) | 37 | §7.1.3: Hotelling minimal differentiation, footnote 12(a) (corrected), footnote 18 (three firms) |
| [MonopolisticCompetition](TIOProductDifferentiation/MonopolisticCompetition.lean) | 13 | §7.2: Chamberlin conditions, Salop violates (iii), perfect-symmetry axiom (footnote 19), excess capacity, Figures 7.3-7.4 |
| [InformativeAdvertising](TIOProductDifferentiation/InformativeAdvertising.lean) | 15 | §7.3.2.1: Butters, reach and cost of advertising, zero profit (7.12), optimal advertising, footnote 25 |
| [AdvertisingOligopoly](TIOProductDifferentiation/AdvertisingOligopoly.lean) | 43 | §7.3.2.2: Grossman-Shapiro, (7.13)-(7.17), global equilibrium, comparative statics, footnotes 27-29 |
| [VerticalDifferentiation](TIOProductDifferentiation/VerticalDifferentiation.lean) | 44 | §7.5.1: quality competition, price equilibrium, maximal quality differentiation, footnotes 35 and 37, the case θ̄ < 2θ_ (corrected) |
| [DixitStiglitz](TIOProductDifferentiation/DixitStiglitz.lean) | 15 | §7.5.2: consumer condition (7.18), constant elasticity, p = c/ρ (7.19), free entry (7.20)-(7.21), first best, footnote 40 |
| [ReviewExercises](TIOProductDifferentiation/ReviewExercises.lean) | 34 | Review Exercises 27 (bundling) and 31 (most-favoured-nation clause) |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
