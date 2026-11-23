# TIOMonopoly

Formalization of Jean Tirole, *The Theory of Industrial Organization*, Chapter 1, "Monopoly",
pp. 65-94, with the Review Exercises tagged `[1]` (pp. 461-462): monopoly pricing and the inverse
elasticity rule, comparative statics in marginal cost, the dead-weight loss, commodity taxation
and second-order conditions (§1.1.1); the multiproduct monopolist, goodwill, peak-load pricing
and learning by doing (§1.1.2); rent seeking (§1.3); and the supplementary section on durable
goods: recycling, leasing versus selling, the Coase problem, commitment devices and planned
obsolescence (§1.5), with Exercises 1.8-1.9 on the infinite-horizon model and the Appendix's
heuristic proof of the Coase conjecture. The appendix's argument is made rigorous in its printed
(no-gap) setting for profits from real time `ε` on; in that setting its assumptions are shown not
to force the first price to 0 (a counterexample), and the Coase conjecture is proved in the gap
case: as the period length goes to 0, every price of every stationary equilibrium converges to
the lowest valuation. Exercise 1.7's marginal condition is derived from optimality of the path by
a first-variation argument, no haggling is proved for general demands, and non-anonymous leasing
is solved in two periods (`Πˡ = Πˢ`). The audit passed **202 theorems and 284 declarations across
13 modules**. Verbal, graphical and cited items are listed in the
[source map](docs/source-map.md); departures are in [corrections](docs/corrections.md). OPEN
(cited results): Gul-Sonnenschein-Wilson's no-gap Coase conjecture (needs off-path buyer
optimality), and Hart-Tirole's longer-horizon leasing and renegotiation results.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirement, no copies) MWG Chapter 12 (`MWGMarketPower`: `monopolyProfit`,
`IsMonopolyOptimum`, `eq_12_B_4`, the bridge for marginal revenue equals marginal cost) and,
through it, MWG Chapter 10 (`MWGCompetitiveMarkets`) and the chapters they require. See
[third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Pricing](TIOMonopoly/Pricing.lean) | 26 | §1.1.1: (1.1)-(1.5), footnotes 3 and 6, constant elasticity, dead-weight loss, commodity taxation, `R''` |
| [PricingExercises](TIOMonopoly/PricingExercises.lean) | 19 | Exercises 1.1-1.4 and the Answers to 1.4 |
| [Multiproduct](TIOMonopoly/Multiproduct.lean) | 11 | §1.1.2: (1.6), separable costs, substitutes and complements, Exercise 1.5, goodwill |
| [DependentCosts](TIOMonopoly/DependentCosts.lean) | 10 | §1.1.2.2: Exercise 1.6 (peak-load pricing), learning by doing |
| [LearningCurve](TIOMonopoly/LearningCurve.lean) | 8 | Exercise 1.7 (continuous-time learning by doing) |
| [LearningVariational](TIOMonopoly/LearningVariational.lean) | 25 | Exercise 1.7 (i): first variation of the objective, the marginal condition from optimality |
| [DurableIntro](TIOMonopoly/DurableIntro.lean) | 10 | §1.1.3 seven-consumer example, footnote 17, §1.3 rent seeking, footnote 45 |
| [Recycling](TIOMonopoly/Recycling.lean) | 7 | §1.5.1: (1.7), the Lerner index under recycling |
| [LeasingSelling](TIOMonopoly/LeasingSelling.lean) | 14 | §1.5.2.1-§1.5.2.4: leasing versus selling, the two-period Coase problem, commitment, money-back guarantees, Exercise 1.10 |
| [CoaseLinear](TIOMonopoly/CoaseLinear.lean) | 12 | Exercises 1.8 (linear stationary equilibrium) and 1.9 (commitment, no haggling) |
| [CoaseAppendix](TIOMonopoly/CoaseAppendix.lean) | 29 | Appendix: (A1)-(A9), profits from real time `ε` vanish, the Coase conjecture in the gap case, instances |
| [Closer](TIOMonopoly/Closer.lean) | 24 | Commodity-tax sufficiency, no haggling for any demand, the no-gap appendix (prices vanish; counterexample for the first price), footnote 38 in two periods |
| [ReviewExercises](TIOMonopoly/ReviewExercises.lean) | 7 | Review Exercises 3, 4 and 5 |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
