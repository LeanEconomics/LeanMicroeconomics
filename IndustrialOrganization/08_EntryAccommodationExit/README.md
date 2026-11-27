# TIOEntryAccommodationExit

Formalization of Jean Tirole, *The Theory of Industrial Organization*, Chapter 8, "Entry,
Accommodation, and Exit", pp. 305-360, with the chapter's Answers and Hints (pp. 352-355) and
the Review Exercises whose first tag is `[8]` (Exercises 28, 29, 30, 32, 33 and 34,
pp. 468-469): fixed versus sunk costs, contestability and the war of attrition (§8.1); the
Stackelberg-Spence-Dixit model of blockaded, deterred and accommodated entry, multiple
incumbents and other forms of capital (§8.2); the taxonomy of business strategies (§8.3) and
its applications (§8.4); prices versus quantities (§8.5); capital accumulation, equations
(8.1)-(8.13), and product proliferation, preemption and the persistence of monopoly (§8.6),
with every in-text exercise (8.1-8.10). The audit passed **551 theorems and 813
declarations across 15 modules**. Verbal, graphical and cited items are listed in the
[source map](docs/source-map.md); departures and book errors are in
[corrections](docs/corrections.md). Pages 304 and 360 are not in the source copy and carry no
mathematics; results Tirole only cites are recorded as OPEN in the source map.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirement, no copies) Tirole Chapter 7 (`TIOProductDifferentiation`: the linear city, location
choice) and, through it, Tirole Chapter 5 (`TIOShortRunPriceCompetition`: Nash equilibrium,
two-stage subgame perfection, strategic complements and substitutes, Cournot, capacity games),
Tirole Chapter 1 (`TIOMonopoly`: monopoly pricing) and MWG Chapter 12 (`MWGMarketPower`:
capacity constraints, Bertrand with costs, weak dominance). See
[third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Contestability](TIOEntryAccommodationExit/Contestability.lean) | 46 | Introduction, §8.1.1-§8.1.2: fixed vs sunk costs (Weitzman), feasible and sustainable configurations, perfect contestability, the unique sustainable configuration, footnotes 8 and 12, Exercises 8.1, 8.2(i)-(ii) |
| [WarOfAttrition](TIOEntryAccommodationExit/WarOfAttrition.lean) | 69 | §8.1.3: war of attrition, symmetric equilibrium hazard, footnote 14, rent dissipation, Whinston exit biases, Ghemawat-Nalebuff (footnotes 18, 20), Exercise 8.2(iii) |
| [StackelbergSpenceDixit](TIOEntryAccommodationExit/StackelbergSpenceDixit.lean) | 95 | §8.2.1-§8.2.2.1: Stackelberg SPE, blockaded/deterred/accommodated entry, the deterrence threshold, Dixit (1980), welfare remarks, footnotes 22-27, Exercises 8.3-8.4 |
| [MultipleIncumbents](TIOEntryAccommodationExit/MultipleIncumbents.lean) | 38 | §8.2.2.2-§8.2.3: subscription game, Gilbert-Vives, Exercise 8.5, buyout, learning by doing (Exercise 8.6) |
| [Taxonomy](TIOEntryAccommodationExit/Taxonomy.lean) | 59 | §8.3: stability, deterrence and accommodation decompositions, tough/soft, top dog / puppy dog / lean and hungry / fat cat, Figure 8.10, inducement of exit, footnotes 37-45, Exercise 8.7 |
| [Applications](TIOEntryAccommodationExit/Applications.lean) | 37 | §8.4 Examples 1-7: Gelman-Salop, differentiation, learning by doing, price leadership, most-favored-customer clause, multimarket oligopoly, quotas, Exercises 8.8-8.9 |
| [TyingAndCompatibility](TIOEntryAccommodationExit/TyingAndCompatibility.lean) | 22 | §8.4 Examples 8-9: tying (Whinston), systems compatibility (Matutes-Regibeau) |
| [PricesVersusQuantities](TIOEntryAccommodationExit/PricesVersusQuantities.lean) | 9 | §8.5: strategic complements and substitutes in quantity and price games, footnote 70 |
| [CapitalAccumulation](TIOEntryAccommodationExit/CapitalAccumulation.lean) | 54 | §8.6.1.1: Eaton-Lipsey rent dissipation (8.1)-(8.5), Maskin-Tirole contestability (8.6), dynamics of Cournot (8.7)-(8.13), footnote 74 |
| [CapitalAccumulationFiniteHorizon](TIOEntryAccommodationExit/CapitalAccumulationFiniteHorizon.lean) | 15 | §8.6.1.1, footnote 79: the finite-horizon alternating-move capacity game, its unique linear solution, slope and intercept bounds, contraction, convergence to the Markov perfect equilibrium |
| [CapitalAccumulationGames](TIOEntryAccommodationExit/CapitalAccumulationGames.lean) | 9 | §8.6.1.2: long-term capital-accumulation games, open-loop steady states, Markov pieces |
| [Preemption](TIOEntryAccommodationExit/Preemption.lean) | 55 | §8.6.2: preemption in the linear city, leader/follower values, T₂ (corrected), efficiency effect, spatial preemption credibility, persistence of monopoly, Exercise 8.10 |
| [ReviewExercises](TIOEntryAccommodationExit/ReviewExercises.lean) | 23 | Review Exercises 28, 29, 30, 32, 33 and 34 |
| [ProliferationExitCosts](TIOEntryAccommodationExit/ProliferationExitCosts.lean) | 6 | Exercise 8.10 (iii)-(iv) made precise: the apple-profit explanation of the factor 4, exit costs and entry deterrence by proliferation (threshold `3t/8r`) |
| [ReviewExercisesPrecise](TIOEntryAccommodationExit/ReviewExercisesPrecise.lean) | 14 | Review Exercises 30 (iii) (fixed entry cost, two timings), 32 (technology choice and entry, Spence-Dixit) and 33 (i), (iii) (welfare-raising predation; output test fails both ways) in chosen models |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
