# TIOShortRunPriceCompetition

Formalization of Jean Tirole, *The Theory of Industrial Organization*, Chapter 5, "Short-Run
Price Competition", pp. 209-238, with the Introduction to Part II, "Strategic Interaction"
(pp. 204-208), the Answers and Hints and the Review Exercises whose first tag is `[5]`
(Exercises 20-26, pp. 466-467): Nash equilibrium, reaction functions and strategic
complements/substitutes; the Bertrand paradox and its Edgeworth solution (§5.1-§5.2);
rationing rules, decreasing returns and capacity constraints, with two-stage capacity-price
games (§5.3); traditional Cournot analysis (§5.4); concentration indices and industry
profitability (§5.5); and the supplementary section on quantity competition: Cournot
existence, uniqueness and limit behaviour, the capacity-constrained price game with Lemmas 1-3
and Kreps-Scheinkman, Davidson-Deneckere and Gertner (§5.7), with every in-text exercise
(5.1-5.9). The audit passed **585 theorems and 745 declarations across 14 modules**. Verbal,
graphical and cited items are listed in the [source map](docs/source-map.md); departures and
book errors are in [corrections](docs/corrections.md). OPEN: results Tirole only cites
(Novshek-Sonnenschein, Novshek, Allen-Hellwig, Vives, Dasgupta-Maskin existence, uniqueness of
the Kreps-Scheinkman capacities, Gertner's uniqueness and decreasing-returns cases, Stahl), and
Exercise 5.9(i) for joint mixed strategies over `(q, p)` with under-production and a common
price atom under tie rules that give a firm more than half the demand or residual demand that
falls with the price (proved for efficient and proportional rationing with equal sharing).

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirements, no copies) MWG Chapter 12 (`MWGMarketPower`: Bertrand and Cournot games, the
capacity-constrained price game, Cournot best responses and existence, the linear city, entry
and repeated Bertrand) with, through it, MWG Chapters 8-10, and Tirole Chapter 1
(`TIOMonopoly`: elasticity, consumer surplus, monopoly pricing). See
[third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [StrategicInteraction](TIOShortRunPriceCompetition/StrategicInteraction.lean) | 21 | Introduction to Part II: Nash equilibrium (1), indifference principle, two-stage SPE, (2)-(5), strategic complements and substitutes |
| [BertrandParadox](TIOShortRunPriceCompetition/BertrandParadox.lean) | 36 | §5.1-§5.2: Bertrand profit (5.1), the Bertrand paradox, footnote 1, asymmetric costs and Exercise 5.1, footnotes 37-38, Edgeworth |
| [RationingRules](TIOShortRunPriceCompetition/RationingRules.lean) | 29 | §5.3.1-§5.3.2: competitive supply, efficient and proportional rationing, footnotes 4, 5 and 7, the competitive price is not an equilibrium |
| [CapacityExample](TIOShortRunPriceCompetition/CapacityExample.lean) | 40 | §5.3.2.1-§5.3.4: the capacity-constrained example, (5.2)-(5.3), Exercise 5.2, two-stage game = Cournot, Hotelling reduced form |
| [CournotOligopoly](TIOShortRunPriceCompetition/CournotOligopoly.lean) | 44 | §5.4: Cournot equilibrium, (5.4)-(5.13), Lerner index, footnotes 14-15, cost comparative statics, n firms |
| [CournotExercises](TIOShortRunPriceCompetition/CournotExercises.lean) | 16 | §5.4: Exercises 5.3-5.5 |
| [ConcentrationIndices](TIOShortRunPriceCompetition/ConcentrationIndices.lean) | 52 | §5.5-§5.6: concentration ratio, Herfindahl and entropy indices, Encaoua-Jacquemin properties, footnote 17, (5.14)-(5.15), Exercises 5.6-5.8 |
| [CournotExistence](TIOShortRunPriceCompetition/CournotExistence.lean) | 40 | §5.7.1.1-§5.7.1.2: existence (both approaches), footnotes 20-21, 23-24, uniqueness |
| [CournotLimit](TIOShortRunPriceCompetition/CournotLimit.lean) | 15 | §5.7.1.3: Novshek-Sonnenschein free entry, footnote 27, Hart islands |
| [KSPriceGame](TIOShortRunPriceCompetition/KSPriceGame.lean) | 32 | §5.7.2.1: capacity-constrained price game, Lemmas 1-2, pure-strategy region, proportional rationing, footnote 30 |
| [KrepsScheinkman](TIOShortRunPriceCompetition/KrepsScheinkman.lean) | 54 | §5.7.2.1-§5.7.2.2: mixed strategies, Lemma 3, (5.16)-(5.17), footnotes 31-34, Kreps-Scheinkman |
| [RationingTiming](TIOShortRunPriceCompetition/RationingTiming.lean) | 63 | §5.7.2.3-§5.7.2.5: Davidson-Deneckere, Gertner, Exercise 5.9 |
| [GertnerGeneral](TIOShortRunPriceCompetition/GertnerGeneral.lean) | 53 | Exercise 5.9 (i) for joint mixed strategies over `(q, p)`: equal payoffs, zero profit without under-production, without common atoms, and in general under half-share ties and monotone residual demand (efficient, proportional rationing) |
| [ReviewExercises](TIOShortRunPriceCompetition/ReviewExercises.lean) | 90 | Review Exercises 20-26 |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
