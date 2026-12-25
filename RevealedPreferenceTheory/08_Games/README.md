# CEGames

A Lean formalisation of Chapter 10 and Section 12.2 of Christopher P. Chambers and Federico
Echenique, *Revealed Preference Theory* (2016): Nash rationalization of joint choice, team and
Pareto rationalization, zero-sum games, and Bayesian rationalization of mechanisms; the
equivalence of the Nash, utilitarian and maxmin theories of bargaining on division data; stable
aggregate matchings; and Nash bargaining with varying disagreement points.

The library has **256 theorems** (406 declarations). It depends on Mathlib, `../01_Foundations`
and `../02_AbstractChoice`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [GridCycles](CEGames/GridCycles.lean) | 7 | Tool for Theorems 10.4 and 10.6: line preferences on a grid without strict cycles extend to one preference |
| [JointChoice](CEGames/JointChoice.lean) | 20 | Game forms, joint choice functions, Nash rationalization, persistence axioms, lines, joins and meets (pp. 143-144) |
| [NashRationalization](CEGames/NashRationalization.lean) | 11 | Theorems 10.5, 10.1 and 10.2 |
| [TwoPlayerGrid](CEGames/TwoPlayerGrid.lean) | 5 | Two players: squares of profiles and a common preference relation |
| [ZeroSum](CEGames/ZeroSum.lean) | 3 | Zero-sum rationalization and Theorem 10.6 |
| [ParetoTeam](CEGames/ParetoTeam.lean) | 6 | Pareto and team rationalization, Theorems 10.3 and 10.4 |
| [NashExamples](CEGames/NashExamples.lean) | 25 | Concrete joint choice functions: instances and counterexamples for Theorems 10.1-10.6 |
| [NashDomains](CEGames/NashDomains.lean) | 7 | Independence of the axioms, line-closed domains, condition gamma, one budget |
| [BayesianMechanism](CEGames/BayesianMechanism.lean) | 10 | Bayesian environments and Theorem 10.7 with its proof steps |
| [MatchingGraphs](CEGames/MatchingGraphs.lean) | 9 | aggregate matchings, their graphs, minimal paths and minimal cycles, the printed and the repaired definition |
| [MatchingOrientation](CEGames/MatchingOrientation.lean) | 20 | stable matchings as assignments of entries to rows or columns; necessity in Theorem 10.9 |
| [MatchingTheorem](CEGames/MatchingTheorem.lean) | 14 | Theorem 10.9 with a complete proof, the printed version refuted, the example on p. 155 |
| [MatchingIntuition](CEGames/MatchingIntuition.lean) | 9 | orientation of the graph by preferences: right angles, flows on cycles, edges that leave a cycle |
| [MatchingTransfers](CEGames/MatchingTransfers.lean) | 6 | matchings with transfers, definitions of optimality for one side, changes along a cycle |
| [MatchingOptimal](CEGames/MatchingOptimal.lean) | 12 | matchings optimal for one side and matchings with transfers: equivalence with the absence of minimal cycles |
| [BargainingSupergradients](CEGames/BargainingSupergradients.lean) | 9 | maximizers of the Nash product characterized by supergradients, uniqueness, weighted sums |
| [BargainingPolynomial](CEGames/BargainingPolynomial.lean) | 24 | Proposition 12.2: Nash bargaining with varying disagreement points, corrected, and counterexamples |
| [BargainingDivision](CEGames/BargainingDivision.lean) | 18 | division of money among several agents: definitions; rationalizable data are comonotonic |
| [BargainingConstruction](CEGames/BargainingConstruction.lean) | 13 | Theorem 10.8: construction of utilities that equalize utilities and marginal utilities in every observation |
| [BargainingEquivalence](CEGames/BargainingEquivalence.lean) | 28 | Theorem 10.8, one profile for all aggregators, observational equivalence, unobserved disagreement points |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
