# BorgersRobustDesign

A Lean formalisation of Chapter 10 of Tilman Börgers, *An Introduction to the Theory of
Mechanism Design* (2015): type spaces, belief hierarchies and the space of finite types; the
revelation principle and the existence of equilibrium without a common prior; belief revelation
and side bets; implementability on rich type spaces and ex post implementability; dominance of
mechanisms; random dictatorship and random dictatorship with compromise; and the problems.
Beliefs have finite support. The universal type space is not constructed: each result is stated
for every type space with the property that its proof uses.

The library has **478 theorems** (696 declarations). It depends on Mathlib,
`../06_BayesianDesign`, `../08_VotingInterdependence`, `../10_RobertsHylland` and
`../../MicroeconomicTheory/08_SimultaneousMoveGames`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Lotteries](BorgersRobustDesign/Lotteries.lean) | 45 | lotteries with finite support: expected values, compound lotteries, probabilities of events, independent draws, vectors with one distinguished coordinate |
| [TypeSpaces](BorgersRobustDesign/TypeSpaces.lean) | 20 | Definitions 10.2-10.4 and 10.7-10.13: type spaces, belief-closed subsets, common priors, mechanisms, Bayesian and ex post Bayesian equilibria; direct mechanisms with payments |
| [Hierarchies](BorgersRobustDesign/Hierarchies.lean) | 11 | Definition 10.1: coherent hierarchies of beliefs; the hierarchy of a type; a hierarchy determines the belief about types and hierarchies of the others |
| [FiniteTypes](BorgersRobustDesign/FiniteTypes.lean) | 19 | Definition 10.6: the space of finite types, constructed; every type vector lies in a finite belief-closed subset; large variety of certainties |
| [CommonPrior](BorgersRobustDesign/CommonPrior.lean) | 29 | Proposition 10.1; displays (10.6) and (10.8), with the misprint in (10.8); the Crémer-McLean condition; no common prior on the space of finite types |
| [RevelationPrinciple](BorgersRobustDesign/RevelationPrinciple.lean) | 13 | Propositions 10.2-10.4; examples of mechanisms with and without belief-independent equilibria |
| [EquilibriumExistence](BorgersRobustDesign/EquilibriumExistence.lean) | 17 | Proposition 10.5 and Problem 10.13(a): every finite mechanism has a Bayesian equilibrium on the space of finite types |
| [BeliefRevelation](BorgersRobustDesign/BeliefRevelation.lean) | 9 | Proposition 10.6: only the incentive constraints between types with the same belief restrict what can be implemented; interim and expected payments; no full extraction |
| [SellerExample](BorgersRobustDesign/SellerExample.lean) | 30 | the example of Section 10.2 with Figures 10.1-10.5: the optimal mechanism, its uniqueness, and the example as an instance of Propositions 10.1 and 10.6 |
| [TypeSpaceClaims](BorgersRobustDesign/TypeSpaceClaims.lean) | 13 | random payoff types, payoff-irrelevant information, type spaces from a prior, the space of finite types is infinite, linear independence of beliefs |
| [SideBets](BorgersRobustDesign/SideBets.lean) | 26 | Proposition 10.7 with corrected signs: bets between two agents on the types of the others, of any size |
| [SideBetExamples](BorgersRobustDesign/SideBetExamples.lean) | 15 | when agents can bet: independent beliefs; no bets with a common prior; an example; Proposition 10.7 is false with the printed signs |
| [RobustExPost](BorgersRobustDesign/RobustExPost.lean) | 17 | Propositions 10.8 and 10.9: outcomes that depend only on payoff types; the missing assumption in Proposition 10.9 |
| [RobustOptimal](BorgersRobustDesign/RobustOptimal.lean) | 4 | Section 10.8: optimal mechanisms with a common prior in two steps; the role of the designer's beliefs |
| [DominanceOrder](BorgersRobustDesign/DominanceOrder.lean) | 8 | Definitions 10.14-10.16: welfare functions, the ranking of mechanisms, undominated mechanisms |
| [DominanceBets](BorgersRobustDesign/DominanceBets.lean) | 11 | equilibria with prescribed strategies for some types; a bet of two agents about their own types; it improves every mechanism |
| [DominanceUnbounded](BorgersRobustDesign/DominanceUnbounded.lean) | 12 | Propositions 10.10 and 10.11: no undominated mechanisms for interim Pareto welfare and for revenue |
| [DominanceSurplus](BorgersRobustDesign/DominanceSurplus.lean) | 4 | the ex post sum of utilities: undominated mechanisms exist |
| [DominanceFixedPrice](BorgersRobustDesign/DominanceFixedPrice.lean) | 17 | Problem 10.13(b): a price chosen by the seller and a fixed price |
| [DominanceUnanimity](BorgersRobustDesign/DominanceUnanimity.lean) | 9 | Problem 10.13(c): a vote which dominates a constant mechanism in the interim sense, not ex post |
| [VotingModel](BorgersRobustDesign/VotingModel.lean) | 30 | The voting model of Section 10.11: utilities, positive and negative unanimity (Definition 10.17), random dictatorship (Definitions 10.18, 10.19) and its equilibrium, ex post equity of a candidate |
| [VotingWelfare](BorgersRobustDesign/VotingWelfare.lean) | 4 | The ranking of Definition 10.16 in the voting model: interim and ex post Pareto welfare, ex post equity (Definition 10.21) |
| [RandomCompromise](BorgersRobustDesign/RandomCompromise.lean) | 35 | Random dictatorship with compromise (Definition 10.20), truthful strategies, weakly dominated strategies |
| [RandomCompromiseEquilibrium](BorgersRobustDesign/RandomCompromiseEquilibrium.lean) | 21 | Existence of truthful equilibria in which nobody lists his worst candidate, the claims of p. 198, unanimity and equity of truthful outcomes |
| [RandomCompromiseTypes](BorgersRobustDesign/RandomCompromiseTypes.lean) | 7 | Special types in large type spaces, equilibria with prescribed strategies at these types, utility functions with given ranks |
| [RandomCompromiseDominates](BorgersRobustDesign/RandomCompromiseDominates.lean) | 8 | Propositions 10.13 and 10.15 for any number of agents, at least three candidates and all weights; the book's cases |
| [RandomCompromiseLimits](BorgersRobustDesign/RandomCompromiseLimits.lean) | 6 | Truthful equilibria which elect the worst candidate; endnote 8 refuted, and proved for common priors |
| [RandomCompromiseNumbers](BorgersRobustDesign/RandomCompromiseNumbers.lean) | 21 | The example in the proofs of Propositions 10.13 and 10.15: exact conditions on `η`, ex post equity, the three cases of the proof |
| [RandomDictatorshipUndominated](BorgersRobustDesign/RandomDictatorshipUndominated.lean) | 6 | Proposition 10.14: no mechanism ex post Pareto dominates random dictatorship |
| [VotingHylland](BorgersRobustDesign/VotingHylland.lean) | 11 | Proposition 10.12 (Hylland's theorem) for type spaces, from `BorgersRobertsHylland`; the dominating equilibrium has to depend on beliefs |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
