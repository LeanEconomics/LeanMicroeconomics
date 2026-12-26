# TopkisSupermodularGames

A Lean formalisation of Chapter 4 of Donald M. Topkis, *Supermodularity and Complementarity*
(1998): existence and lattice structure of the equilibrium points of supermodular and
quasisupermodular games, their dependence on parameters and on the set of players, the two
algorithms that approximate the least and greatest equilibrium points with their iteration
bounds, and the eight example games of Section 4.4.

The library has **426 theorems** (574 declarations). It depends on Mathlib, `../01_Lattices`,
`../02_SupermodularFunctions` and `../03_ComparativeStatics`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Definitions](TopkisSupermodularGames/Definitions.lean) | 1 | Games, feasible responses, best responses, equilibrium points, supermodular and quasisupermodular games (Section 4.1). |
| [GameNotation](TopkisSupermodularGames/GameNotation.lean) | 23 | the text of Section 4.1: projections and sections of `S`, product sets, best joint responses as products, complementarities; Lemma 4.2.1 |
| [FeasibleConditions](TopkisSupermodularGames/FeasibleConditions.lean) | 11 | conditions on the payoffs at feasible joint strategies only; supermodular games satisfy them; restricting the book's conditions to `S` is not enough |
| [BestResponses](TopkisSupermodularGames/BestResponses.lean) | 36 | Lemma 4.2.2 (a)-(h) for supermodular games, for finite `S`, and for quasisupermodular games with an arbitrary set of players |
| [EquilibriumExistence](TopkisSupermodularGames/EquilibriumExistence.lean) | 15 | fixed points on domains that vary with a parameter; Theorem 4.2.1 and its extensions; one player; compactness of the set of equilibrium points |
| [EquilibriumExamples](TopkisSupermodularGames/EquilibriumExamples.lean) | 12 | Examples 4.2.1-4.2.3 and strong equilibrium points |
| [ParametricGames](TopkisSupermodularGames/ParametricGames.lean) | 10 | Theorem 4.2.2: two counterexamples to the printed statement and the corrected versions |
| [AdditionalPlayers](TopkisSupermodularGames/AdditionalPlayers.lean) | 25 | Theorem 4.2.3 and its extensions |
| [AlgorithmChains](TopkisSupermodularGames/AlgorithmChains.lean) | 20 | the number of elements of a chain in a product; the iteration bounds of Section 4.3 and the effect of adding one element to `Sᵢ`; sets of integer vectors |
| [AlgorithmTools](TopkisSupermodularGames/AlgorithmTools.lean) | 10 | least elements, the game with the reversed order, limits of increasing sequences in compact sets, lower semicontinuity for finite and product sets |
| [SequentialRuns](TopkisSupermodularGames/SequentialRuns.lean) | 16 | Algorithm 4.3.1 as a recursion; its steps; facts for any increasing sequence of best responses |
| [SequentialOptimization](TopkisSupermodularGames/SequentialOptimization.lean) | 29 | Theorems 4.3.1 and 4.3.2, for supermodular and quasisupermodular games, from the least and from the greatest element |
| [SimultaneousOptimization](TopkisSupermodularGames/SimultaneousOptimization.lean) | 43 | Algorithm 4.3.2, Theorems 4.3.3 and 4.3.4, also for quasisupermodular games with an arbitrary set of players and from the greatest element |
| [AlgorithmExamples](TopkisSupermodularGames/AlgorithmExamples.lean) | 9 | Examples 4.3.1 and 4.3.4; best responses that do not converge; the stopping rule on p. 191; arbitrary best responses; an instance of Theorems 4.3.2 and 4.3.4 |
| [AlgorithmLimitExamples](TopkisSupermodularGames/AlgorithmLimitExamples.lean) | 18 | Examples 4.3.2 and 4.3.5: feasible sets that are not lower semicontinuous |
| [AlgorithmDiscontinuous](TopkisSupermodularGames/AlgorithmDiscontinuous.lean) | 18 | Examples 4.3.3 and 4.3.6: a payoff function that is not continuous |
| [GameTools](TopkisSupermodularGames/GameTools.lean) | 28 | games with `S = ×ᵢ Sᵢ`: supermodularity, existence, entry of players, monotone dependence on a parameter; dual games; increasing transformations of the payoffs |
| [GamePricing](TopkisSupermodularGames/GamePricing.lean) | 19 | Section 4.4.1: the pricing game, the conditions on the demand, the logarithmic version with unit costs as a parameter |
| [GamePricingEntry](TopkisSupermodularGames/GamePricingEntry.lean) | 7 | Section 4.4.1: prices decrease as firms enter; the argument of the book and two repairs |
| [GameProduction](TopkisSupermodularGames/GameProduction.lean) | 11 | Section 4.4.2: the production game with complementary products |
| [GameOligopoly](TopkisSupermodularGames/GameOligopoly.lean) | 11 | Section 4.4.3: the multimarket oligopoly |
| [GameArmsRace](TopkisSupermodularGames/GameArmsRace.lean) | 9 | Section 4.4.4: the arms race game |
| [GameSearch](TopkisSupermodularGames/GameSearch.lean) | 9 | Section 4.4.5: the trading partner search game |
| [GameConsumption](TopkisSupermodularGames/GameConsumption.lean) | 14 | Section 4.4.6: the optimal consumption game, cost allocation |
| [GameFacility](TopkisSupermodularGames/GameFacility.lean) | 6 | Section 4.4.7: the facility location game, measures of distance |
| [GameMinimumCut](TopkisSupermodularGames/GameMinimumCut.lean) | 16 | Section 4.4.8: the minimum cut game, reduced networks, the selection game |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
