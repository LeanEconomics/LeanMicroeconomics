# TopkisActivityGames

A Lean formalisation of Sections 5.4 to 5.6 of Donald M. Topkis, *Supermodularity and
Complementarity* (1998): activity optimization games with complementarity, their convexity and
comparative statics; the welfare, procurement, investment, activity selection and waste disposal
games, with the test for core membership by a minimum cut; and the network design and max-min
games, which have complementarities but need not be convex.

The library has **304 theorems** (455 declarations). It depends on Mathlib, `../01_Lattices`,
`../02_SupermodularFunctions`, `../03_ComparativeStatics`, `../05_NetworksPlanning`,
`../08_ConvexGames` and `../../MicroeconomicTheory/05_Production`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ActivityModel](TopkisActivityGames/ActivityModel.lean) | 32 | Section 5.4: activity optimization games, playable games, games with complementarity; Theorems 5.4.1 and 5.4.2; the reduced problems of the greedy algorithm |
| [ActivityParameters](TopkisActivityGames/ActivityParameters.lean) | 11 | Section 5.4: complementary and supermodular parameters; Theorems 5.4.3-5.4.5 and Corollary 5.4.1 |
| [ProcurementGame](TopkisActivityGames/ProcurementGame.lean) | 25 | lemmas for the examples; Section 5.5.2: production game with common procurement of inputs |
| [WelfareGame](TopkisActivityGames/WelfareGame.lean) | 26 | Section 5.5.1: general welfare game with public and private goods |
| [InvestmentGame](TopkisActivityGames/InvestmentGame.lean) | 18 | Section 5.5.3: investment and production game |
| [SelectionGame](TopkisActivityGames/SelectionGame.lean) | 35 | Section 5.5.4: activity selection game, its minimum cut problems, returns as a parameter, the trading game as a special case |
| [CoreMembership](TopkisActivityGames/CoreMembership.lean) | 17 | Section 5.5.4: the network for the membership problem and Theorem 5.5.1 |
| [WasteDisposalGame](TopkisActivityGames/WasteDisposalGame.lean) | 16 | Section 5.5.5: waste disposal game and the linear model of Shapley and Shubik |
| [DesignComparison](TopkisActivityGames/DesignComparison.lean) | 3 | Section 5.6, introduction: a game that is not convex is not the value of a problem with complementarity |
| [DesignModel](TopkisActivityGames/DesignModel.lean) | 15 | the network design game: paths, minimum cost, superadditivity, convexity with a single path for each player |
| [DesignFlows](TopkisActivityGames/DesignFlows.lean) | 23 | capacities and multicommodity flows: decomposition into paths, extreme point flows, `C(S)` as the minimum cost |
| [DesignExample](TopkisActivityGames/DesignExample.lean) | 24 | Example 5.6.1: the minimum costs, the game is not convex, the core is empty |
| [MaxMinGame](TopkisActivityGames/MaxMinGame.lean) | 19 | the max-min game: attainment, superadditivity |
| [MaxMinMixed](TopkisActivityGames/MaxMinMixed.lean) | 22 | the max-min game with mixed strategies, independent or joint; the minimax theorem |
| [MaxMinExample](TopkisActivityGames/MaxMinExample.lean) | 18 | Example 5.6.2: the values, the game is not convex, the core is empty; intervals and mixed strategies |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
