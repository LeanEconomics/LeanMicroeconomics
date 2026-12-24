# TopkisConvexGames

A Lean formalisation of Sections 5.1 to 5.3 of Donald M. Topkis, *Supermodularity and
Complementarity* (1998): the core of a convex game and the greedy algorithm, the Shapley value,
large cores, games with a parameter and population monotonic allocation schemes; the extreme
points of the core, their order relations, adjacency and paths; and the monopoly, surplus
sharing, landing fee and trading games.

The library has **410 theorems** (553 declarations). It depends on Mathlib, `../01_Lattices` and
`../02_SupermodularFunctions`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Definitions](TopkisConvexGames/Definitions.lean) | 1 | Cooperative and convex games, the core, the greedy algorithm, the Shapley value, tight sets (Section 5.1). |
| [GreedyAlgorithm](TopkisConvexGames/GreedyAlgorithm.lean) | 29 | permutations and the sets of first players, a permutation for every chain of coalitions, sums of greedy payoffs, exchange of two consecutive players |
| [CoreBasics](TopkisConvexGames/CoreBasics.lean) | 19 | convex games and marginal values, superadditivity, subgames, the core as a compact convex set, cost games, empty core, instances |
| [CoreGreedy](TopkisConvexGames/CoreGreedy.lean) | 21 | Theorem 5.2.1(a)(b), Lemmas 5.2.1 and 5.2.2, Theorems 5.2.2 and 5.2.3, maximization of weighted sums over the core |
| [ShapleyValue](TopkisConvexGames/ShapleyValue.lean) | 19 | Shapley's axioms, existence and uniqueness, average of the greedy payoffs, Theorem 5.2.1(c), a Shapley value outside the core |
| [CoreExtremePoints](TopkisConvexGames/CoreExtremePoints.lean) | 12 | Theorem 5.2.4: extreme points, their number, convex combinations of n + 1 and of n greedy payoff vectors |
| [EpsilonCore](TopkisConvexGames/EpsilonCore.lean) | 19 | the g-ε-core and Theorem 5.2.5, the largest ε, examples of g |
| [LargeCores](TopkisConvexGames/LargeCores.lean) | 5 | Theorem 5.2.6: convex games are the games with a totally large core |
| [ParameterGames](TopkisConvexGames/ParameterGames.lean) | 22 | Section 5.2.2: Theorem 5.2.7, selections from the cores, population monotonic allocation schemes, Theorem 5.2.8 |
| [Polymatroids](TopkisConvexGames/Polymatroids.lean) | 17 | polymatroids and their bases, relation with cores, the greedy algorithm, extreme points, converse of Dunstan and Welsh |
| [StructureTight](TopkisConvexGames/StructureTight.lean) | 35 | the excess function and core membership, tight sets as a sublattice and the converse, the sets B(y, i) and C(y, i), the relation of a payoff vector, transfers inside the core |
| [StructureOrder](TopkisConvexGames/StructureOrder.lean) | 38 | compatible permutations, exchanges, Theorem 5.2.9, the text on p. 230, Theorem 5.2.10 |
| [StructureAlgorithm](TopkisConvexGames/StructureAlgorithm.lean) | 17 | Algorithm 5.2.1 as a transition system, Theorem 5.2.11, numbers of iterations, certificates for extreme points |
| [AdjacentPolyhedra](TopkisConvexGames/AdjacentPolyhedra.lean) | 11 | adjacent extreme points by line segments, as faces and by the rank n - 1, for polyhedra and for the core |
| [AdjacentCore](TopkisConvexGames/AdjacentCore.lean) | 17 | Theorem 5.2.12, the number of adjacent extreme points and the sharp bound, exchanges of consecutive players |
| [PathInversions](TopkisConvexGames/PathInversions.lean) | 10 | paths, distance and diameter, inversions of permutations |
| [PathBounds](TopkisConvexGames/PathBounds.lean) | 29 | Theorem 5.2.13, distances for strictly supermodular games, paths for coefficients with distinct components, missing strictly increasing paths |
| [ExampleTools](TopkisConvexGames/ExampleTools.lean) | 6 | Shapley values of sums of games, additive games, and games of containing or meeting a coalition |
| [ExampleMonopoly](TopkisConvexGames/ExampleMonopoly.lean) | 17 | Section 5.3.1: Theorem 5.3.1, stable revenues, supporting prices from the greedy algorithm |
| [ExampleSurplus](TopkisConvexGames/ExampleSurplus.lean) | 23 | Section 5.3.2: surplus sharing, extreme points, Shapley value, solutions monotone in a parameter |
| [ExampleLanding](TopkisConvexGames/ExampleLanding.lean) | 28 | Section 5.3.3: runway costs, landing fees, extreme points, formula for the Shapley value |
| [ExampleTrading](TopkisConvexGames/ExampleTrading.lean) | 15 | Section 5.3.4: trading game, greedy payoffs, Shapley value, minimum cut for core membership |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
