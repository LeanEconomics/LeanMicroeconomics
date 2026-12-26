# TopkisNetworksPlanning

A Lean formalisation of Sections 3.4 to 3.7 of Donald M. Topkis, *Supermodularity and
Complementarity* (1998): complements and substitutes in the transportation and transshipment
problems, with linear programming duality; shortest paths in acyclic networks and the dynamic
economic lot size problem; production planning with convex costs; and the minimum cut, maximum
closure and activity selection problems, with the max-flow min-cut theorem.

The library has **335 theorems** (430 declarations). It depends on Mathlib, `../01_Lattices`,
`../02_SupermodularFunctions`, `../03_ComparativeStatics` and
`../../MicroeconomicTheory/05_Production` (for Farkas' lemma and linear programming duality).

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [TransportDuality](TopkisNetworksPlanning/TransportDuality.lean) | 25 | the transportation problem, the generalized one, their duals, feasibility, existence of optimal solutions, duality with real and extended values |
| [TransportTheorem](TopkisNetworksPlanning/TransportTheorem.lean) | 38 | Theorem 3.4.1 with capacities and demands as parameters, substitutes and complements, dual variables as marginal costs, the role of the signs |
| [TransportSets](TopkisNetworksPlanning/TransportSets.lean) | 35 | Theorem 3.4.1 with the sets of factories and customers as parameters, the assignment problem |
| [TransshipmentProblem](TopkisNetworksPlanning/TransshipmentProblem.lean) | 17 | the two-stage transshipment problem, its equivalence with a transportation problem, its dual with and without bounds on the flows |
| [TransshipmentExamples](TopkisNetworksPlanning/TransshipmentExamples.lean) | 5 | Examples 3.4.1, 3.4.2 and 3.4.3, computed with dual certificates |
| [NetworkPaths](TopkisNetworksPlanning/NetworkPaths.lean) | 29 | Minimum cost paths in acyclic networks, recursion (3.5.1), Theorem 3.5.1 |
| [LotSizePlans](TopkisNetworksPlanning/LotSizePlans.lean) | 25 | Lot size model, extreme points of the set of production plans, Theorem 3.5.2(a), (b) |
| [LotSizeRecursion](TopkisNetworksPlanning/LotSizeRecursion.lean) | 28 | Theorem 3.5.2(c)-(e), Corollary 3.5.1, sufficient conditions on the costs |
| [PlanningModel](TopkisNetworksPlanning/PlanningModel.lean) | 16 | Multiperiod production planning: model, submodular cost, existence of optimal plans |
| [PlanningStatics](TopkisNetworksPlanning/PlanningStatics.lean) | 19 | Theorems 3.6.1 and 3.6.2, Example 3.6.1, convexity of the optimal cost |
| [CutCapacity](TopkisNetworksPlanning/CutCapacity.lean) | 34 | Minimum cuts: Lemmas 3.7.1 and 3.7.2, Theorems 3.7.1 and 3.7.2, Corollary 3.7.1 |
| [CutMaxFlow](TopkisNetworksPlanning/CutMaxFlow.lean) | 13 | Maximum flow and minimum cut, complements and substitutes for the maximum flow value |
| [ClosureProblem](TopkisNetworksPlanning/ClosureProblem.lean) | 22 | Maximum closures and Picard's network: Lemma 3.7.3, Theorems 3.7.3 and 3.7.4 |
| [SelectionProblem](TopkisNetworksPlanning/SelectionProblem.lean) | 22 | Selection problem: Lemmas 3.7.4 and 3.7.5, Theorems 3.7.5 and 3.7.6, requirements, facilities |
| [ClosureEquivalence](TopkisNetworksPlanning/ClosureEquivalence.lean) | 7 | Theorem 3.7.7: sublattices, maximizers, minimum cuts and maximum closures |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
