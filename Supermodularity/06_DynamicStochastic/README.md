# TopkisDynamicStochastic

A Lean formalisation of Sections 3.8 to 3.10 of Donald M. Topkis, *Supermodularity and
Complementarity* (1998): conditions under which myopic decisions are optimal; stochastically
increasing and stochastically supermodular families of distributions; monotone optimal decisions
in Markov decision processes with finite and infinite horizons; and stochastic inventory
problems whose optimal levels increase with a parameter.

The library has **340 theorems** (610 declarations). It depends on Mathlib, `../01_Lattices`,
`../02_SupermodularFunctions`, `../03_ComparativeStatics`, `../05_NetworksPlanning` and
`../../MicroeconomicTheory/05_Production`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [StochasticOrderBasics](TopkisDynamicStochastic/StochasticOrderBasics.lean) | 31 | Stochastically increasing, supermodular and convex families; Theorem 3.9.1 (false as printed, corrected) and Corollary 3.9.1 |
| [StochasticOrderSupport](TopkisDynamicStochastic/StochasticOrderSupport.lean) | 15 | Corollary 3.9.1 for functions that are increasing on the support only; images and products of families |
| [StochasticOrderFamilies](TopkisDynamicStochastic/StochasticOrderFamilies.lean) | 4 | Lemmas 3.9.2 and 3.9.3 |
| [StochasticOrderLine](TopkisDynamicStochastic/StochasticOrderLine.lean) | 12 | Lemma 3.9.1: distributions on the real line |
| [StochasticOrderExamples](TopkisDynamicStochastic/StochasticOrderExamples.lean) | 16 | Examples 3.9.1 and 3.9.2 |
| [DecisionProcessBasics](TopkisDynamicStochastic/DecisionProcessBasics.lean) | 25 | Markov decision processes: the recursion (3.9.1)-(3.9.2), its meaning, boundedness and measurability |
| [DecisionProcessMonotone](TopkisDynamicStochastic/DecisionProcessMonotone.lean) | 14 | Lemma 3.9.4 and Theorem 3.9.2 |
| [DecisionProcessInfinite](TopkisDynamicStochastic/DecisionProcessInfinite.lean) | 23 | The stationary process with an infinite horizon: (3.9.3)-(3.9.5), Blackwell's theorem, monotone decisions |
| [DecisionProcessExamples](TopkisDynamicStochastic/DecisionProcessExamples.lean) | 14 | Examples 3.9.3 (advertising) and 3.9.4 (pricing) with concrete data |
| [DecisionProcessEnvironment](TopkisDynamicStochastic/DecisionProcessEnvironment.lean) | 15 | Decision processes in a random environment |
| [DecisionProcessMaintenance](TopkisDynamicStochastic/DecisionProcessMaintenance.lean) | 8 | Example 3.9.5: maintenance of an unreliable system |
| [MyopicGeneral](TopkisDynamicStochastic/MyopicGeneral.lean) | 24 | Myopic decisions: Theorem 3.8.1 and the text claims of Subsection 3.8.1 |
| [MyopicRecursion](TopkisDynamicStochastic/MyopicRecursion.lean) | 14 | Theorem 3.8.1 for the dynamic program and in expectation |
| [MyopicSelection](TopkisDynamicStochastic/MyopicSelection.lean) | 13 | The dynamic selection problem and Theorem 3.8.2 |
| [PreservingTransformations](TopkisDynamicStochastic/PreservingTransformations.lean) | 8 | Theorem 3.10.1 and Corollaries 3.10.1 and 3.10.2: stochastic transformations that preserve supermodularity |
| [InventoryModel](TopkisDynamicStochastic/InventoryModel.lean) | 13 | The inventory model, the recursion (3.10.1), and its meaning as a minimum over all production plans |
| [InventoryMonotone](TopkisDynamicStochastic/InventoryMonotone.lean) | 16 | Convexity under minimization, the step of the backward induction, and Theorem 3.10.2 |
| [InventoryLinearCost](TopkisDynamicStochastic/InventoryLinearCost.lean) | 25 | Linear production costs: the recursion (3.10.2), Theorems 3.10.3 and 3.10.4, upper bounds on production |
| [InventoryCriticalLevels](TopkisDynamicStochastic/InventoryCriticalLevels.lean) | 13 | Critical levels: optimality, increasing selections, and an example without critical levels |
| [InventoryExistence](TopkisDynamicStochastic/InventoryExistence.lean) | 12 | Conditions on the data under which expected values exist and all minima are attained |
| [InventoryHoldingCosts](TopkisDynamicStochastic/InventoryHoldingCosts.lean) | 9 | Lemma 3.10.1 and the hypotheses of Theorems 3.10.2 and 3.10.3 for its costs |
| [InventoryExamples](TopkisDynamicStochastic/InventoryExamples.lean) | 16 | Concrete inventory problems with random demand for each theorem |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
