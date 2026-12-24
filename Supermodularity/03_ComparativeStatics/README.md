# TopkisComparativeStatics

A Lean formalisation of Sections 2.1, 2.8 and 2.9 of Donald M. Topkis, *Supermodularity and
Complementarity* (1998): parameterized optimization problems whose optimal solutions increase
with the parameter, with cardinal and ordinal sufficient conditions, monotone selections and the
LeChatelier principle; the converses, showing which objectives must be supermodular; and the ten
complementarity properties of Section 2.9 as precise statements, with their implications and
counterexamples.

The library has **192 theorems** (239 declarations). It depends on Mathlib, `../01_Lattices` and
`../02_SupermodularFunctions`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ParameterizedProblems](TopkisComparativeStatics/ParameterizedProblems.lean) | 18 | Section 2.1: the parameterized problem (2.1.1), minimization, the consumption models of Examples 2.1.1-2.1.3 |
| [IncreasingSolutions](TopkisComparativeStatics/IncreasingSolutions.lean) | 35 | Lemma 2.8.1, Theorems 2.8.1, 2.8.2, 2.8.4, 2.8.6, 2.8.7, with decreasing and minimization versions |
| [IncreasingSelections](TopkisComparativeStatics/IncreasingSelections.lean) | 35 | Theorem 2.8.3, its ordinal version, Example 2.8.1 (the LeChatelier principle) |
| [StrictlyIncreasingSelections](TopkisComparativeStatics/StrictlyIncreasingSelections.lean) | 6 | Theorem 2.8.5 (Amir) |
| [ProductConditions](TopkisComparativeStatics/ProductConditions.lean) | 8 | the conditions on products of chains and by second partial derivatives (pp. 76-77) |
| [ConsumptionStatics](TopkisComparativeStatics/ConsumptionStatics.lean) | 16 | Examples 2.8.2-2.8.4, Corollaries 2.8.1-2.8.3 |
| [NecessaryConditions](TopkisComparativeStatics/NecessaryConditions.lean) | 19 | Section 2.8.2: Theorems 2.8.8, 2.8.10, 2.8.11, 2.8.13 and 2.8.14, their versions for increasing optimal solutions, and the characterizations |
| [NecessaryConditionsSeparable](TopkisComparativeStatics/NecessaryConditionsSeparable.lean) | 8 | Theorem 2.8.12 with separable perturbations, its version for selections, and the refutation of the printed parameter set |
| [NecessaryConditionsExamples](TopkisComparativeStatics/NecessaryConditionsExamples.lean) | 10 | Examples 2.8.5-2.8.8: the limits of the necessary conditions |
| [SupermodularRepresentation](TopkisComparativeStatics/SupermodularRepresentation.lean) | 6 | Theorem 2.8.9 and Corollaries 2.8.4-2.8.5: increasing sets as sets of maximizers of a supermodular function |
| [Equivalences](TopkisComparativeStatics/Equivalences.lean) | 22 | Section 2.9: properties (A)-(J) as predicates, the equivalences of (A)-(F) and of (G)-(H), the implications to (I) and (J) |
| [EquivalencesExamples](TopkisComparativeStatics/EquivalencesExamples.lean) | 9 | Section 2.9: counterexamples to the implications that fail |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
