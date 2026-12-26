# StrzaleckiDynamicChoice

A Lean formalisation of Chapter 7 of Tomasz Strzalecki, *Stochastic Choice Theory* (2025):
choice in two periods, history dependence through selection and through habits, joint and
conditional forms of dynamic random utility, its axioms and characterisations, state-dependent
utility, dynamic random expected utility and decision trees. Theorems 7.13 and 7.14, which the
book only cites, and the characterisation on p. 110 that rests on 7.13 are open.

The library has **159 theorems** (240 declarations). It depends on Mathlib,
`../01_RandomUtility` and `../../RevealedPreferenceTheory/05_StochasticChoice`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [JointChoice](StrzaleckiDynamicChoice/JointChoice.lean) | 28 | joint and dynamic stochastic choice functions, Definition 7.3, independence over time, state-dependent utility |
| [HistoryAxioms](StrzaleckiDynamicChoice/HistoryAxioms.lean) | 21 | Axioms 7.4-7.6, 7.9 and 7.10 with necessity, Proposition A.7.1, Example 7.8 |
| [JointRevealed](StrzaleckiDynamicChoice/JointRevealed.lean) | 13 | joint ARSP and joint Coherency characterize dynamic random utility for every collection of menus |
| [JointBlockMarschak](StrzaleckiDynamicChoice/JointBlockMarschak.lean) | 23 | the dynamic Block-Marschak axiom: necessity, and sufficiency if one period has a unique representation |
| [SmallPeriods](StrzaleckiDynamicChoice/SmallPeriods.lean) | 11 | Proposition 7.7 corrected, and what Joint Supermodularity implies after each history |
| [StateDependence](StrzaleckiDynamicChoice/StateDependence.lean) | 17 | Example 7.1, the random effects model, state-dependent utility, random assignment (Example 7.17) |
| [FourByFour](StrzaleckiDynamicChoice/FourByFour.lean) | 4 | Marginality and the dynamic Block-Marschak axiom are not sufficient with four alternatives in each period |
| [HistoryExamples](StrzaleckiDynamicChoice/HistoryExamples.lean) | 7 | Examples 7.15, 7.16 and 7.18, limited observability in Example 7.20 |
| [DynamicLotteries](StrzaleckiDynamicChoice/DynamicLotteries.lean) | 20 | dynamic random expected utility, Axioms 7.11 and 7.12 |
| [DecisionTrees](StrzaleckiDynamicChoice/DecisionTrees.lean) | 15 | the domain of decision trees, Axiom 7.19, Example 7.20 |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
