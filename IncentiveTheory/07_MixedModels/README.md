# IncentivesMixedModels

A Lean formalisation of Chapter 7 of Jean-Jacques Laffont and David Martimort, *The Theory of
Incentives I* (draft of 6 February 2001): adverse selection followed by moral hazard, with the
extended revelation principle, insurance contracts and models of false moral hazard (procurement
and income taxation); moral hazard followed by adverse selection; and moral hazard followed by
non-verifiability.

The library has **296 theorems** (603 declarations). It depends, through Lake `path`
requirements, on `IncentivesRentExtraction` and `IncentivesMoralHazard`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [RandomSurplus](IncentivesMixedModels/RandomSurplus.lean) | 18 | The random surplus model, all constraints with joint deviations, reduction to rents (Section 7.2.1) |
| [ScreeningOptimum](IncentivesMixedModels/ScreeningOptimum.lean) | 23 | Its optimum, additive rents, exclusion of a type, Proposition 7.1 |
| [ExtendedRevelation](IncentivesMixedModels/ExtendedRevelation.lean) | 7 | The extended Revelation Principle, Proposition 7.2, the indirect utility, false moral hazard |
| [Insurance](IncentivesMixedModels/Insurance.lean) | 40 | Insurance with two risks and effort: constraints in utility levels, reduction to one variable, existence and uniqueness (Section 7.2.3) |
| [InsuranceOptimum](IncentivesMixedModels/InsuranceOptimum.lean) | 38 | First-order conditions (7.44)-(7.47), pure moral hazard and pure adverse selection, comparison of risks |
| [InsuranceExamples](IncentivesMixedModels/InsuranceExamples.lean) | 19 | Single crossing, slopes, and explicit examples with square-root and logarithmic utility |
| [PrudenceCondition](IncentivesMixedModels/PrudenceCondition.lean) | 7 | Footnote 9: prudence, risk aversion and convexity of the marginal cost of utility |
| [EffortCost](IncentivesMixedModels/EffortCost.lean) | 9 | The disutility of effort with an increasing convex derivative |
| [Procurement](IncentivesMixedModels/Procurement.lean) | 28 | The procurement model: optimum, random contracts, nonlinear cost schedule (Section 7.2.4, Example 1) |
| [IncomeTaxation](IncentivesMixedModels/IncomeTaxation.lean) | 45 | The income taxation model: optimum, multipliers, marginal tax rates (Section 7.2.4, Example 2) |
| [EffortThenScreening](IncentivesMixedModels/EffortThenScreening.lean) | 18 | Effort before private information: joint deviations, revelation principle, the first best, Proposition 7.3 |
| [LimitedLiability](IncentivesMixedModels/LimitedLiability.lean) | 29 | The optimum with limited liability for all parameters, Propositions 7.4 and 7.5 |
| [NonVerifiableState](IncentivesMixedModels/NonVerifiableState.lean) | 15 | Pure moral hazard with output, hold-up, the Nash game of Figure 7.8 (Section 7.4) |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
