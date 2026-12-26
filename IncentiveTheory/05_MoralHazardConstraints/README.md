# IncentivesMoralHazardConstraints

A Lean formalisation of Chapter 5 of Jean-Jacques Laffont and David Martimort, *The Theory of
Incentives I* (draft of 6 February 2001): moral hazard with many effort levels, the first-order
approach with a continuum of efforts and outcomes, contracts for several tasks, preferences that
are not separable in income and effort, redistribution, and the cost of effort as a function of
the promised utility.

The library has **318 theorems** (548 declarations). It depends, through a Lake `path`
requirement, on `IncentivesMoralHazard`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ManyEfforts](IncentivesMoralHazardConstraints/ManyEfforts.lean) | 24 | Finitely many efforts and outcomes: programs in transfers and utility levels, existence and uniqueness of the least-cost contract, comparison with the first-best cost, Farkas' lemma |
| [EffortConditions](IncentivesMoralHazardConstraints/EffortConditions.lean) | 13 | Kuhn-Tucker conditions (5.3)-(5.4) derived and sufficient, choice of effort, validity of the local approach under MLRP and convex distribution functions |
| [OverProvision](IncentivesMoralHazardConstraints/OverProvision.lean) | 13 | Three efforts and two outcomes, (5.5)-(5.11), Proposition 5.1 with an exact example |
| [ContinuousEffort](IncentivesMoralHazardConstraints/ContinuousEffort.lean) | 12 | Two outcomes, effort in [0, 1] and limited liability, (5.12)-(5.17) |
| [EffortDensities](IncentivesMoralHazardConstraints/EffortDensities.lean) | 43 | Continuum of outputs and efforts: programs (P) and (P^R), (5.20)-(5.27) with derived multipliers, Proposition 5.2 |
| [FirstOrderApproach](IncentivesMoralHazardConstraints/FirstOrderApproach.lean) | 18 | (5.24), (5.28), CCDF, concavity of the agent's problem, Proposition 5.3 |
| [PrincipalEffort](IncentivesMoralHazardConstraints/PrincipalEffort.lean) | 7 | The principal's first-order condition for effort, (5.29) corrected |
| [FirstOrderExamples](IncentivesMoralHazardConstraints/FirstOrderExamples.lean) | 24 | A solved example with MLRP and CCDF, failure of (5.29) as printed, a problem without solution, additive noise and CCDF |
| [MultiTask](IncentivesMoralHazardConstraints/MultiTask.lean) | 23 | Two tasks: symmetric and asymmetric models, constraints (5.39)-(5.44) and (5.57)-(5.60), regions of optimal efforts |
| [MultiTaskLimitedLiability](IncentivesMoralHazardConstraints/MultiTaskLimitedLiability.lean) | 19 | Risk-neutral agent with limited liability, (5.30)-(5.38), Proposition 5.4, Figures 5.1-5.4 |
| [MultiTaskRiskAverse](IncentivesMoralHazardConstraints/MultiTaskRiskAverse.lean) | 22 | Risk-averse agent, Propositions 5.5 and 5.7, Appendices 5.1-5.3 |
| [MultiTaskEffort](IncentivesMoralHazardConstraints/MultiTaskEffort.lean) | 17 | Costs (5.45)-(5.56) and (5.61)-(5.63), Proposition 5.6, Figures 5.5-5.7, noisier tasks, aggregate performance measures |
| [Interlinking](IncentivesMoralHazardConstraints/Interlinking.lean) | 8 | Interlinked agrarian contracts, (5.64)-(5.69) |
| [VerticalIntegration](IncentivesMoralHazardConstraints/VerticalIntegration.lean) | 13 | Asset ownership and incentives, (5.70)-(5.77) |
| [NonSeparable](IncentivesMoralHazardConstraints/NonSeparable.lean) | 14 | Utility not separable in transfers and effort, (5.78)-(5.81), an ex ante rent at the optimum |
| [MonetaryCost](IncentivesMoralHazardConstraints/MonetaryCost.lean) | 22 | Monetary cost of effort and CARA utility, (5.82)-(5.91), the set of incentive-feasible transfers, Remarks 1-3 |
| [Redistribution](IncentivesMoralHazardConstraints/Redistribution.lean) | 8 | Redistribution with moral hazard, (5.92)-(5.102) |
| [PromisedUtility](IncentivesMoralHazardConstraints/PromisedUtility.lean) | 18 | The second-best cost as a function of the promised utility: monotone, strictly convex, differentiable |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
