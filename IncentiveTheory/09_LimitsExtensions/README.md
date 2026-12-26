# IncentivesLimitsExtensions

A Lean formalisation of Chapter 9 of Jean-Jacques Laffont and David Martimort, *The Theory of
Incentives I* (draft of 6 February 2001): an informed principal, limits to enforcement,
renegotiation and the renegotiation-proofness principle, the hold-up problem, menus of linear
contracts and linear sharing rules, limits on actions, bounded rationality, and endogenous
information.

The library has **333 theorems** (810 declarations). It depends, through Lake `path`
requirements, on `IncentivesRentExtraction`, `IncentivesMoralHazardConstraints`,
`IncentivesNonVerifiability` and `IncentivesMixedModels`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [InformedPrincipal](IncentivesLimitsExtensions/InformedPrincipal.lean) | 27 | The informed principal's problem (Section 9.2), the relaxed program and its first-order conditions, the output of (9.20) |
| [InformedPrincipalOptimum](IncentivesLimitsExtensions/InformedPrincipalOptimum.lean) | 9 | Proposition 9.1: existence, properties of every optimal contract, uniqueness, the role of (9.7) |
| [InformedPrincipalLimits](IncentivesLimitsExtensions/InformedPrincipalLimits.lean) | 12 | Risk neutrality, infinite risk aversion, the signalling game, private values (pp. 330-333) |
| [Enforcement](IncentivesLimitsExtensions/Enforcement.lean) | 26 | Limited enforcement (Section 9.3): the program with all constraints, best contract for a given probability, existence and properties of optima |
| [EnforcementRegimes](IncentivesLimitsExtensions/EnforcementRegimes.lean) | 7 | When (9.28) gives the solution, the corrected loss (9.31), existence and uniqueness in (9.29) |
| [EnforcementProof](IncentivesLimitsExtensions/EnforcementProof.lean) | 5 | Proposition 9.2: general mechanisms with refusals, the condition it needs, a counterexample |
| [Renegotiation](IncentivesLimitsExtensions/Renegotiation.lean) | 15 | Two-period renegotiation (Section 9.4): optimal separating and pooling contracts, Proposition 9.3 |
| [SemiSeparating](IncentivesLimitsExtensions/SemiSeparating.lean) | 19 | Partial revelation (Remarks 1-2, pp. 341-342): the best contract for each probability of revelation |
| [RenegotiationProof](IncentivesLimitsExtensions/RenegotiationProof.lean) | 14 | The renegotiation game and the renegotiation-proofness principle (footnote 12, p. 338) |
| [RenegotiationClasses](IncentivesLimitsExtensions/RenegotiationClasses.lean) | 17 | Separating, pooling and semi-separating contracts as equilibria of the game; the full-commitment contract is renegotiated |
| [HoldUp](IncentivesLimitsExtensions/HoldUp.lean) | 15 | The hold-up game under adverse selection (Section 9.5.1): Proposition 9.4, under-investment |
| [HoldUpBargaining](IncentivesLimitsExtensions/HoldUpBargaining.lean) | 9 | The hold-up problem with ex post bargaining (Section 9.5.2): Proposition 9.5, the two solutions of the Remark |
| [LinearMenu](IncentivesLimitsExtensions/LinearMenu.lean) | 21 | Screening with the cost `θ c(q)` (Section 9.6.1): second best, rents, the nonlinear schedule (9.43)-(9.46) |
| [LinearMenuTangents](IncentivesLimitsExtensions/LinearMenuTangents.lean) | 15 | Proposition 9.6: the menu of tangents, convexity of the schedule, (9.47)-(9.53), noise |
| [RepeatedEffort](IncentivesLimitsExtensions/RepeatedEffort.lean) | 19 | Repeated moral hazard with constant absolute risk aversion: any number of periods and outcomes, history-dependent transfers and efforts |
| [RepeatedLinearity](IncentivesLimitsExtensions/RepeatedLinearity.lean) | 9 | Proposition 9.7 for two and for any number of periods, the linear rule (9.59) |
| [NormalOutput](IncentivesLimitsExtensions/NormalOutput.lean) | 8 | Normal output and linear contracts, (9.60)-(9.63) |
| [ActionSpace](IncentivesLimitsExtensions/ActionSpace.lean) | 26 | Costly signals as a screening device (Section 9.7.1), (9.64)-(9.73) |
| [CostObservation](IncentivesLimitsExtensions/CostObservation.lean) | 14 | Contracts on observed costs instead of outputs (Section 9.7.2), (9.74)-(9.81) |
| [TremblingHand](IncentivesLimitsExtensions/TremblingHand.lean) | 22 | Trembling-hand behaviour (Section 9.8.1): Proposition 9.8, the corrected (9.85), the sign of the slack |
| [TremblingUniform](IncentivesLimitsExtensions/TremblingUniform.lean) | 6 | Uniform errors: closed form of the slack, counterexamples to the printed Proposition 9.8 |
| [Satisficing](IncentivesLimitsExtensions/Satisficing.lean) | 4 | Local search in an ordered menu (Section 9.8.2): convergence under the Spence-Mirrlees condition, failure without it |
| [InformationGathering](IncentivesLimitsExtensions/InformationGathering.lean) | 14 | Endogenous information (Section 9.9): (9.92), the optimal schedule among all contracts |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
