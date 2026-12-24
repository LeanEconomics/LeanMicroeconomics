# IncentivesFullCommitment

A Lean formalisation of Chapter 8 of Jean-Jacques Laffont and David Martimort, *The Theory of
Incentives I* (draft of 6 February 2001): repeated adverse selection with permanent, independent
and correlated types; moral hazard over two periods, with memory, an agent who may leave, and
saving; and moral hazard over an infinite horizon, as a problem over all histories, with its
value function, the optimal contract and the limit for patient players.

The library has **324 theorems** (506 declarations). It depends, through Lake `path`
requirements, on `IncentivesRentExtraction`, `IncentivesMoralHazard` and
`IncentivesMoralHazardConstraints`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [RepeatedScreening](IncentivesFullCommitment/RepeatedScreening.lean) | 5 | Section 8.2: the twice-repeated screening model with all mechanisms and all reporting strategies; the revelation principle under full commitment |
| [PerfectCorrelation](IncentivesFullCommitment/PerfectCorrelation.lean) | 24 | Section 8.2.1: Proposition 8.1 against all long-term mechanisms, (8.1)-(8.5), Remarks 1 and 2, the role of commitment |
| [IndependentTypes](IncentivesFullCommitment/IndependentTypes.lean) | 6 | Section 8.2.2: independent types with a risk-neutral agent, also when he may leave before period 2 |
| [CorrelatedTypes](IncentivesFullCommitment/CorrelatedTypes.lean) | 31 | Section 8.2.3: Proposition 8.2 and its exact condition, (8.7)-(8.16), footnote 6, the neglected constraint (8.11) |
| [PermanentOutput](IncentivesFullCommitment/PermanentOutput.lean) | 2 | Section 8.1: footnote 3 (one effort with a permanent output) and correlated outputs (p. 291) |
| [TwoPeriodContract](IncentivesFullCommitment/TwoPeriodContract.lean) | 28 | Sections 8.4.1-8.4.3: the two-period moral hazard problem with all effort strategies, existence and uniqueness, the recursive program, sequential optimality |
| [Memory](IncentivesFullCommitment/Memory.lean) | 24 | Section 8.4.2: Proposition 8.3, the martingale property (8.36), multipliers (8.27)-(8.35), when high effort is optimal |
| [Reneging](IncentivesFullCommitment/Reneging.lean) | 12 | Section 8.4.4: an agent who may leave in period 2, (8.43)-(8.49) |
| [QuadraticContract](IncentivesFullCommitment/QuadraticContract.lean) | 15 | (8.37)-(8.42), (8.50) and Proposition 8.4 |
| [Saving](IncentivesFullCommitment/Saving.lean) | 22 | Section 8.4.5: hidden saving, (8.51)-(8.56), double deviations, the cost of saving |
| [Histories](IncentivesFullCommitment/Histories.lean) | 44 | Tools: expectations and discounted sums over histories of outputs, iteration of Bellman inequalities |
| [LongRun](IncentivesFullCommitment/LongRun.lean) | 23 | Section 8.4.6: the infinitely repeated relationship as a sequence problem, one-shot deviations, (8.57)-(8.58) |
| [QuadraticLongRun](IncentivesFullCommitment/QuadraticLongRun.lean) | 18 | The quadratic model: the optimal contract (8.69)-(8.72) and the value function (8.73), by verification |
| [RandomWalk](IncentivesFullCommitment/RandomWalk.lean) | 19 | (8.66)-(8.68), the distribution of promises, Figure 8.4, (8.75)-(8.76), the central limit theorem |
| [LongRunLimit](IncentivesFullCommitment/LongRunLimit.lean) | 14 | (8.74) and Proposition 8.5, for general and for quadratic costs of utility |
| [EffortChoice](IncentivesFullCommitment/EffortChoice.lean) | 14 | Appendix 8.1: (8.77), when a period without effort is better, Proposition 8.5 with a free choice of effort |
| [Bellman](IncentivesFullCommitment/Bellman.lean) | 6 | (8.59)-(8.66) for any solution of the dynamic program, with the envelope property derived |
| [ValueFunction](IncentivesFullCommitment/ValueFunction.lean) | 17 | The value function of the sequence problem: existence, concavity, dynamic program, Markov property, (8.59)-(8.66) |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
