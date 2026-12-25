# StrzaleckiResponseTimes

A Lean formalisation of Chapter 9 of Tomasz Strzalecki, *Stochastic Choice Theory* (2025):
Wald's optimal stopping theorem (9.5, corrected for large costs), the drift-diffusion model
(Theorem 9.7), time-dependent boundaries (Theorem 9.9, corrected), normal learning in continuous
time, a complete proof that a decreasing boundary is optimal in the Chernoff model (Proposition
9.10), and races between options. Four modules on Brownian motion are copied, with a note of
their origin, from the repository LeanMonetaryEconomics.

The library has **595 theorems** (765 declarations). It depends on Mathlib and on the projects
listed in `lakefile.toml`. The modules `BrownianSchauder`, `BrownianUnit`, `BrownianExist` and
`BrownianTools` are an exception to the next sentence: they are copied from the repository
LeanMonetaryEconomics (Copyright (c) 2026 Robert Kirkby, Apache License 2.0), as each of them
states. For the other projects:

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [BrownianSchauder](StrzaleckiResponseTimes/BrownianSchauder.lean) | 53 | copied: the Schauder functions and Parseval's identity for the covariance of Brownian motion |
| [BrownianUnit](StrzaleckiResponseTimes/BrownianUnit.lean) | 13 | copied: Brownian motion on `[0, 1]` |
| [BrownianExist](StrzaleckiResponseTimes/BrownianExist.lean) | 15 | copied: Brownian motion on `[0, ∞)` exists, with continuous paths |
| [BrownianTools](StrzaleckiResponseTimes/BrownianTools.lean) | 14 | copied: filtration, independent increments and martingales of Brownian motion |
| [OptionalSampling](StrzaleckiResponseTimes/OptionalSampling.lean) | 12 | optional sampling in continuous time for square integrable martingales; averaging over an independent variable |
| [PathLaw](StrzaleckiResponseTimes/PathLaw.lean) | 10 | the space of continuous paths, Wiener measure and the law of Brownian motion with drift |
| [HittingTime](StrzaleckiResponseTimes/HittingTime.lean) | 15 | the first time a path reaches a two-sided boundary; what is known at that time |
| [BoundaryLaw](StrzaleckiResponseTimes/BoundaryLaw.lean) | 24 | the joint law of the hitting time and the side that is hit, for Brownian motion with drift |
| [ChoiceTime](StrzaleckiResponseTimes/ChoiceTime.lean) | 16 | the joint distribution of choice and time, its marginals, the choice given the time, accuracy |
| [MeanHittingTime](StrzaleckiResponseTimes/MeanHittingTime.lean) | 14 | constant boundary: the boundary is reached almost surely, gambler's ruin, the mean time |
| [TimeDependentDDM](StrzaleckiResponseTimes/TimeDependentDDM.lean) | 18 | Definition 9.8, Theorem 9.9, existence and uniqueness, decreasing accuracy |
| [DriftDiffusion](StrzaleckiResponseTimes/DriftDiffusion.lean) | 22 | Definition 9.6, Theorem 9.7 and the claims of Section 9.4 |
| [BoundaryCounterexamples](StrzaleckiResponseTimes/BoundaryCounterexamples.lean) | 6 | Theorem 9.9 fails for boundaries with a jump; a boundary that is not reached |
| [GridComparison](StrzaleckiResponseTimes/GridComparison.lean) | 14 | the probability of staying inside a boundary on a grid falls with the size of the drift |
| [DriftMonotone](StrzaleckiResponseTimes/DriftMonotone.lean) | 11 | the response time in the time-dependent model falls with the size of the drift |
| [StoppingValue](StrzaleckiResponseTimes/StoppingValue.lean) | 23 | optimal stopping of a Gaussian walk with payoff `abs x / 2`: the value function on a grid |
| [StoppingGrid](StrzaleckiResponseTimes/StoppingGrid.lean) | 8 | the optimal stopping rule on a grid |
| [StoppingBoundary](StrzaleckiResponseTimes/StoppingBoundary.lean) | 14 | the decreasing optimal boundary in continuous time |
| [StoppingLimit](StrzaleckiResponseTimes/StoppingLimit.lean) | 8 | continuous-time stopping rules do no better than the grids in the limit |
| [StoppingOptimal](StrzaleckiResponseTimes/StoppingOptimal.lean) | 14 | the first time at which the boundary is reached is optimal |
| [ChernoffModel](StrzaleckiResponseTimes/ChernoffModel.lean) | 14 | the Chernoff model: joint normality, covariances, the information of the agent |
| [ChernoffPosterior](StrzaleckiResponseTimes/ChernoffPosterior.lean) | 24 | formula (9.6), the posterior mean difference, existence of the model |
| [ChernoffOptimal](StrzaleckiResponseTimes/ChernoffOptimal.lean) | 7 | Proposition 9.10 and the regret formulation of footnote 15 |
| [WaldValue](StrzaleckiResponseTimes/WaldValue.lean) | 27 | the value function of the stopping problem with two states, its threshold structure |
| [StoppingModel](StrzaleckiResponseTimes/StoppingModel.lean) | 11 | messages, histories, Definition 9.3, footnote 6, the stopping problem (9.1) |
| [SignalBeliefs](StrzaleckiResponseTimes/SignalBeliefs.lean) | 26 | i.i.d. messages with two states, the posterior by Bayes' rule and its transition |
| [WaldStopping](StrzaleckiResponseTimes/WaldStopping.lean) | 58 | the optimal rule for any i.i.d. messages: verification, essential uniqueness, constant boundaries |
| [NormalMessages](StrzaleckiResponseTimes/NormalMessages.lean) | 16 | Normal messages with opposite drifts, the Normal distribution function |
| [WaldModel](StrzaleckiResponseTimes/WaldModel.lean) | 30 | formula (9.2), forced choice, footnote 9, Theorem 9.5 with its counterexample |
| [ObservedChoice](StrzaleckiResponseTimes/ObservedChoice.lean) | 8 | the observed distribution, Definition 9.4, exogenous stopping, accuracy |
| [RaceModel](StrzaleckiResponseTimes/RaceModel.lean) | 8 | races of independent times, additive random utility, linear accumulators |
| [PoissonRace](StrzaleckiResponseTimes/PoissonRace.lean) | 26 | Example 9.14, Appendix A.9.1, footnote 17, hitting times of Poisson processes |
| [PoissonExistence](StrzaleckiResponseTimes/PoissonExistence.lean) | 12 | independent processes with Poisson laws exist |
| [FurtherClaims](StrzaleckiResponseTimes/FurtherClaims.lean) | 4 | a third state (p. 126), Example 9.13 |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
