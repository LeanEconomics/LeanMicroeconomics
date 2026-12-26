# BorgersVotingInterdependence

A Lean formalisation of Chapters 8 and 9 of Tilman Börgers, *An Introduction to the Theory of
Mechanism Design* (2015): the Gibbard-Satterthwaite theorem with Reny's proof; median voting on
single-peaked preferences; the impossibility of a first-best compromise (Börgers and Postl); the
impossibility of efficient mechanisms with multidimensional interdependent signals (Jehiel and
Moldovanu), without the smoothness assumption of the book; ex post incentive compatibility; and
all problems.

The library has **290 theorems** (423 declarations). It depends on Mathlib,
`../02_IncentiveCompatibility` and `../../MicroeconomicTheory/23_MechanismDesign`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [VotingDefinitions](BorgersVotingInterdependence/VotingDefinitions.lean) | 17 | Definitions 8.1-8.6 on the full domain and on any set of profiles; the revelation principle; preferences built from priorities |
| [MonotoneMechanisms](BorgersVotingInterdependence/MonotoneMechanisms.lean) | 13 | Propositions 8.2-8.4; Problems 8.6(a) and 8.6(c) |
| [RenyFigures](BorgersVotingInterdependence/RenyFigures.lean) | 17 | the preference profiles of Figures 8.1-8.9 and the choice at each of them |
| [GibbardSatterthwaite](BorgersVotingInterdependence/GibbardSatterthwaite.lean) | 13 | Propositions 8.5 and 8.1; mechanisms whose range is smaller than the set of alternatives; the utility form (MWG 23.C.3) derived |
| [TwoAlternatives](BorgersVotingInterdependence/TwoAlternatives.lean) | 13 | majority voting between two alternatives; the exact number of alternatives needed; Problem 8.6(b) |
| [SinglePeakedDomain](BorgersVotingInterdependence/SinglePeakedDomain.lean) | 12 | single-peaked preferences, the misprint in the definition, where the proof of the impossibility theorem fails |
| [MedianVoting](BorgersVotingInterdependence/MedianVoting.lean) | 19 | Proposition 8.6, the median voting mechanism, phantom voters; Problem 8.6(d) |
| [FixedPriceTrade](BorgersVotingInterdependence/FixedPriceTrade.lean) | 1 | the fixed-price rule for bilateral trade is incentive-compatible and not dictatorial |
| [CompromiseModel](BorgersVotingInterdependence/CompromiseModel.lean) | 30 | the compromise problem of Section 8.4: welfare, first best, public-good form, an incentive-compatible mechanism |
| [CompromiseImpossibility](BorgersVotingInterdependence/CompromiseImpossibility.lean) | 16 | the first best is not Bayesian incentive-compatible (Börgers and Postl); Problem 8.6(e) |
| [CompromiseLiteral](BorgersVotingInterdependence/CompromiseLiteral.lean) | 5 | an incentive-compatible mechanism that is certain to compromise exactly when it is efficient |
| [InterdependentExample](BorgersVotingInterdependence/InterdependentExample.lean) | 9 | Section 9.2: the example with a two-dimensional signal, (9.1), impossibility of the first best, implementable rules, reduction to one dimension |
| [InterdependentSecondBest](BorgersVotingInterdependence/InterdependentSecondBest.lean) | 14 | Problem 9.6(a): the second-best mechanism of the example for every distribution, for independent components and for the uniform distribution |
| [InterdependentGradients](BorgersVotingInterdependence/InterdependentGradients.lean) | 8 | Interim utilities on the unit cube: subgradients along coordinate lines and independence of a component with a different relative weight |
| [InterdependentModel](BorgersVotingInterdependence/InterdependentModel.lean) | 17 | Section 9.3: linear interdependent values, decision rules, interim probabilities, Bayesian incentive compatibility, first best rules |
| [InterdependentImpossibility](BorgersVotingInterdependence/InterdependentImpossibility.lean) | 8 | Proposition 9.1 as printed, in a local form and without regularity assumptions; displays (9.7)-(9.11) |
| [InterdependentPrimitives](BorgersVotingInterdependence/InterdependentPrimitives.lean) | 14 | Proposition 9.1 with conditions on weights and densities only, and for almost all weights |
| [InterdependentInstances](BorgersVotingInterdependence/InterdependentInstances.lean) | 12 | Uniform signals: instances of the impossibility result with two and with three agents |
| [InterdependentRegularity](BorgersVotingInterdependence/InterdependentRegularity.lean) | 3 | The first condition of Proposition 9.1 cannot hold with one agent, or with two agents and bounded densities |
| [InterdependentCharacterization](BorgersVotingInterdependence/InterdependentCharacterization.lean) | 6 | Section 9.4: all Bayesian incentive-compatible mechanisms; signals that matter for other agents only |
| [ExPostIncentives](BorgersVotingInterdependence/ExPostIncentives.lean) | 11 | Ex post incentive compatibility, beliefs, dominant strategies, link with Chapter 5, and the VCG transfers (9.3)-(9.6) |
| [ExPostLinear](BorgersVotingInterdependence/ExPostLinear.lean) | 7 | Ex post incentive compatibility in the linear model: rules that are not constant, dictatorial rules, one-dimensional signals |
| [ExPostConstant](BorgersVotingInterdependence/ExPostConstant.lean) | 15 | A class of utility functions for which only constant rules are ex post incentive-compatible |
| [ExPostSecondPrice](BorgersVotingInterdependence/ExPostSecondPrice.lean) | 8 | Problem 9.6(b): all ex post equilibria of the second-price auction with common values |
| [ExPostWithoutMoney](BorgersVotingInterdependence/ExPostWithoutMoney.lean) | 2 | Problem 9.6(c): without money only constant deterministic mechanisms are ex post incentive-compatible |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
