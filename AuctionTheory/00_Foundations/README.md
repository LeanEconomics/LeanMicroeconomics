# KrishnaFoundations

A Lean formalisation of the appendices of Vijay Krishna, *Auction Theory* (2nd edition, 2010),
that the chapters use: continuous distributions and hazard rates (Appendix A), stochastic orders
(B), order statistics (C), affiliated random variables (D) and games of incomplete information
(F). Appendix E is in the project for Chapter 9 and Appendix G has its own project. Appendix D
includes a proof of the monotonicity of conditional expectations of affiliated variables, which
the book states without proof.

The library has **637 theorems** (798 declarations). It depends, through Lake `path`
requirements, on MWG Chapters 6 (`MWGChoiceUnderUncertainty`) and 8
(`MWGSimultaneousMoveGames`).

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](KrishnaFoundations/Basic.lean) | 1 | The structure `ValueDist`: a density on `[0, ω]`, its law and distribution function |
| [Distributions](KrishnaFoundations/Distributions.lean) | 98 | Appendix A, pp. 269-270: toolkit for `ValueDist` (`F`, density, law, expectations, tail formula, quantiles, `ofCDF`), (A.1), (A.2), Figure A.1 |
| [DistributionExamples](KrishnaFoundations/DistributionExamples.lean) | 13 | uniform on `[0, w]`, power `x ^ a` (any `a > 0`) and exponential distributions: densities, `F`, means, `E[X \| X < x]` |
| [HazardRates](KrishnaFoundations/HazardRates.lean) | 36 | pp. 270-272: hazard and reverse hazard rates, (A.3)-(A.6) in both directions, `E[X] = E[1/λ(X)]`, behaviour near `ω` |
| [HazardRateExamples](KrishnaFoundations/HazardRateExamples.lean) | 7 | a distribution on `[0, 1]` with continuous density whose hazard rate does not tend to infinity (correction to p. 271) |
| [JointDistributions](KrishnaFoundations/JointDistributions.lean) | 37 | pp. 272-273: joint, marginal and conditional densities, independence, iterated expectations, link to Mathlib's `condExp` |
| [StochasticOrders](KrishnaFoundations/StochasticOrders.lean) | 30 | Appendix B, pp. 275-278: first-order, hazard rate, reverse hazard rate and likelihood ratio dominance, Figure B.2, single crossing |
| [MeanPreservingSpreads](KrishnaFoundations/MeanPreservingSpreads.lean) | 21 | existence of mean-preserving spreads for distributions on `(0, ∞)` with finite mean, extending MWG's Proposition 6.D.2 to unbounded support |
| [SecondOrderDominance](KrishnaFoundations/SecondOrderDominance.lean) | 17 | pp. 278-279: mean-preserving spreads, second-order dominance and its two equivalent forms, for finite or infinite `ω` |
| [StochasticOrderExamples](KrishnaFoundations/StochasticOrderExamples.lean) | 10 | no implication of Figure B.2 can be reversed; a strict second-order example; a joint density with dependent variables |
| [ProductMeasures](KrishnaFoundations/ProductMeasures.lean) | 4 | independent draws: one player's signal and the others' signals, ties have probability zero |
| [OrderStatistics](KrishnaFoundations/OrderStatistics.lean) | 38 | order statistics of a finite family, their distribution functions, (C.1), (C.2), stochastic dominance |
| [OrderStatisticsLaws](KrishnaFoundations/OrderStatisticsLaws.lean) | 13 | laws without atoms: joint law of the two highest, conditional law of `Y₂` given `Y₁`, expectations |
| [OrderStatisticsDensities](KrishnaFoundations/OrderStatisticsDensities.lean) | 25 | densities of `Y₁`, `Y₂` and `(Y₁, Y₂)`, (C.3)-(C.6) |
| [OrderStatisticsJoint](KrishnaFoundations/OrderStatisticsJoint.lean) | 10 | joint density of all order statistics, independent and symmetric nonindependent |
| [AffiliationBasic](KrishnaFoundations/AffiliationBasic.lean) | 26 | (D.1) on lattices; independence, products, monotone transformations; pairwise criterion |
| [AffiliationHessian](KrishnaFoundations/AffiliationHessian.lean) | 5 | (D.1) iff (D.2), on open and closed products of intervals |
| [FourFunctions](KrishnaFoundations/FourFunctions.lean) | 37 | four functions theorem on product spaces; affiliation order on measures; Holley and FKG inequalities |
| [AffiliationMarginals](KrishnaFoundations/AffiliationMarginals.lean) | 11 | marginals and conditional distribution functions of affiliated densities |
| [AffiliationOrderStatistics](KrishnaFoundations/AffiliationOrderStatistics.lean) | 26 | density and affiliation of a signal and the order statistics of the others |
| [AffiliationConditional](KrishnaFoundations/AffiliationConditional.lean) | 20 | (D.3), (D.4), likelihood ratio, hazard rate, reverse hazard rate and first-order dominance |
| [AffiliationExpectation](KrishnaFoundations/AffiliationExpectation.lean) | 23 | monotone conditional expectations, given values, sets and boxes; nonnegative correlation |
| [AffiliationExamples](KrishnaFoundations/AffiliationExamples.lean) | 22 | affiliated densities, signals of Examples 6.1 and 6.2, correlation without affiliation |
| [IncompleteInformation](KrishnaFoundations/IncompleteInformation.lean) | 37 | games of incomplete information, dominance, Bayesian-Nash and ex post equilibria, (F.1), (F.2) |
| [AffiliationBridge](KrishnaFoundations/AffiliationBridge.lean) | 53 | order statistics of the others' signals, conditional laws as `ValueDist`, signal structure of a joint density |
| [IncompleteInformationExamples](KrishnaFoundations/IncompleteInformationExamples.lean) | 17 | bridge to MWG's Bayesian games, examples of strict inclusions, interim dominance |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
