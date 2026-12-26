# IncentivesRentExtraction

A Lean formalisation of Chapter 2 of Jean-Jacques Laffont and David Martimort, *The Theory of
Incentives I* (draft of 6 February 2001): the optimal contract with two types under adverse
selection, the revelation principle, general costs and non-responsiveness, contracting before
the type is known with risk aversion on either side, random mechanisms, informative signals,
applications, and a continuum of types.

The library has **400 theorems** (676 declarations). It depends, through Lake `path`
requirements, on MWG Chapters 14 (`MWGPrincipalAgent`) and 23 (`MWGMechanismDesign`).

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [OutputChoice](IncentivesRentExtraction/OutputChoice.lean) | 48 | maximising a strictly concave surplus over `q ≥ 0`: existence, uniqueness, first-order conditions, corners, comparative statics; `SurplusFn`, `Inada`, `output` |
| [TwoTypeProgram](IncentivesRentExtraction/TwoTypeProgram.lean) | 18 | the general two-type screening program with arbitrary outputs, type-dependent surplus and reservation utilities, ex post and ex ante participation; menus in transfers and in rents |
| [BasicModel](IncentivesRentExtraction/BasicModel.lean) | 31 | the basic model, first best, incentive feasible menus, rents, (2.1)-(2.23) |
| [OptimalContract](IncentivesRentExtraction/OptimalContract.lean) | 30 | Proposition 2.1 with existence and uniqueness, (2.24)-(2.29), (2.33), Pareto optimality, renegotiation and reneging |
| [ShutDown](IncentivesRentExtraction/ShutDown.lean) | 13 | shut-down of the inefficient type, (2.30)-(2.32), footnote 11 |
| [RevelationPrinciple](IncentivesRentExtraction/RevelationPrinciple.lean) | 5 | Definitions 2.3-2.5 and Proposition 2.2 for arbitrary types, messages and utilities |
| [GeneralCosts](IncentivesRentExtraction/GeneralCosts.lean) | 24 | general cost functions, Spence-Mirrlees condition, Proposition 2.3, the reverse case |
| [NonResponsiveness](IncentivesRentExtraction/NonResponsiveness.lean) | 22 | common values: non-responsiveness, optimal pooling, (2.51)-(2.55) |
| [MultiOutput](IncentivesRentExtraction/MultiOutput.lean) | 10 | several outputs, (2.56)-(2.59), an example with an upward distortion |
| [ExAnte](IncentivesRentExtraction/ExAnte.lean) | 15 | ex ante contracting with a risk-neutral agent, Proposition 2.5, (2.60)-(2.63), (2.69)-(2.74); `UtilityFn` |
| [InterimRiskAverse](IncentivesRentExtraction/InterimRiskAverse.lean) | 12 | a risk-averse principal with ex post participation constraints, (2.75) |
| [RiskAverseAgent](IncentivesRentExtraction/RiskAverseAgent.lean) | 29 | a risk-averse agent and ex ante contracting: Proposition 2.4, (2.64), (2.65), Appendix 2.2 |
| [ConstantRiskAversion](IncentivesRentExtraction/ConstantRiskAversion.lean) | 15 | constant absolute risk aversion, (2.66)-(2.68), limits of zero and infinite risk aversion |
| [StochasticMechanisms](IncentivesRentExtraction/StochasticMechanisms.lean) | 15 | random mechanisms as pairs of probability measures: they never beat the optimal menu; common values |
| [VerifiableSignal](IncentivesRentExtraction/VerifiableSignal.lean) | 7 | an ex post verifiable signal, (2.83)-(2.87) |
| [InformationStructure](IncentivesRentExtraction/InformationStructure.lean) | 24 | ex ante signals and more favourable distributions of types, (2.88)-(2.95) |
| [ValueScreening](IncentivesRentExtraction/ValueScreening.lean) | 20 | regulation, nonlinear pricing, quality, financial contracts, insured labour contracts, (2.96)-(2.112) |
| [LaborIncome](IncentivesRentExtraction/LaborIncome.lean) | 19 | labour contracts with income effects, (2.113)-(2.122) |
| [Continuum](IncentivesRentExtraction/Continuum.lean) | 11 | incentive compatibility with a continuum of types, (2.123)-(2.135) |
| [ContinuumOptimal](IncentivesRentExtraction/ContinuumOptimal.lean) | 25 | the optimal contract with a continuum of types among all mechanisms, (2.136)-(2.149) |
| [ContinuumTariff](IncentivesRentExtraction/ContinuumTariff.lean) | 7 | implementation by a nonlinear tariff, (2.150), (2.151), footnote 32 |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
