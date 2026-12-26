# IncentivesMoralHazard

A Lean formalisation of Chapter 4 of Jean-Jacques Laffont and David Martimort, *The Theory of
Incentives I* (draft of 6 February 2001): the principal-agent model with two effort levels,
limited liability, risk aversion, many outcomes, informative signals and the comparison of
information structures, applications to labour, financial and insurance contracts, and a
continuum of outcomes.

The library has **286 theorems** (417 declarations). It depends, through a Lake `path`
requirement, on MWG Chapter 14 (`MWGPrincipalAgent`).

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](IncentivesMoralHazard/Basic.lean) | 34 | the agent's utility on an interval of transfers, its inverse `h`, risk aversion, derivative of `h`; risk-neutral, logarithmic and CARA instances |
| [Model](IncentivesMoralHazard/Model.lean) | 29 | two outcomes, two efforts: incentive-feasible contracts, first and second best, change of variables, effort choice, (4.1)-(4.9) |
| [RiskNeutral](IncentivesMoralHazard/RiskNeutral.lean) | 13 | risk neutrality: (4.10)-(4.14), Proposition 4.1, selling the firm |
| [LimitedLiability](IncentivesMoralHazard/LimitedLiability.lean) | 13 | limited liability: Proposition 4.2 with all optima, (4.22)-(4.23), Proposition 4.3, Appendix 4.1 |
| [RiskAversion](IncentivesMoralHazard/RiskAversion.lean) | 25 | risk aversion: Proposition 4.4 and its multipliers, bounded utility, (4.34)-(4.36), Proposition 4.5 |
| [Quadratic](IncentivesMoralHazard/Quadratic.lean) | 13 | the quadratic inverse utility, (4.37)-(4.39), comparative statics of the agency cost |
| [Finite](IncentivesMoralHazard/Finite.lean) | 26 | information structures with finitely many outcomes, `C^SB(π)`, effort choice, moving support |
| [FiniteLimitedLiability](IncentivesMoralHazard/FiniteLimitedLiability.lean) | 14 | many outcomes with limited liability: (4.40)-(4.43), bang-bang payments, MLRP, Proposition 4.6, the example of p. 165 |
| [FiniteRiskAversion](IncentivesMoralHazard/FiniteRiskAversion.lean) | 22 | many outcomes with risk aversion: existence, uniqueness, binding constraints, multipliers (4.46)-(4.48), sufficiency, monotone payments |
| [Signals](IncentivesMoralHazard/Signals.lean) | 13 | informative signals: (4.49)-(4.53), Proposition 4.7 as an exact equivalence, value of a signal |
| [InformationStructures](IncentivesMoralHazard/InformationStructures.lean) | 19 | Blackwell order, Proposition 4.8, Blackwell's theorem for two states, Kim's ranking |
| [LaborContracts](IncentivesMoralHazard/LaborContracts.lean) | 11 | efficiency wages, sharecropping, wholesale contracts (Sections 4.9.1-4.9.3) |
| [FinancialContracts](IncentivesMoralHazard/FinancialContracts.lean) | 10 | loans, credit rationing, the debt contract, private benefits (Section 4.9.4) |
| [InsuranceContracts](IncentivesMoralHazard/InsuranceContracts.lean) | 18 | monopolistic and competitive insurance under moral hazard (Section 4.9.5) |
| [Continuum](IncentivesMoralHazard/Continuum.lean) | 26 | a continuum of performances: Appendix 4.2 with multipliers derived, and a solved example |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
