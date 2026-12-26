# IncentivesNonVerifiability

A Lean formalisation of Chapter 6 of Jean-Jacques Laffont and David Martimort, *The Theory of
Incentives I* (draft of 6 February 2001): contracting when the principal and the agent both
observe a state that a court cannot verify. It covers ex post bargaining, incentive contracts,
Nash implementation of the first best with two players, monotonicity, subgame perfect
implementation, and risk aversion.

The library has **142 theorems** (244 declarations). It depends, through Lake `path`
requirements, on `IncentivesRentExtraction` and on Osborne and Rubinstein project 09
(`ORImplementation`).

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Mechanisms](IncentivesNonVerifiability/Mechanisms.lean) | 17 | mechanisms with two reports, Nash and unique implementation (Definitions 6.1-6.5), Proposition 6.1, strictly dominant truth-telling, mixed strategies |
| [MixedExample](IncentivesNonVerifiability/MixedExample.lean) | 3 | footnote 3 fails for unique implementation: a mechanism with one pure equilibrium and another mixed one |
| [ExPostBargaining](IncentivesNonVerifiability/ExPostBargaining.lean) | 11 | Section 6.2: ex post offers, the Nash bargaining problem (P) with its participation constraints, (6.1)-(6.3) |
| [IncentiveContracts](IncentivesNonVerifiability/IncentiveContracts.lean) | 8 | Section 6.3: (6.4), sale of the firm with any number of types and any costs, non-responsiveness, risk-averse agent |
| [NashFirstBest](IncentivesNonVerifiability/NashFirstBest.lean) | 28 | Section 6.4: Figures 6.4-6.6, (6.11)-(6.16), Proposition 6.2 with an analytic proof, general utilities |
| [Monotonicity](IncentivesNonVerifiability/Monotonicity.lean) | 13 | Definition 6.6, footnote 5, Proposition 6.3 through Osborne and Rubinstein's Proposition 186.2 |
| [ChallengeGame](IncentivesNonVerifiability/ChallengeGame.lean) | 22 | three-stage extensive forms: subgame perfect equilibria by backward induction, uniqueness |
| [BidimensionalExample](IncentivesNonVerifiability/BidimensionalExample.lean) | 22 | Section 6.5: the first best of the quadratic example, Figure 6.7, failure of monotonicity |
| [SubgamePerfectImplementation](IncentivesNonVerifiability/SubgamePerfectImplementation.lean) | 7 | (6.21)-(6.26), Figure 6.8, unique subgame perfect implementation in all states |
| [RiskAversion](IncentivesNonVerifiability/RiskAversion.lean) | 11 | Section 6.6: risk-averse agent, risk-averse principal, (6.27)-(6.34), Figure 6.10 |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
