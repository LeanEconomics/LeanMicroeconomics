# BorgersBayesianDesign

A Lean formalisation of Chapter 6 of Tilman Börgers, *An Introduction to the Theory of Mechanism
Design* (2015): Bayesian incentive compatibility with a common prior; the revelation principle;
independent types, revenue equivalence and budget balance; correlated types, the theorem of
Crémer and McLean with its converse, full surplus extraction, and the theorem of Kosenok and
Severinov on budget balance; payments near independence; and the problems.

The library has **205 theorems** (284 declarations). It depends on Mathlib,
`../02_IncentiveCompatibility`, `../../MicroeconomicTheory/23_MechanismDesign`,
`../../MicroeconomicTheory/05_Production` and `../../AuctionTheory/10_InterdependentMechanisms`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Definitions](BorgersBayesianDesign/Definitions.lean) | 36 | Beliefs, Definitions 6.1-6.6, the two notions of equivalent mechanisms, and their forms for finitely many types |
| [CommonPrior](BorgersBayesianDesign/CommonPrior.lean) | 9 | Ex ante and interim expectations; independence of types means that the prior is a product |
| [RevelationPrinciple](BorgersBayesianDesign/RevelationPrinciple.lean) | 6 | The revelation principle for Bayesian equilibria in pure and mixed strategies |
| [IndependentTypes](BorgersBayesianDesign/IndependentTypes.lean) | 17 | Reduction to Chapter 5, Proposition 6.1, one-dimensional cases, individual rationality and deficits |
| [RevenueEquivalence](BorgersBayesianDesign/RevenueEquivalence.lean) | 8 | Proposition 6.2: false as printed, true with continuity, with an instance |
| [BudgetBalance](BorgersBayesianDesign/BudgetBalance.lean) | 5 | Proposition 6.3: ex ante and ex post budget balance with independent types |
| [FarkasAlternative](BorgersBayesianDesign/FarkasAlternative.lean) | 2 | Proposition 6.5 and the alternative for equations and inequalities with right-hand sides |
| [CremerMcLean](BorgersBayesianDesign/CremerMcLean.lean) | 23 | Definition 6.7, Proposition 6.4 and its converse, failure of revenue equivalence, full extraction |
| [BeliefElicitation](BorgersBayesianDesign/BeliefElicitation.lean) | 8 | The logarithmic scoring rule and the mechanisms built with it |
| [TwoAgents](BorgersBayesianDesign/TwoAgents.lean) | 19 | Tools for examples with two agents |
| [NumericalExample](BorgersBayesianDesign/NumericalExample.lean) | 17 | Example 6.1 with all figures |
| [ProblemTwoBuyers](BorgersBayesianDesign/ProblemTwoBuyers.lean) | 12 | Problem (a): two buyers with slightly correlated valuations |
| [NearIndependence](BorgersBayesianDesign/NearIndependence.lean) | 9 | Large payments for priors close to independence; generic priors |
| [Identifiability](BorgersBayesianDesign/Identifiability.lean) | 14 | Definition 6.8; with two agents it is independence |
| [CorrelatedBudgetBalance](BorgersBayesianDesign/CorrelatedBudgetBalance.lean) | 5 | Proposition 6.6 with a proof, and the necessity of its two conditions |
| [EquivalenceNotions](BorgersBayesianDesign/EquivalenceNotions.lean) | 15 | An instance of Proposition 6.6; Propositions 6.4 and 6.6 fail with the stronger notion of equivalence |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
