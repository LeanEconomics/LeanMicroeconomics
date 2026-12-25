# BorgersIncentiveCompatibility

A Lean formalisation of Chapter 5 of Tilman Börgers, *An Introduction to the Theory of Mechanism
Design* (2015): implementable decision rules for one agent with arbitrary types and
alternatives; Rochet's theorem on cyclical monotonicity; lotteries; one-dimensional and rich
type spaces, on which weak monotonicity suffices; revenue equivalence for convex utility;
individual rationality; and Problems (a)-(e).

The library has **183 theorems** (248 declarations). It depends on Mathlib only.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Definitions](BorgersIncentiveCompatibility/Definitions.lean) | 1 | Direct mechanisms for one agent, incentive compatibility, implementable rules, weak and cyclical monotonicity |
| [DirectMechanisms](BorgersIncentiveCompatibility/DirectMechanisms.lean) | 24 | Revelation principle, deterministic payments, Proposition 5.1, the example of Figure 5.1, invariance of implementability |
| [CyclicalMonotonicity](BorgersIncentiveCompatibility/CyclicalMonotonicity.lean) | 24 | Proposition 5.2 (Rochet) with the function `V` and its transfers; cycles without repetitions, permutation form, finite sets of types |
| [LotteryOutcomes](BorgersIncentiveCompatibility/LotteryOutcomes.lean) | 16 | Proposition 5.3: rules on lotteries as subgradients of convex functions, on convex and arbitrary type spaces |
| [OrderedTypes](BorgersIncentiveCompatibility/OrderedTypes.lean) | 15 | Definitions 5.6-5.9, Propositions 5.4 and 5.5, the order of types and its embedding in the real line |
| [PaymentScheme](BorgersIncentiveCompatibility/PaymentScheme.lean) | 15 | Proposition 5.6 with the book's payment scheme, and without finiteness and boundedness |
| [AppliedModels](BorgersIncentiveCompatibility/AppliedModels.lean) | 13 | Linear utility, single crossing, the models of Chapters 2-4, Problem (e), concrete cases of Proposition 5.6 |
| [ProblemSolutions](BorgersIncentiveCompatibility/ProblemSolutions.lean) | 18 | Problems (a)-(d) of Section 5.11, with the counterexample to Problem (c) |
| [RichTypeSpaces](BorgersIncentiveCompatibility/RichTypeSpaces.lean) | 16 | Definition 5.10, Proposition 5.7 refuted as printed and proved in corrected form with variants |
| [RichLotteries](BorgersIncentiveCompatibility/RichLotteries.lean) | 13 | Weak monotonicity does not suffice for lotteries over three outcomes with all Bernoulli utilities |
| [RevenueEnvelope](BorgersIncentiveCompatibility/RevenueEnvelope.lean) | 4 | Envelope theorem on an interval for families of convex continuous functions, without slope bounds |
| [RevenueEquivalence](BorgersIncentiveCompatibility/RevenueEquivalence.lean) | 18 | Proposition 5.8 refuted as printed and proved for continuous convex utility; envelope formula |
| [ParticipationConstraint](BorgersIncentiveCompatibility/ParticipationConstraint.lean) | 6 | Definition 5.11, Proposition 5.9 and its special cases for a buyer and a seller |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
