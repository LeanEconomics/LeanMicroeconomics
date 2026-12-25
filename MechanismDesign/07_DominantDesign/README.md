# BorgersDominantDesign

A Lean formalisation of Chapter 7 of Tilman Börgers, *An Introduction to the Theory of Mechanism
Design* (2015): characterisations of dominant strategy incentive compatibility;
Vickrey-Clarke-Groves mechanisms and their uniqueness; positive association of differences and
affine maximisers; the equivalence of a budget-balanced VCG mechanism with a separation of
maximal welfare (Holmström); bilateral trade and public goods; and Problems (a)-(c). Roberts'
theorem is stated in corrected form and reduced to its classical case; the results that need it
take it as an explicit hypothesis, which `../10_RobertsHylland` proves.

The library has **125 theorems** (155 declarations). It depends on Mathlib,
`../02_IncentiveCompatibility` and `../../MicroeconomicTheory/23_MechanismDesign`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Definitions](BorgersDominantDesign/Definitions.lean) | 6 | Definitions 7.1-7.8, the corrected statement of Roberts' theorem, reduction to one agent |
| [DominantStrategyRules](BorgersDominantDesign/DominantStrategyRules.lean) | 12 | Revelation principle, Bayesian incentive compatibility, random payments, Propositions 7.1 and 7.2 |
| [TransferEquivalence](BorgersDominantDesign/TransferEquivalence.lean) | 8 | Proposition 7.3: uniqueness of transfers, counterexample to the printed statement |
| [VCGMechanisms](BorgersDominantDesign/VCGMechanisms.lean) | 23 | Proposition 7.4, display (7.1), Corollary 7.1 and its counterexample, Problems (a) and (b) |
| [GrovesComparison](BorgersDominantDesign/GrovesComparison.lean) | 6 | Agreement with the Groves mechanisms of MWG, Corollary 7.1 on the unrestricted domain |
| [PositiveAssociation](BorgersDominantDesign/PositiveAssociation.lean) | 19 | Propositions 7.5 and 7.8, the easy half of Proposition 7.7, tie-breaking with zero weights |
| [RobertsRepairs](BorgersDominantDesign/RobertsRepairs.lean) | 23 | Counterexamples to Propositions 7.6 and 7.7, corrected Proposition 7.6 given Roberts' theorem |
| [RobertsReduction](BorgersDominantDesign/RobertsReduction.lean) | 2 | Reduction of Roberts' theorem to surjective rules on utility functions |
| [BudgetBalance](BorgersDominantDesign/BudgetBalance.lean) | 8 | Propositions 7.9 and 7.10, mixed differences, revenue bound for individually rational VCG mechanisms |
| [TradeAndPublicGoods](BorgersDominantDesign/TradeAndPublicGoods.lean) | 18 | Bilateral trade and public goods models, Problem (c) |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
