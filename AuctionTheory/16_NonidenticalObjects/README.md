# KrishnaNonidenticalObjects

A Lean formalisation of Chapter 16 of Vijay Krishna, *Auction Theory* (2nd edition, 2010): the
sale of several nonidentical objects to buyers with values for packages. It covers revenue
equivalence, the VCG mechanism and its revenue, substitutes and complements, bundling, the
allocation problem as an integer program and its linear relaxation, and sequential English
auctions with budget constraints.

The library has **194 theorems** (319 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations` and on MWG Chapter 23 (`MWGMechanismDesign`).

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Packages](KrishnaNonidenticalObjects/Packages.lean) | 37 | package values, allocations, welfare, efficient allocations and the VCG payments, (16.2)-(16.5) |
| [Mechanisms](KrishnaNonidenticalObjects/Mechanisms.lean) | 17 | direct mechanisms, the payoff formula (16.1), Proposition 16.1 and randomised mechanisms |
| [VCGMechanism](KrishnaNonidenticalObjects/VCGMechanism.lean) | 21 | dominance, incentive compatibility and individual rationality of the VCG mechanism |
| [EfficientMechanisms](KrishnaNonidenticalObjects/EfficientMechanisms.lean) | 16 | Proposition 16.2 and the seller's revenue, with the role of ties |
| [Substitutes](KrishnaNonidenticalObjects/Substitutes.lean) | 10 | (16.6)-(16.9), subadditive, superadditive and additive values, Problem 16.3 |
| [Bundling](KrishnaNonidenticalObjects/Bundling.lean) | 23 | bundles, constrained efficiency, the second-price auction and Proposition 16.3 |
| [BundlingExamples](KrishnaNonidenticalObjects/BundlingExamples.lean) | 22 | Example 16.1 and Problems 16.1 and 16.2 |
| [AllocationProblem](KrishnaNonidenticalObjects/AllocationProblem.lean) | 8 | the integer program (16.11)-(16.13), additive values and identical objects |
| [LinearOrder](KrishnaNonidenticalObjects/LinearOrder.lean) | 12 | linearly ordered objects and the linear programming relaxation |
| [BudgetAuctions](KrishnaNonidenticalObjects/BudgetAuctions.lean) | 28 | two sequential English auctions with and without budgets |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
