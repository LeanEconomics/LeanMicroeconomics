# IncentivesParticipationConstraints

A Lean formalisation of Chapter 3 of Jean-Jacques Laffont and David Martimort, *The Theory of
Incentives I* (draft of 6 February 2001): adverse selection with three or more types and with
two-dimensional types, type-dependent reservation utilities and countervailing incentives,
random participation, limited liability, audits, redistribution, and bunching with a continuum
of types.

The library has **334 theorems** (634 declarations). It depends, through a Lake `path`
requirement, on `IncentivesRentExtraction`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [OutputTools](IncentivesParticipationConstraints/OutputTools.lean) | 23 | Strictly concave output choice, two outputs with an ordering constraint, objectives with a kink |
| [ThreeTypes](IncentivesParticipationConstraints/ThreeTypes.lean) | 25 | Three types: local and global constraints, Proposition 3.1 with both regimes and the boundary, Definition 3.1 |
| [SpenceMirrlees](IncentivesParticipationConstraints/SpenceMirrlees.lean) | 10 | The Spence-Mirrlees condition (3.18), single crossing, local constraints suffice for finitely many types |
| [SpenceMirrleesContinuum](IncentivesParticipationConstraints/SpenceMirrleesContinuum.lean) | 8 | Appendix 3.2: local and global incentive compatibility with a continuum of types |
| [ManyTypes](IncentivesParticipationConstraints/ManyTypes.lean) | 25 | The optimal contract for any finite number of types and the monotone hazard rate property |
| [TwoDimensional](IncentivesParticipationConstraints/TwoDimensional.lean) | 25 | Two-dimensional types: Proposition 3.2 among all four-type mechanisms, corrected (3.28)-(3.32) |
| [MultiDimExamples](IncentivesParticipationConstraints/MultiDimExamples.lean) | 6 | Unknown fixed cost; a retailer with unknown cost and demand |
| [Exclusion](IncentivesParticipationConstraints/Exclusion.lean) | 3 | Shut-down of types with a continuum of two-dimensional types (Section 3.3.3) |
| [TypeDependent](IncentivesParticipationConstraints/TypeDependent.lean) | 24 | Type-dependent participation constraints: the five cases of Section 3.4.1 |
| [CountervailingPooling](IncentivesParticipationConstraints/CountervailingPooling.lean) | 5 | Three types with type-dependent participation: pooling caused by countervailing incentives (p. 113) |
| [OutsideExamples](IncentivesParticipationConstraints/OutsideExamples.lean) | 15 | State dependent fixed costs, bypass, downsizing the public sector, international trade |
| [InsuranceMonopoly](IncentivesParticipationConstraints/InsuranceMonopoly.lean) | 37 | Insurance contracts of a monopolist, (3.53)-(3.68) |
| [RandomParticipation](IncentivesParticipationConstraints/RandomParticipation.lean) | 26 | Random participation constraints: Proposition 3.3 with an explicit meaning of small noise |
| [LimitedLiability](IncentivesParticipationConstraints/LimitedLiability.lean) | 14 | Ex ante contracting with limited liability: Propositions 3.4 and 3.5, Appendix 3.3 |
| [Audits](IncentivesParticipationConstraints/Audits.lean) | 19 | Audit mechanisms: revelation principle, Proposition 3.6 for exogenous and endogenous punishments |
| [AuditFinance](IncentivesParticipationConstraints/AuditFinance.lean) | 12 | Costly state verification with two profits; the threat of termination |
| [Redistribution](IncentivesParticipationConstraints/Redistribution.lean) | 15 | Redistribution under adverse selection: Proposition 3.7 and (3.120) |
| [LayerCake](IncentivesParticipationConstraints/LayerCake.lean) | 9 | Surplus of a monotone schedule unit by unit; integrals of virtual costs |
| [Ironing](IncentivesParticipationConstraints/Ironing.lean) | 14 | Appendix 3.1: existence, uniqueness and characterisation of the optimal contract without hazard rate assumption |
| [BunchingIntervals](IncentivesParticipationConstraints/BunchingIntervals.lean) | 19 | Appendix 3.1: bunching intervals, (3.127)-(3.131), equivalence with the Pontryagin conditions, an example |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
