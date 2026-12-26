# GilboaSavage

A Lean formalisation of Chapter 11 and Sections 13.1 and 13.2 of Itzhak Gilboa, *Theory of
Decision under Uncertainty*. The source is the lecture-notes draft of 22 July 2008, not the
edition published in 2009; page and theorem numbers are those of the draft. The project contains
Savage's theorem for a finite set of outcomes (Theorem 5: axioms P1-P6) and for any set of
outcomes (Theorem 6: axioms P1-P7, with a bounded utility), both with uniqueness of the
probability and of the utility. It also shows that P1-P6 alone imply neither a bounded utility
nor an expected utility representation, and it treats state-dependent utility.

The library has **213 theorems** (258 declarations). It depends on Mathlib and on
`../03_QualitativeProbability`, `../02_LotteriesBets`, `../../Volume1/05_ChoiceUnderUncertainty`
and `../../RevealedPreferenceTheory/01_Foundations`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [IrrelevantAlternatives](GilboaSavage/IrrelevantAlternatives.lean) | 5 | IIA for choice functions: second best, utility maximisation, a richer set of alternatives (Section 13.1) |
| [EventIntegral](GilboaSavage/EventIntegral.lean) | 35 | Integrals over events for finitely additive probabilities, change of variables, integrals of bets |
| [ExpectedUtilityAxioms](GilboaSavage/ExpectedUtilityAxioms.lean) | 17 | Expected utility with a bounded utility satisfies P1-P7; null events; consistency of the axioms |
| [Calibration](GilboaSavage/Calibration.lean) | 18 | Events as a scale for outcomes: every act with finitely many values is equivalent to a bet |
| [SimpleActs](GilboaSavage/SimpleActs.lean) | 14 | Expected utility on acts with finitely many values, for any set of outcomes, with uniqueness |
| [GeneralActs](GilboaSavage/GeneralActs.lean) | 22 | From acts with finitely many values to all acts by P7; the utility is bounded |
| [SavageTheorem](GilboaSavage/SavageTheorem.lean) | 19 | Theorems 5 and 6 with uniqueness; null events; the versions without P5 and P7 |
| [AxiomClaims](GilboaSavage/AxiomClaims.lean) | 13 | The claims of Sections 11.1 and 11.3 on P1-P7, with footnote 75 |
| [CoinTosses](GilboaSavage/CoinTosses.lean) | 7 | Adding coin tosses to the state space (Section 11.3.8), with footnote 81 |
| [P7Needed](GilboaSavage/P7Needed.lean) | 11 | P1-P6 without any expected utility representation (p. 150) |
| [EvenPartitions](GilboaSavage/EvenPartitions.lean) | 13 | Partitions that split infinitely many events evenly; a linear extension of the limit |
| [UnboundedUtility](GilboaSavage/UnboundedUtility.lean) | 7 | P1-P6 with an unbounded utility, and the St. Petersburg argument (p. 156) |
| [Distributions](GilboaSavage/Distributions.lean) | 7 | Distributions of acts, the relation on lotteries, probabilistic sophistication (Sections 11.6-11.7) |
| [StateDependent](GilboaSavage/StateDependent.lean) | 14 | P3 and P4 as independence, swimsuit and umbrella, formula (22) with finitely many states (Section 13.2) |
| [MeaningOfProbability](GilboaSavage/MeaningOfProbability.lean) | 11 | Mr. Jones, loss of uniqueness with state-dependent utility, the casualties example (pp. 183-185) |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
