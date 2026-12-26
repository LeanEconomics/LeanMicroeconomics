# GilboaLotteriesBets

A Lean formalisation of Chapters 9 and 10 of Itzhak Gilboa, *Theory of Decision under
Uncertainty*. The source is the lecture-notes draft of 22 July 2008, not the edition published
in 2009; page and theorem numbers are those of the draft. The project contains Theorem 3 (von
Neumann and Morgenstern) for lotteries over any set of outcomes, with uniqueness and with the
algebraic, geometric and separation arguments of the book, and Theorem 4 (de Finetti: a
probability vector from preferences between bets), with uniqueness and an extension to
infinitely many states.

The library has **164 theorems** (212 declarations). It depends on Mathlib and on
`../../Volume1/05_ChoiceUnderUncertainty`; `lakefile.toml` also lists
`../../RevealedPreferenceTheory/01_Foundations`, which no module imports.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Lotteries](GilboaLotteriesBets/Lotteries.lean) | 15 | lotteries with finite support, axioms V1-V3, Theorem 3 and its uniqueness, footnotes 65 and 70 |
| [SegmentFacts](GilboaLotteriesBets/SegmentFacts.lean) | 9 | facts (15) and (16) and other consequences of independence on mixture spaces |
| [LotteryExamples](GilboaLotteriesBets/LotteryExamples.lean) | 9 | the St. Petersburg game, unbounded utilities, the thought experiments on continuity |
| [Elicitation](GilboaLotteriesBets/Elicitation.lean) | 8 | normalised utilities and their elicitation from comparisons with two-outcome lotteries |
| [Differences](GilboaLotteriesBets/Differences.lean) | 3 | the ranking of two lotteries depends only on the direction of their difference |
| [Restriction](GilboaLotteriesBets/Restriction.lean) | 13 | lotteries on a subset of outcomes, uniqueness there, patching of finite representations |
| [AlgebraicProof](GilboaLotteriesBets/AlgebraicProof.lean) | 18 | the algebraic proof of Theorem 3: calibration, replacement of outcomes, preference intervals |
| [GeometricProof](GilboaLotteriesBets/GeometricProof.lean) | 13 | the Marschak-Machina triangle, linear and parallel indifference curves, footnote 69 |
| [RadialTopology](GilboaLotteriesBets/RadialTopology.lean) | 13 | the topology of p. 123, its relation to V2, and the failure of joint continuity |
| [RaySeparation](GilboaLotteriesBets/RaySeparation.lean) | 4 | separation of convex sets by a linear functional without a vector topology |
| [SeparationProof](GilboaLotteriesBets/SeparationProof.lean) | 19 | the separation proof of Theorem 3 for an arbitrary set of outcomes |
| [Bets](GilboaLotteriesBets/Bets.lean) | 21 | axioms D1-D5, Theorem 4 with the book's proof and uniqueness, linear representation from D1-D3 |
| [BetExamples](GilboaLotteriesBets/BetExamples.lean) | 13 | additivity and risk neutrality, elicitation of probabilities, the roulette wheel |
| [BetsInfinite](GilboaLotteriesBets/BetsInfinite.lean) | 6 | Theorem 4 for bounded bets on an arbitrary set of states |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
