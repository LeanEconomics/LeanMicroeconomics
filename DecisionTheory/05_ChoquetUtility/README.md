# GilboaChoquetUtility

A Lean formalisation of Chapters 15 and 16 and Sections 17.3 and 17.4 of Itzhak Gilboa, *Theory
of Decision under Uncertainty*. The source is the lecture-notes draft of 22 July 2008, not the
edition published in 2009; page and theorem numbers are those of the draft. For a finite set of
states and any set of outcomes, the project contains the Choquet integral and comonotonic
additivity, Theorem 7 (Anscombe and Aumann) and Theorem 8 (Schmeidler: expected utility with a
non-additive probability), both with uniqueness, and rank-dependent utility as a Choquet
integral.

The library has **173 theorems** (256 declarations). It depends on Mathlib and on
`../../Volume1/05_ChoiceUnderUncertainty`, `../../RevealedPreferenceTheory/01_Foundations` and
`../../Supermodularity/08_ConvexGames`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Capacities](GilboaChoquetUtility/Capacities.lean) | 9 | Capacities, additive set functions, probability vectors, the unknown coin (Section 16.1) |
| [ChoquetIntegral](GilboaChoquetUtility/ChoquetIntegral.lean) | 21 | The Choquet integral: independence of the list of states, formula by levels, monotonicity, shifts, homogeneity, continuity |
| [ChoquetFormulas](GilboaChoquetUtility/ChoquetFormulas.lean) | 14 | Formula (23) and its second form for all representations, the integral of `v(f ≥ t)`, functions with negative values, additive `v` |
| [RiemannDifficulties](GilboaChoquetUtility/RiemannDifficulties.lean) | 12 | The Riemann-style sum is ambiguous, discontinuous and not monotone; the Choquet integral of the same functions |
| [Comonotonicity](GilboaChoquetUtility/Comonotonicity.lean) | 16 | Comonotonic functions, the vectors `p_π`, cones, comonotonic additivity |
| [Acts](GilboaChoquetUtility/Acts.lean) | 8 | Acts, AA1-AA5, comonotonic acts, Comonotonic Independence, utility of constant acts |
| [CertaintyEquivalents](GilboaChoquetUtility/CertaintyEquivalents.lean) | 4 | Certainty equivalents and a utility functional on acts from AA1, AA2 and AA4 |
| [ComonotonicFunctionals](GilboaChoquetUtility/ComonotonicFunctionals.lean) | 1 | Comonotonically affine functionals on `[0, 1]`-valued functions are Choquet integrals |
| [SchmeidlerTheorem](GilboaChoquetUtility/SchmeidlerTheorem.lean) | 23 | Theorem 8 with uniqueness, the printed AA5, the representation on a cone |
| [AnscombeAumannTheorem](GilboaChoquetUtility/AnscombeAumannTheorem.lean) | 19 | Theorem 7 with uniqueness, the form with a measure, comparison with Kreps, utilities of the states |
| [EventsHedging](GilboaChoquetUtility/EventsHedging.lean) | 12 | Rankings of events, violation of cancellation, the known and the unknown coin, the hedging example |
| [ProbabilityDistortion](GilboaChoquetUtility/ProbabilityDistortion.lean) | 13 | Formula (24): additive distortions, its difficulties, the certainty effect and Allais's paradox (Section 17.3) |
| [RankDependentUtility](GilboaChoquetUtility/RankDependentUtility.lean) | 21 | Rank-dependent utility: weights, equality with a Choquet integral, dominance, a capacity that is not a distorted probability (Section 17.4) |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
