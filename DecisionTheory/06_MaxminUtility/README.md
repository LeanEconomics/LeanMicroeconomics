# GilboaMaxminUtility

A Lean formalisation of Chapter 18 and of the Ellsberg examples of Section 13.3 of Itzhak
Gilboa, *Theory of Decision under Uncertainty*. The source is the lecture-notes draft of 22 July
2008, not the edition published in 2009; page and theorem numbers are those of the draft. For a
finite set of states, the project contains Theorem 9 (Gilboa and Schmeidler: maxmin expected
utility) with uniqueness of the set of probabilities, Schmeidler's theorem on convex capacities
and their core, Bewley's unanimity representation in a weak and a strict version, and the
combination of the two rules in Section 18.7.

The library has **217 theorems** (313 declarations). It depends on Mathlib and on
`../05_ChoquetUtility`, `../../Volume1/05_ChoiceUnderUncertainty`,
`../../RevealedPreferenceTheory/01_Foundations` and `../../Supermodularity/08_ConvexGames`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Priors](GilboaMaxminUtility/Priors.lean) | 41 | Expected values for a prior; closed sets of priors; the minimum in (25), its attainment, convex hulls and closures; separation of closed convex sets |
| [SuperlinearFunctionals](GilboaMaxminUtility/SuperlinearFunctionals.lean) | 5 | Monotone, superlinear, normalized functionals on `S → ℝ` are the minimal expected values over a unique closed convex set of priors |
| [CapacityCore](GilboaMaxminUtility/CapacityCore.lean) | 12 | Convex games: marginal contributions, the core, Shapley's theorem, Schmeidler's characterization by the Choquet integral; concave capacities |
| [MaxminAxioms](GilboaMaxminUtility/MaxminAxioms.lean) | 18 | C-Independence, Uncertainty Aversion, the maxmin representation; necessity of the axioms and an instance |
| [MaxminTheorem](GilboaMaxminUtility/MaxminTheorem.lean) | 15 | Theorem 9 of Gilboa and Schmeidler with a complete proof and uniqueness; footnote 124 |
| [ChoquetComparison](GilboaMaxminUtility/ChoquetComparison.lean) | 9 | Choquet and maxmin expected utility: the cognitive interpretation, uncertainty aversion as convexity, capacities that are not convex or have an empty core |
| [PriorExamples](GilboaMaxminUtility/PriorExamples.lean) | 21 | The sets `C₁`, `C₂`, `C₃` of Section 18.2: not cores, and `C₂`, `C₃` not described by finitely many inequalities; the printed `C₃` is empty |
| [MaxminApplications](GilboaMaxminUtility/MaxminApplications.lean) | 19 | Interpretation of the set of priors, cost functions of probabilities, and the interval of prices without trade of Dow and Werlang |
| [PreferenceCones](GilboaMaxminUtility/PreferenceCones.lean) | 11 | Closed and open convex cones as sets of functions with nonnegative or positive expected values; the cone of a relation that satisfies Independence |
| [BewleyTheorem](GilboaMaxminUtility/BewleyTheorem.lean) | 13 | The unanimity representation (26) for weak preference: axioms, representation, uniqueness, and completeness only for a single prior |
| [BewleyStrict](GilboaMaxminUtility/BewleyStrict.lean) | 11 | Bewley's representation of strict preference by strict inequalities: axioms, representation and uniqueness |
| [TwoRationalities](GilboaMaxminUtility/TwoRationalities.lean) | 14 | Objective and subjective rationality: Consistency and Caution as inclusions of the two sets of priors; Independence; cycles |
| [EllsbergParadox](GilboaMaxminUtility/EllsbergParadox.lean) | 28 | The two-urn and the single-urn paradox: P2, probabilities, and maxmin preferences; symmetric priors; larger models; number of states |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
