# StrzaleckiMenusExpectations

A Lean formalisation of Chapter 8 of Tomasz Strzalecki, *Stochastic Choice Theory* (2025): the
Bellman equation, Kreps's theorem on preference for flexibility (Theorem 8.6), a complete proof
of the theorem of Dekel, Lipman and Rustichini (Theorem 8.10) for all nonempty compact menus of
lotteries, uniqueness of the subjective states (8.11), the Ahn-Sarver theorem on rational
expectations (8.15), and preference reversals (8.17).

The library has **205 theorems** (301 declarations). It depends on Mathlib and on the projects
listed in `lakefile.toml`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [LotteryMenus](StrzaleckiMenusExpectations/LotteryMenus.lean) | 29 | Compact menus of lotteries, mixtures, the maximum of an expected utility over a menu, convex hulls |
| [MenuUtility](StrzaleckiMenusExpectations/MenuUtility.lean) | 6 | Axioms for preferences over menus of lotteries, linear utility on menus and its uniqueness |
| [NormalizedStates](StrzaleckiMenusExpectations/NormalizedStates.lean) | 24 | Normalized Bernoulli utilities, the scale of a utility, preferences and normalizations |
| [StateMeasure](StrzaleckiMenusExpectations/StateMeasure.lean) | 15 | Integral representation of linear monotone functions of menus, uniqueness of the measure |
| [DekelLipmanRustichini](StrzaleckiMenusExpectations/DekelLipmanRustichini.lean) | 19 | DLR representations, Theorem 8.10 |
| [KoopmansRepresentation](StrzaleckiMenusExpectations/KoopmansRepresentation.lean) | 12 | Preference for Flexibility, Modularity, Theorem 8.6, temptation, weak uniqueness |
| [BellmanEquation](StrzaleckiMenusExpectations/BellmanEquation.lean) | 12 | Definition 8.1, identification of the discount factor, simple domain, Example 8.2 |
| [SubjectiveStates](StrzaleckiMenusExpectations/SubjectiveStates.lean) | 21 | Theorem 8.11: uniqueness of the relevant preferences and of the support |
| [FiniteRandomUtility](StrzaleckiMenusExpectations/FiniteRandomUtility.lean) | 19 | Random expected utility with ties and finitely many realizations, separating menus |
| [RationalExpectations](StrzaleckiMenusExpectations/RationalExpectations.lean) | 32 | Ahn-Sarver pairs, Sophistication, Theorem 8.15 and its two directions |
| [ScaleIdentification](StrzaleckiMenusExpectations/ScaleIdentification.lean) | 8 | What each primitive identifies, state-independence of the scale |
| [PreferenceReversal](StrzaleckiMenusExpectations/PreferenceReversal.lean) | 8 | Preference reversals, Theorem 8.17 |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
