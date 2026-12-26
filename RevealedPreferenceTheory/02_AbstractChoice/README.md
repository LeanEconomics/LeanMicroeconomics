# CEAbstractChoice

A Lean formalisation of Chapter 2 of Christopher P. Chambers and Federico Echenique, *Revealed
Preference Theory* (2016): choice functions on arbitrary families of budgets; strong
rationalization, congruence and the weak axiom; satisficing; weak rationalization by preferences
that are monotonic for an order pair; Fishburn's theorem on subrationalizability; and the random
decision selection mechanism.

The library has **188 theorems** (253 declarations). It depends on Mathlib and
`../01_Foundations`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Definitions](CEAbstractChoice/Definitions.lean) | 1 | choice functions, rationalization, the revealed preference pair, congruence and the weak axiom |
| [FiniteTables](CEAbstractChoice/FiniteTables.lean) | 9 | choice functions given by a finite list of budgets and chosen sets, with decidable forms of the axioms |
| [StrongRationalization](CEAbstractChoice/StrongRationalization.lean) | 35 | introduction and Section 2.1: Example 2.1, Proposition 2.2, V-axiom, Theorems 2.3-2.6, Proposition 2.7 |
| [WeakAxiomTheorems](CEAbstractChoice/WeakAxiomTheorems.lean) | 30 | Section 2.1.1: weak axiom, Theorems 2.8-2.10 and 2.12, Corollary 2.11, conditions alpha and beta |
| [MaximalQuasitransitive](CEAbstractChoice/MaximalQuasitransitive.lean) | 18 | Sections 2.1.2-2.1.3: maximal rationalizability, Examples 2.13 and 2.15, Proposition 2.14, relations recovered from choices |
| [Satisficing](CEAbstractChoice/Satisficing.lean) | 12 | Section 2.2: Theorems 2.16 and 2.17, the weakened weak axiom, the example of p. 24 |
| [WeakRationalization](CEAbstractChoice/WeakRationalization.lean) | 26 | Theorem 2.18, the generalized axiom, Theorem 2.19 with utility, footnote 3, Proposition 2.20, Theorem 2.21 |
| [WeakObservations](CEAbstractChoice/WeakObservations.lean) | 12 | Theorem 2.19 for families of observations and for Euclidean consumption bundles |
| [WeakExamples](CEAbstractChoice/WeakExamples.lean) | 5 | instances of §2.3, necessity of the hypotheses of Theorem 2.19, preferences versus complete relations |
| [Subrationalizability](CEAbstractChoice/Subrationalizability.lean) | 26 | partial congruence, Proposition 2.22, Theorem 2.23 (Fishburn), limits of the theorem, falsifiability |
| [ElicitationRandomSelection](CEAbstractChoice/ElicitationRandomSelection.lean) | 14 | the random decision selection mechanism, §2.5 |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
