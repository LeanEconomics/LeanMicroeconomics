# StrzaleckiPerturbedUtility

A Lean formalisation of Sections 3.8 and 3.9 of Tomasz Strzalecki, *Stochastic Choice Theory*
(2025): additive perturbed utility, its first-order condition and examples (logit, sparsemax);
the characterisation by Acyclicity, with and without Positivity; and single-crossing random
utility, characterised by Regularity and Centrality, with a unique distribution over
preferences. Proposition 3.36 is in `../02_LogitMixtures`. `IsFechnerian` is defined here for
binary menus; `../03_FechnerTransitivity` treats Fechnerian models in full.

The library has **141 theorems** (194 declarations). It depends on Mathlib,
`../01_RandomUtility`, `../02_LogitMixtures`, `../../RevealedPreferenceTheory/01_Foundations`
and `../../RevealedPreferenceTheory/05_StochasticChoice`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [AdditiveCost](StrzaleckiPerturbedUtility/AdditiveCost.lean) | 36 | Definitions 3.34 and 3.37 with values in `(-∞, ∞]`; the exchange inequality; APU implies Regularity, steep cost implies Positivity, the first-order condition, uniqueness of the solution, rankings, the buses |
| [CostExamples](StrzaleckiPerturbedUtility/CostExamples.lean) | 26 | Existence of the model for lower semicontinuous costs; entropy cost and logit, logarithmic cost, quadratic cost and sparsemax |
| [CostInterpolation](StrzaleckiPerturbedUtility/CostInterpolation.lean) | 6 | Costs with given marginal costs or supporting lines at finitely many points (tool for Theorem 3.39) |
| [Acyclicity](StrzaleckiPerturbedUtility/Acyclicity.lean) | 11 | Axiom 3.38, its consequences for menu effects and rankings, and its equivalence with an additive representation |
| [AdditiveTheorem](StrzaleckiPerturbedUtility/AdditiveTheorem.lean) | 14 | Theorem 3.39; the claim on additive representations of p. 42, corrected; a version without Positivity |
| [BinaryAndClasses](StrzaleckiPerturbedUtility/BinaryAndClasses.lean) | 6 | APU on binary menus is Fechnerian, Acyclicity on binary menus; APU and ARU are different classes |
| [SingleCrossing](StrzaleckiPerturbedUtility/SingleCrossing.lean) | 17 | Single-crossing random utility, Axiom 3.40, necessity and uniqueness in Theorem 3.41, Example 2.14 revisited |
| [SingleCrossingTheorem](StrzaleckiPerturbedUtility/SingleCrossingTheorem.lean) | 25 | Theorem 3.41 with our own proof of sufficiency; Strong Centrality and single-peaked preferences |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
