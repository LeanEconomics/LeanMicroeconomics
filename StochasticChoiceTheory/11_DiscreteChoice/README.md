# StrzaleckiDiscreteChoice

A Lean formalisation of Chapter 10 of Tomasz Strzalecki, *Stochastic Choice Theory* (2025):
choice with attributes, the social surplus and its gradient (Lemma 10.4), a corrected
Williams-Daly-Zachary theorem (Theorem 10.5) with a complete proof in both directions, a
corrected perturbed utility theorem (Theorem 10.11), potentials and cyclic monotonicity (Theorem
A.10.1), substitution patterns (10.7), and approximation by mixed polynomial logit. The printed
sufficient conditions of Theorems 10.5 and 10.11 fail with three or more goods; counterexamples
are proved.

The library has **270 theorems** (397 declarations). It depends on Mathlib and on the projects
listed in `lakefile.toml`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [AttributeChoice](StrzaleckiDiscreteChoice/AttributeChoice.lean) | 19 | Choice with attributes, IARU, simple IARU, conditional and mother logit (Definitions 10.1-10.3) |
| [DemandConditions](StrzaleckiDiscreteChoice/DemandConditions.lean) | 18 | Conditions (i)-(v) of Theorem 10.5, full limit demand, the Jacobian, cyclic monotonicity |
| [MixedDifferences](StrzaleckiDiscreteChoice/MixedDifferences.lean) | 12 | Mixed differences and mixed partial derivatives, the fundamental theorem on a box |
| [PotentialFunctions](StrzaleckiDiscreteChoice/PotentialFunctions.lean) | 27 | Potentials of demand systems, positive semi-definite Jacobians, Theorem A.10.1 |
| [SurplusGradient](StrzaleckiDiscreteChoice/SurplusGradient.lean) | 20 | Lemma 10.4 (Williams-Daly-Zachary), footnote 8, share inversion |
| [DensityConstruction](StrzaleckiDiscreteChoice/DensityConstruction.lean) | 16 | The density of the shocks built from a demand system: sufficiency in Theorem 10.5 |
| [WDZTheorem](StrzaleckiDiscreteChoice/WDZTheorem.lean) | 18 | Necessity of the conditions and the corrected Theorem 10.5, with weak and with strict signs |
| [WDZCounterexamples](StrzaleckiDiscreteChoice/WDZCounterexamples.lean) | 19 | Counterexamples to both directions of the printed Theorem 10.5, logit, infinite moments |
| [PerturbedDemand](StrzaleckiDiscreteChoice/PerturbedDemand.lean) | 31 | Simple perturbed utility (Definition 10.10) and the corrected Theorem 10.11 |
| [PerturbedExamples](StrzaleckiDiscreteChoice/PerturbedExamples.lean) | 20 | A perturbed utility that violates (iv) and (v), the model of Allen and Rehbeck, menu variation |
| [Substitution](StrzaleckiDiscreteChoice/Substitution.lean) | 18 | Demand and prices, gross substitutes, elasticities, Proposition 10.7 and Appendix A.10.2 |
| [AttentionComplements](StrzaleckiDiscreteChoice/AttentionComplements.lean) | 8 | Example 10.9: costly attention creates complementarities |
| [RandomCoefficients](StrzaleckiDiscreteChoice/RandomCoefficients.lean) | 17 | Random coefficients, mixed logit with attributes, pure characteristics |
| [PolynomialLogit](StrzaleckiDiscreteChoice/PolynomialLogit.lean) | 16 | Definition 10.8, the approximation theorem of McFadden and Train, unbounded degrees |
| [Endogeneity](StrzaleckiDiscreteChoice/Endogeneity.lean) | 11 | Inversion of logit shares, the naive regression, instrumental variables (Section 10.7) |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
