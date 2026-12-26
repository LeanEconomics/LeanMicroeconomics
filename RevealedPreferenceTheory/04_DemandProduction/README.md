# CEDemandProduction

A Lean formalisation of Chapters 4, 5 and 6 of Christopher P. Chambers and Federico Echenique,
*Revealed Preference Theory* (2016): discrete goods and supermodular utility; homothetic,
separable and quasilinear rationalization; gross complements and gross substitutes; Afriat's and
Varian's efficiency indices, the money pump index and Bronars' power index; the Engel curve
correction; and cost minimization, profit maximization and partially observed production data.

The library has **309 theorems** (490 declarations). It depends on Mathlib, `../01_Foundations`,
`../03_RationalDemand` and the Topkis project on supermodular functions in
`../../Supermodularity`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [DiscreteRationalization](CEDemandProduction/DiscreteRationalization.lean) | 22 | Theorem 4.1: discrete data, SARP, supermodular and submodular strong rationalizations |
| [HomotheticAxiom](CEDemandProduction/HomotheticAxiom.lean) | 11 | homothetic preferences, HARP, the homothetic revealed preference pair, potentials |
| [HomotheticRationalization](CEDemandProduction/HomotheticRationalization.lean) | 14 | Theorem 4.2, its utility function, Remark 4.3 corrected, Figure 4.2 |
| [QuasilinearRationalization](CEDemandProduction/QuasilinearRationalization.lean) | 12 | Theorem 4.6, the utility of its proof, the quasilinear budget problem, Remark 4.7 |
| [AdditiveSeparability](CEDemandProduction/AdditiveSeparability.lean) | 7 | Proposition 4.5 and the testable content of one observation |
| [SeparablePreferences](CEDemandProduction/SeparablePreferences.lean) | 5 | separable preferences and utilities, the consumer's subproblem |
| [SeparableRationalization](CEDemandProduction/SeparableRationalization.lean) | 11 | Theorem 4.4 corrected, with a complete proof |
| [SeparableExamples](CEDemandProduction/SeparableExamples.lean) | 5 | Theorem 4.4 as printed is false; separable data without a concave separable utility |
| [GrossRational](CEDemandProduction/GrossRational.lean) | 14 | Rational demand functions at income one, homogeneity, two goods: weak axiom gives rationality |
| [GrossComplements](CEDemandProduction/GrossComplements.lean) | 19 | Gross complements, Figure 4.3, Theorem 4.8 with proof, extension of data to demand functions |
| [GrossSubstitutes](CEDemandProduction/GrossSubstitutes.lean) | 16 | Gross substitutes, Figure 4.4, Theorem 4.9 with proof, smooth monotone interpolation |
| [PowerNested](CEDemandProduction/PowerNested.lean) | 7 | Nested budgets and GARP |
| [EfficiencyIndex](CEDemandProduction/EfficiencyIndex.lean) | 30 | Afriat's and Varian's efficiency indices, Figures 5.1 and 5.2 |
| [EfficiencyDeletion](CEDemandProduction/EfficiencyDeletion.lean) | 5 | The Houtman-Maks measure |
| [MoneyPump](CEDemandProduction/MoneyPump.lean) | 14 | The money pump index, violations as cyclic sequences |
| [PowerIndex](CEDemandProduction/PowerIndex.lean) | 14 | Bronars' index, uniform choice on budget lines |
| [EngelCorrection](CEDemandProduction/EngelCorrection.lean) | 13 | Engel curve correction, Proposition 5.1 |
| [CostMinimization](CEDemandProduction/CostMinimization.lean) | 14 | Input-output datasets, cost rationalization, Theorem 6.1, link with GARP, weakly monotonic production functions |
| [CostConcave](CEDemandProduction/CostConcave.lean) | 14 | The one-input example, Theorems 6.2 and 6.3 (concave and nonnegative concave production functions) |
| [ProductionSets](CEDemandProduction/ProductionSets.lean) | 25 | Production datasets, Theorems 6.4, 6.6 and 6.7, Corollary 6.5, lower and upper production sets, Remark 6.8 |
| [ProfitMeasures](CEDemandProduction/ProfitMeasures.lean) | 13 | Nonlinear pricing (Theorem 6.9), envy-freeness, convexity of profit, measures of violation (§6.2.2) |
| [PartialProduction](CEDemandProduction/PartialProduction.lean) | 14 | Unobserved factors: Theorem 6.10, Corollaries 6.11 and 6.12, the Birkhoff-von Neumann step |
| [PartialProductionInfinite](CEDemandProduction/PartialProductionInfinite.lean) | 10 | Remark 6.8 for Theorem 6.10 and Corollary 6.11: countable and uncountable datasets |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
