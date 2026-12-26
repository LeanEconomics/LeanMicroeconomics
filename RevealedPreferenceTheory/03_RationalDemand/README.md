# CERationalDemand

A Lean formalisation of Chapter 3 of Christopher P. Chambers and Federico Echenique, *Revealed
Preference Theory* (2016): consumption datasets and the axioms WARP, GARP and SARP; Afriat's
theorem by the theorem of the alternative and by an explicit recursion; strong, strictly concave
and smooth rationalization; general budget sets; partially observed prices and consumption; and
revealed preference graphs.

The library has **287 theorems** (426 declarations). It depends on Mathlib, `../01_Foundations`
and `../02_AbstractChoice`, and through the first on `../../Volume1/01_ChoicePreferenceUtility`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Definitions](CERationalDemand/Definitions.lean) | 0 | consumption spaces, datasets, the revealed preference pair, WARP, GARP and rationalization |
| [AfriatInequalities](CERationalDemand/AfriatInequalities.lean) | 17 | GARP and Afriat inequalities of a matrix over an ordered field; the constructive proof as a recursion |
| [AfriatAlternative](CERationalDemand/AfriatAlternative.lean) | 12 | the proof of Afriat's theorem by the Theorem of the Alternative, with the corrected choice of weights |
| [WeakRationalization](CERationalDemand/WeakRationalization.lean) | 47 | demand, choice function of a dataset, forms of GARP, Theorem 3.1, Remarks 3.2 and 3.3 |
| [TwoGoods](CERationalDemand/TwoGoods.lean) | 10 | Theorem 3.4: with two goods WARP is equivalent to GARP |
| [LongCycles](CERationalDemand/LongCycles.lean) | 11 | Remark 3.5: data with a cycle of length `k` and no shorter one, for three or more goods |
| [AfriatTheorem](CERationalDemand/AfriatTheorem.lean) | 25 | Afriat's theorem, Remarks 3.6 and 3.7, first-order conditions, cyclic monotonicity |
| [GeneralBudgets](CERationalDemand/GeneralBudgets.lean) | 16 | general budget sets and Theorem 3.8 (Forges-Minelli) |
| [StrongRationalization](CERationalDemand/StrongRationalization.lean) | 27 | strong rationalization, SARP, Theorem 3.9, Remark 3.10, Lemma 3.11 and the claims of pp. 47-48 |
| [StrongConcave](CERationalDemand/StrongConcave.lean) | 29 | Theorem 3.12: strict Afriat inequalities and strictly concave rationalization; footnote 5 |
| [SmoothMinimum](CERationalDemand/SmoothMinimum.lean) | 5 | smoothing a minimum of finitely many affine functions by averaging |
| [SmoothUtility](CERationalDemand/SmoothUtility.lean) | 17 | Theorem 3.13: smooth rationalization, counterexamples to the printed condition, Figure 3.4(a) |
| [StrongBudgetFunction](CERationalDemand/StrongBudgetFunction.lean) | 8 | a strictly concave function that separates a chosen bundle from its general budget |
| [StrongGeneralBudgets](CERationalDemand/StrongGeneralBudgets.lean) | 14 | general budget sets: Theorem 3.14, its counterexample, budget functions, quantity discounts |
| [PartialObservation](CERationalDemand/PartialObservation.lean) | 12 | Theorems 3.15 and 3.16: partially observed prices and consumption, observed wealth |
| [GraphRevealed](CERationalDemand/GraphRevealed.lean) | 12 | revealed preference graphs: Theorems 3.17 and 3.18 and the constructions of the book |
| [StrongReferences](CERationalDemand/StrongReferences.lean) | 8 | Samuelson's strong axiom; data on three goods without short cycles that violate GARP |
| [StrongInfinite](CERationalDemand/StrongInfinite.lean) | 11 | infinite data: quasiconcave rationalization (Reny), and data without a concave one |
| [StrongLinearized](CERationalDemand/StrongLinearized.lean) | 6 | concave rationalization with quasiconvex differentiable budget functions (Forges-Minelli) |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
