# CEUncertainty

A Lean formalisation of Chapter 8 of Christopher P. Chambers and Federico Echenique, *Revealed
Preference Theory* (2016): expected utility rationalization of finite choice data over lotteries
and of market data with known probabilities; Epstein's test of probabilistic sophistication; the
theorem of Echenique and Saito on subjective expected utility; the complete class theorem of
Börgers; and act-dependent priors with maxmin preferences.

The library has **173 theorems** (243 declarations). It depends on Mathlib, `../01_Foundations`,
`../02_AbstractChoice` and `../03_RationalDemand`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ObjectiveData](CEUncertainty/ObjectiveData.lean) | 6 | Datasets of state-contingent consumption, expected utility rationalization, risk-neutral prices, balanced sequences, SAREU and SARSEU |
| [ExpectedLotteries](CEUncertainty/ExpectedLotteries.lean) | 13 | Expected utility preferences on lotteries, independence, Example 8.1, Theorem 8.2, compound lotteries, the Allais paradox |
| [ObjectiveFirstOrder](CEUncertainty/ObjectiveFirstOrder.lean) | 11 | First-order conditions for concave utility without differentiability; construction of the utility function |
| [ObjectiveSAREU](CEUncertainty/ObjectiveSAREU.lean) | 20 | Theorem 8.3, Remark 8.4, SAREU on cycles, the corrected construction of the multipliers |
| [ObjectiveClaims](CEUncertainty/ObjectiveClaims.lean) | 11 | Risk aversion, state prices from asset prices, the first-order calculation of p. 117 |
| [EpsteinTest](CEUncertainty/EpsteinTest.lean) | 16 | Stochastic dominance, probabilistic sophistication, Theorem 8.5, expected utility as a special case |
| [RationalCertificate](CEUncertainty/RationalCertificate.lean) | 3 | Integer certificates for systems with a rational matrix and real constants |
| [SubjectiveUtility](CEUncertainty/SubjectiveUtility.lean) | 11 | Theorem 8.6 with SARSEU for doubly balanced sequences, the printed axiom refuted, additive separability |
| [ActBasics](CEUncertainty/ActBasics.lean) | 17 | acts, constant acts, null states, monotonicity, subjective expected utility preferences |
| [CompleteClass](CEUncertainty/CompleteClass.lean) | 22 | Theorem 8.7 (Börgers) by a direct construction; same null states and same ranking of constant acts |
| [MonotoneContent](CEUncertainty/MonotoneContent.lean) | 9 | one observation against two; Proposition 8.8 on the set of all acts |
| [PriorDependent](CEUncertainty/PriorDependent.lean) | 18 | act-dependent priors, maxmin expected utility, uniform monotonicity, Proposition 8.9 |
| [PriorCertaintyInclusive](CEUncertainty/PriorCertaintyInclusive.lean) | 16 | certainty inclusive domains and Theorem 8.10 |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
