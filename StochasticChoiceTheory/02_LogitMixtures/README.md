# StrzaleckiLogitMixtures

A Lean formalisation of the first part of Chapter 3 of Tomasz Strzalecki, *Stochastic Choice
Theory* (2025): logit and its axioms; the surplus with Gumbel shocks; the axiom of Gul, Natenzon
and Pesendorfer; independent shocks and the blue bus example; mixed logit and its closure;
nested logit as a random utility model, through positive stable distributions; generalised
extreme value models; and logit as a perturbed utility with entropy cost.

The library has **228 theorems** (306 declarations). It depends on Mathlib,
`../01_RandomUtility` and `../../RevealedPreferenceTheory/05_StochasticChoice`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [LuceLogit](StrzaleckiLogitMixtures/LuceLogit.lean) | 29 | Logit and Luce: Theorems 3.1 and 3.5, footnote 2, uniqueness, the noise parameter |
| [GumbelSurplus](StrzaleckiLogitMixtures/GumbelSurplus.lean) | 12 | The log-sum formula for the social surplus (Proposition 3.6, corrected), welfare and the number of goods |
| [OrdinalIIA](StrzaleckiLogitMixtures/OrdinalIIA.lean) | 39 | The axiom of Gul, Natenzon and Pesendorfer and Theorem 3.8 with our richness condition |
| [IndependentARU](StrzaleckiLogitMixtures/IndependentARU.lean) | 32 | I.i.d. additive random utility: (3.3), Interchangeability, the bus examples 3.11 and 3.13 |
| [MixedLogit](StrzaleckiLogitMixtures/MixedLogit.lean) | 28 | Mixed logit is random utility and dense in it (Proposition 3.15), mixture models, the buses |
| [StableLaw](StrzaleckiLogitMixtures/StableLaw.lean) | 15 | Existence of positive stable distributions (tool for nested logit) |
| [ExtremeValue](StrzaleckiLogitMixtures/ExtremeValue.lean) | 12 | Generalised extreme values: consumer surplus and choice probabilities (Appendix A.3.1) |
| [NestedLogit](StrzaleckiLogitMixtures/NestedLogit.lean) | 24 | Nested logit: formulas, surplus, construction of the shocks, random utility for `lam₂ ≤ lam₁` |
| [NestedConsistency](StrzaleckiLogitMixtures/NestedConsistency.lean) | 13 | Footnote 5, correlation of the shocks, nested logit and the buses |
| [NestedGEV](StrzaleckiLogitMixtures/NestedGEV.lean) | 15 | The function `H` of nested logit: homogeneity, signs of the mixed partial derivatives |
| [EntropyCost](StrzaleckiLogitMixtures/EntropyCost.lean) | 9 | Logit is perturbed utility with the entropy cost (Proposition 3.36) |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
