# StrzaleckiStochasticRisk

A Lean formalisation of Chapter 4 of Tomasz Strzalecki, *Stochastic Choice Theory* (2025):
expected utility, risk aversion and stochastic dominance; the theorem of Gul and Pesendorfer on
random expected utility, with uniqueness, and its finitely additive and tie-breaking versions;
additive and Luce expected utility; the comparison of the models in Table 4.1; comparative
statics in risk aversion; and the representation of deliberate randomization by Rational Mixing.

The library has **388 theorems** (505 declarations). It depends on Mathlib and the local
projects listed in `lakefile.toml`, among them `../01_RandomUtility` and
`../../RevealedPreferenceTheory/05_StochasticChoice`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Lotteries](StrzaleckiStochasticRisk/Lotteries.lean) | 30 | simple lotteries, mixtures, expected utility, menus of mixtures, dominance orders |
| [ExpectedUtilityTheory](StrzaleckiStochasticRisk/ExpectedUtilityTheory.lean) | 18 | axioms of von Neumann and Morgenstern, Theorem 4.5 and its uniqueness part |
| [RiskAversion](StrzaleckiStochasticRisk/RiskAversion.lean) | 11 | Definitions 4.6-4.9, Propositions 4.8 and 4.10 |
| [StochasticDominance](StrzaleckiStochasticRisk/StochasticDominance.lean) | 23 | first-order, concave and second-order dominance and distribution functions (p. 50) |
| [CaraCrra](StrzaleckiStochasticRisk/CaraCrra.lean) | 17 | CARA and CRRA utilities: invariance and comparative risk aversion (p. 51) |
| [RandomExpectedUtility](StrzaleckiStochasticRisk/RandomExpectedUtility.lean) | 20 | Definition 4.12, Linearity and Extremeness, the events `N(p, A)` |
| [FiniteLotteries](StrzaleckiStochasticRisk/FiniteLotteries.lean) | 26 | finitely many prizes: link to probability vectors, Axiom 4.16, existence of REU |
| [GulPesendorfer](StrzaleckiStochasticRisk/GulPesendorfer.lean) | 18 | Theorem 4.17: characterization and uniqueness of random expected utility |
| [FinitelyAdditive](StrzaleckiStochasticRisk/FinitelyAdditive.lean) | 12 | finitely additive REU, Theorem 4.19 (i), failure of countable additivity |
| [TieBreakers](StrzaleckiStochasticRisk/TieBreakers.lean) | 19 | REU with a tie-breaker, Theorem 4.19 (ii) |
| [ImproperUtility](StrzaleckiStochasticRisk/ImproperUtility.lean) | 7 | uniform tie-breaking (footnote 7), countably additive tie-breakers, separating menus |
| [ShockGap](StrzaleckiStochasticRisk/ShockGap.lean) | 16 | the distribution of the difference of two independent shocks |
| [AdditiveExpectedUtility](StrzaleckiStochasticRisk/AdditiveExpectedUtility.lean) | 18 | Definition 4.13, stochastic preference, Axioms 4.20 and 4.21, transitivity, Positivity |
| [LuceExpectedUtility](StrzaleckiStochasticRisk/LuceExpectedUtility.lean) | 7 | Definition 4.22 and Proposition 4.23 |
| [PreferenceReversals](StrzaleckiStochasticRisk/PreferenceReversals.lean) | 7 | Table 4.1, row 1: realized preferences of an i.i.d. AREU violate Independence and dominance |
| [ComparisonTable](StrzaleckiStochasticRisk/ComparisonTable.lean) | 12 | Table 4.1, rows 2 to 5 |
| [ExponentialSums](StrzaleckiStochasticRisk/ExponentialSums.lean) | 8 | monotonicity and zeros of exponential sums |
| [ParameterDifference](StrzaleckiStochasticRisk/ParameterDifference.lean) | 11 | the CARA and CRRA value of a spread as a function of risk aversion |
| [RiskAversionStatics](StrzaleckiStochasticRisk/RiskAversionStatics.lean) | 23 | random parameter and i.i.d. shocks: dominance and comparative statics in risk aversion (pp. 58-59) |
| [CommonRatio](StrzaleckiStochasticRisk/CommonRatio.lean) | 12 | the common ratio paradox, Examples 4.11 and 4.24 |
| [SimpleRandomization](StrzaleckiStochasticRisk/SimpleRandomization.lean) | 6 | deliberate randomization between two lotteries (p. 59) |
| [BorelLotteries](StrzaleckiStochasticRisk/BorelLotteries.lean) | 25 | Borel lotteries on a compact interval, first-order stochastic dominance, mixtures, the convex hull of a menu |
| [BorelDominance](StrzaleckiStochasticRisk/BorelDominance.lean) | 7 | Dominance by distribution functions, strict dominance and the mean, the convex hull in the space of signed measures |
| [RationalMixing](StrzaleckiStochasticRisk/RationalMixing.lean) | 9 | Average choice, Machina representations, Axiom 4.25, revealed preference and the exclusion of cycles of every length |
| [MachinaRepresentation](StrzaleckiStochasticRisk/MachinaRepresentation.lean) | 7 | Proposition 4.26; why monotonicity has to be strict |
| [DeliberateRandomization](StrzaleckiStochasticRisk/DeliberateRandomization.lean) | 19 | The mental coin for two lotteries, existence for continuous utilities, violation of Regularity |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
