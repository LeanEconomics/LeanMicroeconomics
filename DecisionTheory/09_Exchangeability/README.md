# GilboaExchangeability

A Lean formalisation of Section 6.3.3 of Itzhak Gilboa, *Theory of Decision under Uncertainty*.
The source is the lecture-notes draft of 22 July 2008, not the edition published in 2009; page
numbers are those of the draft. The project contains de Finetti's representation theorem for
infinite sequences of 0-1 variables (a sequence is exchangeable if and only if it is a mixture
of independent tosses, with a unique mixing measure), the law of large numbers for such
sequences, the examples of the text, and a finite exchangeable sequence that is not a mixture.

The library has **101 theorems** (119 declarations). It depends on Mathlib; `lakefile.toml` also
lists `../../RevealedPreferenceTheory/01_Foundations`, which no module imports.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Exchangeable](GilboaExchangeability/Exchangeable.lean) | 8 | Exchangeable families and sequences; identical distribution; i.i.d. implies exchangeable; invariance of the law under re-indexing |
| [Mixtures](GilboaExchangeability/Mixtures.lean) | 11 | Mixtures of i.i.d. sequences with an arbitrary parameter space; finite-dimensional distributions; every mixture is exchangeable |
| [BernoulliMixtures](GilboaExchangeability/BernoulliMixtures.lean) | 10 | Mixtures of Bernoulli sequences; probabilities of finite patterns; the events "all ones" determine the law of a 0-1 sequence |
| [MixtureLimits](GilboaExchangeability/MixtureLimits.lean) | 10 | Law of large numbers for mixtures; the limit frequency; uniqueness of the mixing measure |
| [DeFinetti](GilboaExchangeability/DeFinetti.lean) | 15 | de Finetti's theorem for 0-1 variables: existence and uniqueness of the mixing measure, for random variables and for laws |
| [GivenParameter](GilboaExchangeability/GivenParameter.lean) | 18 | Independence given the parameter, conditional expectations, law of large numbers for exchangeable sequences, uniqueness of the parameter |
| [Correlation](GilboaExchangeability/Correlation.lean) | 11 | Covariance equals the variance of the parameter; independence if and only if the parameter is known |
| [Examples](GilboaExchangeability/Examples.lean) | 12 | The tables for `p` equal to 1/3 or 2/3 and for `p` equal to 0 or 1; exchangeable but not independent |
| [FiniteExchangeability](GilboaExchangeability/FiniteExchangeability.lean) | 6 | Two draws without replacement: exchangeable, but not a mixture and not part of an infinite exchangeable sequence |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
