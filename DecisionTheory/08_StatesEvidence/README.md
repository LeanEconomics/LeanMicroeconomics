# GilboaStatesEvidence

A Lean formalisation of Chapters 4, 5, 6 (without Section 6.3.3) and 12 of Itzhak Gilboa,
*Theory of Decision under Uncertainty*. The source is the lecture-notes draft of 22 July 2008,
not the edition published in 2009; page numbers are those of the draft. These chapters are
mostly discussion; the project states and proves their claims with mathematical content: the
principle of indifference and changes of variable, coin-tossing measures on the unit interval,
Kolmogorov complexity and its dependence on the language, the gambler's fallacy, confidence
intervals, Newcomb's problem, Hempel's ravens and the Monty Hall game.

The library has **323 theorems** (438 declarations). It depends on Mathlib; `lakefile.toml` also
lists `../../Volume1/01_ChoicePreferenceUtility` and `../../Volume1/05_ChoiceUnderUncertainty`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [FinitePrior](GilboaStatesEvidence/FinitePrior.lean) | 10 | Probabilities on finite state spaces, conditional probability, zero priors stay zero |
| [Indifference](GilboaStatesEvidence/Indifference.lean) | 13 | The Principle of Indifference, partitions and any rational probability, symmetry |
| [ChangeOfVariable](GilboaStatesEvidence/ChangeOfVariable.lean) | 11 | At most one power of a variable is uniform; Bertrand's chord |
| [BinarySequences](GilboaStatesEvidence/BinarySequences.lean) | 30 | Sequences of bits and points of the unit interval, limit frequencies, `A_0` and `A_1` |
| [CoinMeasures](GilboaStatesEvidence/CoinMeasures.lean) | 28 | Coin-tossing measures, Lebesgue measure for `p = 1/2`, mutual singularity |
| [SmoothBeliefs](GilboaStatesEvidence/SmoothBeliefs.lean) | 14 | Poincare's roulette wheel and the rotations of a coin |
| [RelativeFrequencies](GilboaStatesEvidence/RelativeFrequencies.lean) | 13 | Laws of large numbers, estimation of probabilities, reference classes |
| [ComplexityLanguages](GilboaStatesEvidence/ComplexityLanguages.lean) | 12 | Description languages, complexity, random strings, compilers |
| [UniversalLanguage](GilboaStatesEvidence/UniversalLanguage.lean) | 26 | Universal languages, invariance, any order of theories, uncomputability |
| [Patterns](GilboaStatesEvidence/Patterns.lean) | 9 | Finite automata, the sequences of pp. 37-38 and their short programs |
| [GrueBleen](GilboaStatesEvidence/GrueBleen.lean) | 15 | Goodman's paradox, formulas (1)-(6), dependence on names, footnote 19 |
| [Simplicity](GilboaStatesEvidence/Simplicity.lean) | 9 | Why prefer simple theories: weak dominance and over-fitting |
| [SubjectiveProbability](GilboaStatesEvidence/SubjectiveProbability.lean) | 13 | Linda the bank teller and Pascal's wager |
| [BayesianCoin](GilboaStatesEvidence/BayesianCoin.lean) | 16 | The joint law of parameter and observations, posteriors, beta conjugacy |
| [GamblersFallacy](GilboaStatesEvidence/GamblersFallacy.lean) | 18 | Conditional independence, learning from a run, dilution of mistakes |
| [ConfidenceIntervals](GilboaStatesEvidence/ConfidenceIntervals.lean) | 15 | Confidence is not probability, the `t` and `F` statistics |
| [UniformInterval](GilboaStatesEvidence/UniformInterval.lean) | 20 | DeGroot's interval of confidence 50% that sometimes covers for sure |
| [HypothesisTests](GilboaStatesEvidence/HypothesisTests.lean) | 5 | Tests that reject neither hypothesis, closed minds, beliefs and declarations |
| [Newcomb](GilboaStatesEvidence/Newcomb.lean) | 15 | Newcomb's paradox, states as functions from acts to outcomes |
| [Hempel](GilboaStatesEvidence/Hempel.lean) | 18 | Hempel's ravens, confirmation, Good's variation, failure of Hempel's axiom |
| [MontyHall](GilboaStatesEvidence/MontyHall.lean) | 13 | The three doors for every rule of the moderator, many doors, the game of footnote 92 |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
