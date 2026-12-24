# KrishnaInterdependentMechanisms

A Lean formalisation of Chapter 10 of Vijay Krishna, *Auction Theory* (2nd edition, 2010): the
revelation principle and efficient mechanisms with interdependent values, the generalised
Vickrey-Clarke-Groves mechanism, full extraction of the surplus when signals are correlated
(Crémer and McLean), and the problems of the chapter.

The library has **173 theorems** (262 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations`, `KrishnaPrivateValues`, `KrishnaMechanismDesign`,
`KrishnaInterdependentValues` and `KrishnaEnglishEfficiency`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [SellingMechanisms](KrishnaInterdependentMechanisms/SellingMechanisms.lean) | 12 | Mechanisms with interdependent values, efficient rules, ex post equilibrium, the revelation principle for Bayesian-Nash and ex post equilibria |
| [NoEfficientMechanism](KrishnaInterdependentMechanisms/NoEfficientMechanism.lean) | 13 | Example 10.1: no efficient mechanism, for ex post and for Bayesian-Nash equilibria; the exception with correlated signals |
| [ThresholdPrices](KrishnaInterdependentMechanisms/ThresholdPrices.lean) | 9 | Mechanisms in which the winner pays his value at the smallest winning signal: truth-telling is an ex post equilibrium; equal division (10.2) |
| [GeneralizedVCG](KrishnaInterdependentMechanisms/GeneralizedVCG.lean) | 23 | The generalized VCG mechanism (10.2)-(10.3), Proposition 10.1, the price, the second-highest value as a price, anonymity |
| [CrossingNecessity](KrishnaInterdependentMechanisms/CrossingNecessity.lean) | 6 | (10.1), monotonicity, the weak crossing condition that efficiency implies, and three counterexamples to the necessity of single crossing |
| [SecondPriceAndEnglish](KrishnaInterdependentMechanisms/SecondPriceAndEnglish.lean) | 5 | Private values: the second-price auction. Two buyers: the English auction equilibrium of Proposition 9.1 |
| [DiscreteValuations](KrishnaInterdependentMechanisms/DiscreteValuations.lean) | 13 | Discrete signals and (10.4): truth-telling with priority among tied buyers, or under strict crossing; failure with equal division |
| [BeliefMatrices](KrishnaInterdependentMechanisms/BeliefMatrices.lean) | 24 | Joint distributions of discrete signals, the matrices of beliefs, interim payoffs, revenue, the upper bound on revenue |
| [FullExtraction](KrishnaInterdependentMechanisms/FullExtraction.lean) | 10 | The Crémer-McLean payments, Proposition 10.2, optimality, private values |
| [CorrelationLimits](KrishnaInterdependentMechanisms/CorrelationLimits.lean) | 17 | Information rents, independent signals, two signals, and correlated signals with which extraction fails |
| [ConvexIndependence](KrishnaInterdependentMechanisms/ConvexIndependence.lean) | 4 | Full extraction in Bayesian-Nash equilibrium when no belief is an average of the others (Crémer and McLean 1988) |
| [TwoValueEnvironment](KrishnaInterdependentMechanisms/TwoValueEnvironment.lean) | 22 | The environment of the problems, Problem 10.1, the unique extracting payments |
| [TwoValueExtraction](KrishnaInterdependentMechanisms/TwoValueExtraction.lean) | 6 | Problems 10.3 and 10.4; payments that grow without bound as values become independent |
| [TwoValueLottery](KrishnaInterdependentMechanisms/TwoValueLottery.lean) | 9 | Problem 10.2 with all equilibria in pure and mixed strategies |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
