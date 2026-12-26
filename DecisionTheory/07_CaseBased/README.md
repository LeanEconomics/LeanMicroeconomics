# GilboaCaseBased

A Lean formalisation of Chapters 19 and 20 of Itzhak Gilboa, *Theory of Decision under
Uncertainty*. The source is the lecture-notes draft of 22 July 2008, not the edition published
in 2009; page and theorem numbers are those of the draft. The project contains Theorem 10
(Gilboa and Schmeidler: rankings of alternatives given databases of observations) and Theorem 11
(Billot, Gilboa, Samet and Schmeidler: probabilities as similarity-weighted averages), both with
uniqueness and for sets of observations of any size, and the statistical techniques that the
book relates to them.

The library has **157 theorems** (240 declarations). It depends on Mathlib and on
`../../Volume1/01_ChoicePreferenceUtility`; `lakefile.toml` also lists
`../../RevealedPreferenceTheory/01_Foundations`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Databases](GilboaCaseBased/Databases.lean) | 20 | databases as counter vectors, rankings, axioms A1 to A4, diversified matrices, representation (27), A1 to A3 from (27) |
| [RealWeights](GilboaCaseBased/RealWeights.lean) | 9 | databases with real weights, approximation by databases, a theorem of the alternative over an infinite set of observations |
| [Diversity](GilboaCaseBased/Diversity.lean) | 10 | A4 as a condition on lists of at most four alternatives; A4 if and only if the matrix is diversified |
| [PairRepresentation](GilboaCaseBased/PairRepresentation.lean) | 12 | one pair of alternatives: a representing function on observations and its uniqueness |
| [TheoremTen](GilboaCaseBased/TheoremTen.lean) | 9 | Theorem 10 and its uniqueness part, for arbitrary sets of alternatives and observations |
| [DiversityNeeded](GilboaCaseBased/DiversityNeeded.lean) | 8 | rankings of four alternatives that satisfy A1 to A3 and have no representation (27) |
| [Techniques](GilboaCaseBased/Techniques.lean) | 14 | Examples A, C and D: empirical frequency, kernel classification, maximum likelihood; zero densities |
| [KernelEstimation](GilboaCaseBased/KernelEstimation.lean) | 12 | Example B, Gaussian kernels, a kernel that ignores the data, the mean of a normal distribution |
| [CaseReasoning](GilboaCaseBased/CaseReasoning.lean) | 7 | the physician's similarity function; trends and learned similarity violate Combination |
| [WeightedAverages](GilboaCaseBased/WeightedAverages.lean) | 13 | additive weights from betweenness on a commutative semigroup, existence and uniqueness |
| [TheoremEleven](GilboaCaseBased/TheoremEleven.lean) | 17 | Theorem 11 and its uniqueness part; measurable state spaces; databases with many cases |
| [ConcatenationAxiom](GilboaCaseBased/ConcatenationAxiom.lean) | 10 | the behavioural form of Concatenation, two states are not enough, time stamps, instance of Theorem 11 |
| [SimilarityFrequencies](GilboaCaseBased/SimilarityFrequencies.lean) | 11 | formula (28) and its extreme cases, from (∗) to (28), segments to segments, perspective |
| [EmpiricalSimilarity](GilboaCaseBased/EmpiricalSimilarity.lean) | 5 | empirical similarity: no minimiser in general, a minimiser on compact sets; learning violates Concatenation |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
