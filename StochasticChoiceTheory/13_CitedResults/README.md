# StrzaleckiCitedResults

A Lean formalisation of Section 5.3 of Tomasz Strzalecki, *Stochastic Choice Theory* (2025):
stochastic choice over Anscombe-Aumann acts. It contains a complete proof of a precise version
of Lu's theorem (Theorem 5.18) with uniqueness of the distribution of posteriors; the convention
on ties is ours, not the one of Lu's paper. It also contains Bayes consistency (Proposition
5.21) and the comparison of information (Theorem 5.23, with the order corrected). The source map
ends with a list of the results of the book that are cited from papers and remain open.

The library has **232 theorems** (348 declarations). It depends on Mathlib and on the projects
listed in `lakefile.toml`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Acts](StrzaleckiCitedResults/Acts.lean) | 24 | Anscombe-Aumann acts, Axioms 5.11-5.13, Theorem 5.14 with uniqueness |
| [ActChoice](StrzaleckiCitedResults/ActChoice.lean) | 25 | Stochastic choice over acts: the axioms, Axioms 5.16 and 5.17, Definition 5.15 as printed and modulo ties |
| [StateDependentUtility](StrzaleckiCitedResults/StateDependentUtility.lean) | 27 | The axioms of Gul and Pesendorfer give a random state-dependent linear utility |
| [LexicographicTies](StrzaleckiCitedResults/LexicographicTies.lean) | 26 | Lexicographic choice over acts; existence of tie-breakers |
| [TieBreakerRepresentation](StrzaleckiCitedResults/TieBreakerRepresentation.lean) | 23 | Representations with a tie-breaker; necessity of the axioms in Theorem 5.18 |
| [BeliefUniqueness](StrzaleckiCitedResults/BeliefUniqueness.lean) | 15 | Uniqueness of the distribution over posteriors and of the utility in Theorem 5.18 |
| [LuSufficiency](StrzaleckiCitedResults/LuSufficiency.lean) | 12 | Sufficiency of the axioms in Theorem 5.18 |
| [PrintedRepresentation](StrzaleckiCitedResults/PrintedRepresentation.lean) | 15 | Definition 5.15 as printed: ties, three prizes, two prizes, Axiom 4.16 |
| [LuTheorem](StrzaleckiCitedResults/LuTheorem.lean) | 13 | Theorem 5.18 as printed and with our convention on ties; Axioms 5.16 and 5.17 are needed |
| [BayesConsistency](StrzaleckiCitedResults/BayesConsistency.lean) | 12 | Axiom 5.19, Condition 5.20, Proposition 5.21 and its converse |
| [TestFunctions](StrzaleckiCitedResults/TestFunctions.lean) | 17 | Test functions, "more random" and "more informative" |
| [ComparativeStatics](StrzaleckiCitedResults/ComparativeStatics.lean) | 11 | Theorem 5.23 corrected; the printed order is reversed |
| [LearningExamples](StrzaleckiCitedResults/LearningExamples.lean) | 12 | Normal-Normal comparative statics, Examples 5.22 and 5.24 |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
