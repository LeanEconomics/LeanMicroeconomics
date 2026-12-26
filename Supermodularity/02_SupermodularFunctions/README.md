# TopkisSupermodularFunctions

A Lean formalisation of Sections 2.6-2.7 of Donald M. Topkis, *Supermodularity and
Complementarity* (1998): supermodular functions and increasing differences, their algebra and
derivative tests; set functions and cost functions; quasisupermodular and log-supermodular
functions; sublattices of maximizers and the converses; preservation of supermodularity under
maximization; and supermodular extensions.

The library has **381 theorems** (430 declarations). It depends on Mathlib and on
`../01_Lattices`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Definitions](TopkisSupermodularFunctions/Definitions.lean) | 1 | supermodular, strictly supermodular and submodular functions, increasing differences, quasisupermodular functions, single crossing, sets of maximizers |
| [Algebra](TopkisSupermodularFunctions/Algebra.lean) | 75 | Basic forms of the definitions, Example 2.6.2(a), Lemma 2.6.1, Corollary 2.6.2, closed convex cones |
| [IncreasingDifferences](TopkisSupermodularFunctions/IncreasingDifferences.lean) | 49 | Theorems 2.6.1, 2.6.2 and 2.6.4, Corollary 2.6.1, Example 2.6.1, additional utility |
| [SublatticeCharacterization](TopkisSupermodularFunctions/SublatticeCharacterization.lean) | 10 | Theorem 2.6.3 and its relation to increasable covers |
| [DerivativeCriteria](TopkisSupermodularFunctions/DerivativeCriteria.lean) | 20 | Increasing differences and supermodularity by first and second partial derivatives |
| [ConvexComposition](TopkisSupermodularFunctions/ConvexComposition.lean) | 26 | Lemma 2.6.2, sign conditions, additive functions, Example 2.6.4 |
| [GeneralizedComposition](TopkisSupermodularFunctions/GeneralizedComposition.lean) | 13 | Lemma 2.6.4, convex compositions, Corollary 2.6.3 |
| [SetFunctions](TopkisSupermodularFunctions/SetFunctions.lean) | 13 | Supermodular set functions: Example 2.6.2(b), (f) for sets and (i), complementary activities |
| [SupermodularExamples](TopkisSupermodularFunctions/SupermodularExamples.lean) | 19 | Example 2.6.2(c)-(h), Examples 2.6.3 and 2.6.5 |
| [CostFunctions](TopkisSupermodularFunctions/CostFunctions.lean) | 25 | Cost complementarity, economies of scope, natural monopoly, Lemma 2.6.3 |
| [OrdinalGeneralizations](TopkisSupermodularFunctions/OrdinalGeneralizations.lean) | 28 | Quasisupermodularity and single crossing: Lemma 2.6.5, Examples 2.6.6-2.6.10, Theorems 2.6.5 and 2.6.6 |
| [LogSupermodular](TopkisSupermodularFunctions/LogSupermodular.lean) | 22 | Log-supermodularity, multiplicative separability, Lemma 2.6.6, Example 2.6.11 |
| [Maximizers](TopkisSupermodularFunctions/Maximizers.lean) | 15 | Section 2.7.1: Theorems 2.7.1, 2.7.2 and 2.7.5, Corollary 2.7.1, the analogues for concave functions |
| [MaximizerConverses](TopkisSupermodularFunctions/MaximizerConverses.lean) | 12 | Theorems 2.7.3 and 2.7.4: supermodularity from sublattices of maximizers of perturbed functions |
| [Preservation](TopkisSupermodularFunctions/Preservation.lean) | 20 | Theorems 2.7.6 and 2.7.7: supermodularity under maximization, dual, attained and finite versions |
| [ComplementaryProducts](TopkisSupermodularFunctions/ComplementaryProducts.lean) | 14 | Examples 2.7.1-2.7.3 and Corollaries 2.7.2-2.7.4: complementary products after optimization |
| [Extensions](TopkisSupermodularFunctions/Extensions.lean) | 19 | Theorems 2.7.8 and 2.7.9, Example 2.7.4: supermodular extensions and sublattices as sets of maximizers |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
