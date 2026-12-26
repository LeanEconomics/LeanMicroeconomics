# CEFoundations

A Lean formalisation of Chapter 1 of Christopher P. Chambers and Federico Echenique, *Revealed
Preference Theory* (2016): binary relations and their extensions; acyclic order pairs; utility
representation; theorems of the alternative over ordered fields, with integer certificates for
rational data; and cyclically monotone correspondences and supergradients.

The library has **169 theorems** (230 declarations). It depends on Mathlib and
`../../Volume1/01_ChoicePreferenceUtility`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Relations](CEFoundations/Relations.lean) | 32 | vocabulary for binary relations, preference relations, Zorn's lemma, the orders on Euclidean space |
| [OrderPairs](CEFoundations/OrderPairs.lean) | 40 | order pairs, acyclicity, Observation 1.2, Lemma 1.3, Theorems 1.4 and 1.5, Corollary 1.6, Lemmas 1.7 and 1.8 |
| [UtilityRepresentation](CEFoundations/UtilityRepresentation.lean) | 22 | Theorem 1.1, properties of preferences on subsets of Euclidean space and of their utilities |
| [LinearAlternative](CEFoundations/LinearAlternative.lean) | 22 | theorems of the alternative over any ordered field: Farkas, Motzkin, Lemmas 1.12 and 1.14, Gordan, Stiemke |
| [IntegerAlternative](CEFoundations/IntegerAlternative.lean) | 12 | rational data with integer certificates, Lemma 1.13, equivalence of real and rational solvability |
| [CyclicMonotonicity](CEFoundations/CyclicMonotonicity.lean) | 21 | Theorem 1.9, Corollary 1.10, monotone correspondences, permutations, extended-real version |
| [CyclicOrder](CEFoundations/CyclicOrder.lean) | 8 | cyclic monotonicity of order n and Asplund's rotation example |
| [Supergradients](CEFoundations/Supergradients.lean) | 12 | Proposition 1.11, superdifferentials, supergradients of monotone functions |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
