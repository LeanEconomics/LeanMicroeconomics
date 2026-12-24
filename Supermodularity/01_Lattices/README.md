# TopkisLattices

A Lean formalisation of Sections 2.2-2.5 of Donald M. Topkis, *Supermodularity and
Complementarity* (1998): lattices and sublattices; the representation of sublattices of a
product by constraints on pairs of coordinates; sublattice-generating functions; increasable
covers; completeness, compactness and the interval topology; the induced set order and
increasing correspondences; and the fixed-point theorems of Zhou and Tarski, with Davis's
converse and comparative statics.

The library has **286 theorems** (336 declarations). It depends on Mathlib only.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basics](TopkisLattices/Basics.lean) | 3 | induced set order, weak order, increasing correspondences, sections, subcomplete sublattices |
| [Orders](TopkisLattices/Orders.lean) | 21 | Section 2.2.1: duals, covers, chains, Examples 2.2.1-2.2.2, maximal elements, increasing functions and sets |
| [Sublattices](TopkisLattices/Sublattices.lean) | 40 | Section 2.2.1: Examples 2.2.3-2.2.6, Lemmas 2.2.1-2.2.3, closures, closed intervals, projections |
| [SublatticeStructure](TopkisLattices/SublatticeStructure.lean) | 32 | Section 2.2.2: bivariate and bimonotone sets, bimonotone hulls, Lemmas 2.2.4-2.2.5, Theorem 2.2.1 |
| [GeneratingFunctions](TopkisLattices/GeneratingFunctions.lean) | 29 | Level sets, generalized indicators, sublattice-generating functions, Lemma 2.2.6, Theorem 2.2.2 |
| [InequalitySystems](TopkisLattices/InequalitySystems.lean) | 13 | Separable functions, Lemma 2.2.7, Example 2.2.7 |
| [IncreasableCovers](TopkisLattices/IncreasableCovers.lean) | 19 | Increasable sets of indices and covers, their examples, Theorem 2.2.3 |
| [Completeness](TopkisLattices/Completeness.lean) | 27 | complete lattices, subcomplete sublattices, closed intervals, the example `[0,1) ∪ {2}` (p. 29) |
| [IntervalTopology](TopkisLattices/IntervalTopology.lean) | 28 | Theorem 2.3.1, Corollaries 2.3.1-2.3.2, the interval topology, theorems of Frink, Birkhoff and Topkis (1977) (pp. 29-31) |
| [InducedOrder](TopkisLattices/InducedOrder.lean) | 48 | the induced set order, increasing correspondences and selections, the weak order: all of Section 2.4 |
| [FixedPoints](TopkisLattices/FixedPoints.lean) | 22 | Theorems 2.5.1 (Zhou) and 2.5.2, Corollaries 2.5.1 (Tarski) and 2.5.2, Example 2.5.1 |
| [DavisConverse](TopkisLattices/DavisConverse.lean) | 4 | Davis's converse of Tarski's theorem (p. 39) |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
