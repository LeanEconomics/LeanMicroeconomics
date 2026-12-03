# Dynamic Choice

This is the independent `Volume1/07_DynamicChoice` proof project in Kreps Foundations.
Its Lake package and Lean library are `DynamicChoice`, with namespace `Kreps.DynamicChoice`.

Chapter 7 is in progress. This checkpoint implements Proposition 7.1, Problem 7.3,
the literal menu examples and supporting menu-choice mathematics. The
[source map](docs/source-map.md) records the remaining work, including Problems 7.1,
7.2 and 7.4 and the [complete Appendix 6 inventory](docs/appendix6-source-map.md).

The library contains 65 theorems, including 27 attributed prerequisite theorems from
Chapter 1 and 38 new Chapter 7 theorems. Completion of a source item is stated separately
from checking the current library's proofs.

This checkpoint passed all 14 verifier regression tests, the full Lake build, fresh source
compilation and the transitive-axiom audit of all 115 named declarations.

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](DynamicChoice/Basic.lean) | 5 | Attributed Chapter 1 preference and choice definitions. |
| [Rationalization](DynamicChoice/Rationalization.lean) | 12 | Attributed Chapter 1 rationalization and utility-choice facts. |
| [FiniteUtility](DynamicChoice/FiniteUtility.lean) | 10 | Attributed finite utility representation from lower contour cardinalities. |
| [Menus](DynamicChoice/Menus.lean) | 9 | Nonempty finite menus, union maxima, Proposition 7.1 and costly restriction. |
| [ChangingTastes](DynamicChoice/ChangingTastes.lean) | 13 | Union selection, contraction, pair-revealed preference and complete Problem 7.3. |
| [MenuExamples](DynamicChoice/MenuExamples.lean) | 16 | Eight condensed and 48 contingent plans, three fish plans, and the literal changing-taste, self-control and flexibility examples. |

## Build and verification

From this chapter directory, using the pinned Lean toolchain, run

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```

The verifier freshly compiles all source and audits the transitive axioms of every
named declaration. Its generated [record](verification/verification.json) identifies
the source hashes and checked scope. See [source conventions](docs/corrections.md)
and [third-party notices](THIRD_PARTY_NOTICES.md) for attribution and interpretation.
