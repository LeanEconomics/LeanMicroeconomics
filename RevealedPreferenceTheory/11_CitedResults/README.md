# CECitedResults

A Lean formalisation of results that Christopher P. Chambers and Federico Echenique, *Revealed
Preference Theory* (2016), cite without proof. The proofs are our own: demand functions that
satisfy the weak axiom, or have no revealed preference cycles up to a given length, and are not
rational (after Gale and Shafer); Theorem 4.4 with only the utility function concave; compact
sets of prices as equilibrium price sets (Mas-Colell); and the equivalence of Brouwer's theorem
with the existence of equilibrium (Uzawa).

The library has **116 theorems** (170 declarations). It depends on Mathlib, `../01_Foundations`,
`../03_RationalDemand`, `../04_DemandProduction` and `../07_GeneralEquilibrium`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [DemandIncome](CECitedResults/DemandIncome.lean) | 9 | demand functions of prices and income as infinite datasets; rational iff SARP; two goods |
| [ShaferShares](CECitedResults/ShaferShares.lean) | 14 | Cobb-Douglas demand with a small twist in the shares; no short cycles |
| [ShaferCycle](CECitedResults/ShaferCycle.lean) | 5 | the twisted demand violates GARP, by an explicit long cycle |
| [GaleShafer](CECitedResults/GaleShafer.lean) | 8 | the results cited from Gale (1960) and Shafer (1977); the natural conjecture |
| [SeparableLeastConcave](CECitedResults/SeparableLeastConcave.lean) | 24 | least concave representation between two levels; joint concavity of the aggregator |
| [SeparableConcaveUtility](CECitedResults/SeparableConcaveUtility.lean) | 8 | Theorem 4.4 (III) with concavity of `u` alone (p. 64); Quah's example (p. 70) |
| [EquilibriumDual](CECitedResults/EquilibriumDual.lean) | 9 | consumers given by a dual function on the open simplex; shifted utilities; their excess demand |
| [EquilibriumSupport](CECitedResults/EquilibriumSupport.lean) | 4 | Cobb-Douglas instance; Mantel's estimate on the whole open simplex; mixtures |
| [EquilibriumExcessDemand](CECitedResults/EquilibriumExcessDemand.lean) | 5 | excess demand prescribed at all strictly positive prices, up to a scale factor |
| [EquilibriumPriceSet](CECitedResults/EquilibriumPriceSet.lean) | 11 | Mas-Colell's theorem on equilibrium price sets (pp. 132, 141); behaviour at the boundary |
| [UzawaEquivalence](CECitedResults/UzawaEquivalence.lean) | 19 | Brouwer, zeros of excess demand, equilibrium existence (pp. 141-142) |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
