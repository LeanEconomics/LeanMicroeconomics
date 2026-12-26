# KrishnaPackagesPositions

A Lean formalisation of Chapter 17 of Vijay Krishna, *Auction Theory* (2nd edition, 2010): the
gross substitutes condition and the submodularity of the coalitional surplus, the ascending
proxy auction for packages, and the sale of positions by the VCG mechanism, the generalised
English auction and the generalised second-price auction.

The library has **192 theorems** (269 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations`, `KrishnaPrivateValues`, `KrishnaMechanismDesign` and
`KrishnaNonidenticalObjects`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [GrossSubstitutes](KrishnaPackagesPositions/GrossSubstitutes.lean) | 19 | Demand at item prices; the gross substitutes condition; exchange property; identical objects; Problem 17.2 |
| [IndirectUtility](KrishnaPackagesPositions/IndirectUtility.lean) | 10 | The maximal profit as a function of prices: monotone and, with gross substitutes, submodular |
| [PriceProcess](KrishnaPackagesPositions/PriceProcess.lean) | 3 | An ascending price process that ends near a competitive equilibrium |
| [CoalitionSurplus](KrishnaPackagesPositions/CoalitionSurplus.lean) | 21 | The surplus function `w`; Lemma 17.1; equation (17.1); Problem 17.4 |
| [ProxyAuction](KrishnaPackagesPositions/ProxyAuction.lean) | 19 | Rules of the ascending proxy auction; termination; bids and profit levels; equation (17.3) |
| [ProxyEquilibrium](KrishnaPackagesPositions/ProxyEquilibrium.lean) | 11 | Proposition 17.1 for given increments and in the limit |
| [ProxyExamples](KrishnaPackagesPositions/ProxyExamples.lean) | 11 | Proposition 17.1 fails for a fixed increment; Problem 17.1 |
| [ComplementsExample](KrishnaPackagesPositions/ComplementsExample.lean) | 17 | Problem 17.3: complements in the proxy auction |
| [CoreOfAuction](KrishnaPackagesPositions/CoreOfAuction.lean) | 8 | The core, VCG payoffs and the proxy auction (Chapter Notes) |
| [Positions](KrishnaPackagesPositions/Positions.lean) | 20 | Positions, price menus, the right-hand side of (17.4), rankings of bidders |
| [PositionsVCG](KrishnaPackagesPositions/PositionsVCG.lean) | 13 | The VCG mechanism for positions; equation (17.4) |
| [PositionClock](KrishnaPackagesPositions/PositionClock.lean) | 17 | Rules of the generalised English auction; the strategies (17.5) and (17.6) |
| [PositionEquilibrium](KrishnaPackagesPositions/PositionEquilibrium.lean) | 8 | Proposition 17.2 |
| [GeneralizedSecondPrice](KrishnaPackagesPositions/GeneralizedSecondPrice.lean) | 10 | The generalised second-price auction; all equilibria for any `K < N`; an equilibrium with the VCG outcome |
| [GSPEquilibria](KrishnaPackagesPositions/GSPEquilibria.lean) | 5 | Problem 17.5 |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
