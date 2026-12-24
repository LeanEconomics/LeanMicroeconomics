# KrishnaEquilibriumExistence

A Lean formalisation of Appendix G of Vijay Krishna, *Auction Theory* (2nd edition, 2010):
existence of an equilibrium in nondecreasing strategies in first-price auctions with asymmetric
independent private values, first with a finite set of bids and then, as the set of bids becomes
finer, with unrestricted bids.

The library has **153 theorems** (183 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations`, `KrishnaPrivateValues`, `KrishnaRevenueEquivalence` and
`KrishnaExtensions`. Kakutani's fixed point theorem comes from LeanEconomics
(`LeanEconomics.FixedPoint.Kakutani`).

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [CutoffStrategies](KrishnaEquilibriumExistence/CutoffStrategies.lean) | 19 | Vectors of cutoffs `α¹ ≤ … ≤ α^T` and the step functions they represent; Figure G.1; the set of cutoff vectors is nonempty, compact and convex |
| [CutoffEquilibria](KrishnaEquilibriumExistence/CutoffEquilibria.lean) | 19 | Best responses in cutoffs maximize a concave function, so that they form a convex set; closed graph; Kakutani's theorem; games with finitely many actions have equilibria in nondecreasing strategies if the conclusion of Lemma G.1 holds |
| [DiscreteBids](KrishnaEquilibriumExistence/DiscreteBids.lean) | 36 | The first-price auction with bids in `B^T`: the probability of winning (G.1), best responses (G.2), Lemma G.1 and its counterexample, representation of strategies by cutoffs (G.4) |
| [DiscreteEquilibrium](KrishnaEquilibriumExistence/DiscreteEquilibrium.lean) | 20 | Proposition G.1: equilibrium with discrete bids, for all laws without atoms and also with risk aversion; every equilibrium with discrete bids is nondecreasing with bids below values |
| [HellySelection](KrishnaEquilibriumExistence/HellySelection.lean) | 5 | Helly's selection theorem for countably many sequences of nondecreasing functions; uniform convergence outside of small sets, and everywhere if the limit is continuous |
| [LimitPayoffs](KrishnaEquilibriumExistence/LimitPayoffs.lean) | 32 | Limits of equilibria as the bid increment shrinks: the limiting bid is optimal if all ties are won, the probabilities of winning converge, and almost surely there is only one highest bid |
| [LimitEquilibrium](KrishnaEquilibriumExistence/LimitEquilibrium.lean) | 10 | The limiting strategies have no ties, are strictly increasing, and are an equilibrium against all real bids |
| [FirstPriceExistence](KrishnaEquilibriumExistence/FirstPriceExistence.lean) | 12 | Existence of equilibrium in asymmetric first-price auctions with `N` bidders; the differential equations (G.5) and a solution of their boundary value problem; examples with power and uniform distributions |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
