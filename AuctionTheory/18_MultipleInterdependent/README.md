# KrishnaMultipleInterdependent

A Lean formalisation of Chapter 18 of Vijay Krishna, *Auction Theory* (2nd edition, 2010): the
generalised VCG mechanism, the Vickrey auction and the Ausubel auction for identical objects
with one-dimensional signals, and the limits to efficiency when signals are multidimensional.

The library has **143 theorems** (210 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations`, `KrishnaPrivateValues`, `KrishnaMechanismDesign`,
`KrishnaInterdependentValues`, `KrishnaEnglishEfficiency`, `KrishnaInterdependentMechanisms` and
`KrishnaMultiunitPrivate`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [MultiunitValues](KrishnaMultipleInterdependent/MultiunitValues.lean) | 11 | Interdependent marginal values for `K` units, (18.1), the multiunit single crossing condition (18.2), linear examples |
| [CompetingBids](KrishnaMultipleInterdependent/CompetingBids.lean) | 13 | The competing bids `c^{-i}` as functions of the own signal; a marginal value crosses the bid it must defeat at most once |
| [ThresholdPrices](KrishnaMultipleInterdependent/ThresholdPrices.lean) | 15 | The lowest winning signals `y_k^i` and the prices of the generalized VCG mechanism (Figures 18.1 and 18.2) |
| [GeneralizedVCG](KrishnaMultipleInterdependent/GeneralizedVCG.lean) | 13 | Proposition 18.1: truth-telling is an efficient ex post equilibrium; the Vickrey auction as a special case |
| [PairedUnits](KrishnaMultipleInterdependent/PairedUnits.lean) | 15 | Two bidders: the Vickrey auction as `K` second-price auctions, and the break-even functions (18.3) |
| [TwoBidders](KrishnaMultipleInterdependent/TwoBidders.lean) | 12 | Proposition 18.2: efficient ex post equilibria of the Vickrey and Ausubel auctions with two bidders |
| [ThreeBidderVickrey](KrishnaMultipleInterdependent/ThreeBidderVickrey.lean) | 7 | Chapter Notes: with three bidders and multiunit demand no strategies make the Vickrey auction efficient |
| [UnitDemand](KrishnaMultipleInterdependent/UnitDemand.lean) | 5 | With unit demand the Ausubel auction is the multiunit English auction: prices, winners, optimal drop-out |
| [ThreeBidders](KrishnaMultipleInterdependent/ThreeBidders.lean) | 7 | Example 18.1: the open ascending price auction with three bidders is not efficient |
| [SignalGradients](KrishnaMultipleInterdependent/SignalGradients.lean) | 7 | Gradients with respect to multidimensional signals; when two of them allow a reversal of the ranking (Figure 18.3) |
| [GradientCondition](KrishnaMultipleInterdependent/GradientCondition.lean) | 8 | Monotonicity in values, (18.4), and Proposition 18.3 in the corrected form: parallel gradients |
| [EqualGradients](KrishnaMultipleInterdependent/EqualGradients.lean) | 6 | Counterexamples to equal gradients in Proposition 18.3, to strict inequality in (18.4), and with a three-way tie |
| [MultidimensionalExamples](KrishnaMultipleInterdependent/MultidimensionalExamples.lean) | 13 | Example 18.2 and the second example of p. 261: no efficient ex post or Bayesian-Nash equilibrium |
| [SeveralObjects](KrishnaMultipleInterdependent/SeveralObjects.lean) | 11 | Proposition 18.4, sequences of English auctions, and values that are not separable |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
