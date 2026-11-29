# TIOVerticalControl

Formalization of Jean Tirole, *The Theory of Industrial Organization*, Chapter 4, "Vertical
Control", pp. 169-203, with the Answers and Hints and the Review Exercise whose first tag is
`[4]` (Exercise 19, pp. 465-466): the basic framework and contract types, double
marginalization, sufficient vertical restraints, downstream moral hazard and input
substitution (§4.1-§4.2); intrabrand competition, retail services and the free-riding
externality (§4.3); and the supplementary section on retail competition under uncertainty
(Propositions 1 and 2) and Aghion-Bolton contracts as barriers to entry (§4.6), with every
in-text exercise (4.1-4.7). The audit passed **350 theorems and 512 declarations across 9
modules**. Verbal, graphical and cited items are listed in the [source map](docs/source-map.md);
departures and book errors are in [corrections](docs/corrections.md). OPEN: Mathewson-Winter's
`p_w < c` (cited only), welfare in Example 2 for service-rotating demands, and footnote 48's
welfare comparison for risk-averse retailers when both demand and retail cost are random.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirement, no copies) Tirole Chapter 3 (`TIOPriceDiscrimination`: consumer surplus and the
linear-demand welfare comparison of third-degree discrimination, in `RetailWelfare`) and,
through it, Tirole Chapter 1 (`TIOMonopoly`: monopoly price, elasticity and the
constant-elasticity monopoly price) and MWG Chapter 12 (`MWGMarketPower`: Bertrand competition,
Proposition 12.C.1) and Chapter 8 (normal-form games and Nash equilibrium), with the MWG and
Kreps chapters they require. See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [DoubleMarginalization](TIOVerticalControl/DoubleMarginalization.lean) | 54 | §4.1-§4.2.2 Example 1: contracts, equivalences of restraints, two-part tariffs, footnotes 7 and 10, double marginalization, Figure 4.5, Exercise 4.1 |
| [SufficientRestraints](TIOVerticalControl/SufficientRestraints.lean) | 29 | §4.2.2: Exercise 4.2, franchise fee, footnote 12, RPM, price ceilings and floors, welfare |
| [DownstreamMoralHazard](TIOVerticalControl/DownstreamMoralHazard.lean) | 27 | §4.2.2 Example 2: retail services, franchise fee, RPM insufficiency, welfare, Exercises 4.3-4.4 |
| [InputSubstitution](TIOVerticalControl/InputSubstitution.lean) | 43 | §4.2.2 Example 3: input distortion, (4.1)-(4.3), footnotes 16-19, competitive downstream, royalties, welfare, Exercise 4.5 |
| [IntrabrandCompetition](TIOVerticalControl/IntrabrandCompetition.lean) | 52 | §4.3: (4.4)-(4.5), service bias, footnote 23, Exercise 4.6, free riding, dealer cartels |
| [RetailCompetition](TIOVerticalControl/RetailCompetition.lean) | 46 | §4.6.1.1-§4.6.1.2: delegation, insurance, (4.6), footnote 42, Proposition 1, Exercise 4.7 |
| [RetailWelfare](TIOVerticalControl/RetailWelfare.lean) | 60 | §4.6.1.3: expected surplus, Proposition 2, footnotes 46-48, Whinston's analogy |
| [Foreclosure](TIOVerticalControl/Foreclosure.lean) | 23 | §4.6.2: Aghion-Bolton, footnote 60, too much foreclosure |
| [ReviewExercises](TIOVerticalControl/ReviewExercises.lean) | 16 | Review Exercise 19 |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
