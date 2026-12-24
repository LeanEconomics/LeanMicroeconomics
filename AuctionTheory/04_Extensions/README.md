# KrishnaExtensions

A Lean formalisation of Chapter 4 of Vijay Krishna, *Auction Theory* (2nd edition, 2010): first-
and second-price auctions with risk-averse bidders, with budget constraints and with asymmetric
bidders, the comparison of their revenues and of their efficiency, first-price auctions followed
by resale, and the problems of the chapter.

The library has **590 theorems** (736 declarations). It depends, through Lake `path`
requirements, on `KrishnaFoundations`, `KrishnaPrivateValues` and `KrishnaRevenueEquivalence`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [RiskAversion](KrishnaExtensions/RiskAversion.lean) | 29 | Risk-averse bidders (§4.1): utility functions, the auctions as games in expected utility, dominance in the second-price auction, increasing equilibria of the first-price auction, (4.1) and its sufficiency |
| [RiskAversionBids](KrishnaExtensions/RiskAversionBids.lean) | 31 | Equilibrium bids: continuity and differentiability of `γ`, (4.2), uniqueness, comparison of two utility functions (Problem 4.2), bids above the risk-neutral bids |
| [RiskAversionExistence](KrishnaExtensions/RiskAversionExistence.lean) | 6 | Existence of an increasing symmetric equilibrium of the first-price auction for every concave utility function |
| [RiskAversionRevenue](KrishnaExtensions/RiskAversionRevenue.lean) | 12 | (4.3)-(4.6) and Proposition 4.1: revenue with risk-averse bidders |
| [RiskAversionCRRA](KrishnaExtensions/RiskAversionCRRA.lean) | 15 | Example 4.1 and Problem 4.1: constant relative risk aversion, the distribution `F^{1/α}` |
| [RiskAversionCARA](KrishnaExtensions/RiskAversionCARA.lean) | 19 | Example 4.2 and (4.7): constant absolute risk aversion, equal expected utilities in the two auctions |
| [BudgetConstraints](KrishnaExtensions/BudgetConstraints.lean) | 18 | Budget constraints (§4.2): types, bids with default and a fine, Proposition 4.2 corrected and as an equilibrium |
| [BudgetConstraintsSecondPrice](KrishnaExtensions/BudgetConstraintsSecondPrice.lean) | 30 | (4.8)-(4.12): expected payments and revenue in the second-price auction with budgets; the auction with values `min{X, W}` |
| [BudgetConstraintsFirstPrice](KrishnaExtensions/BudgetConstraintsFirstPrice.lean) | 24 | (4.13)-(4.15): equilibria `min{β(x), w}` of the first-price auction and their expected revenue |
| [BudgetConstraintsRevenue](KrishnaExtensions/BudgetConstraintsRevenue.lean) | 13 | `β(x) < x`, comparison of `F^I` and `F^II`, Proposition 4.3 with the exact condition for a strict inequality |
| [BudgetConstraintsExamples](KrishnaExtensions/BudgetConstraintsExamples.lean) | 22 | Laws of types with an equilibrium `min{β(x), w}`: binding budgets, budgets that never bind, types that never win |
| [AsymmetricAuctions](KrishnaExtensions/AsymmetricAuctions.lean) | 25 | Equilibrium with different value distributions, two-bidder payoffs with ties, truthful bidding in second-price auctions |
| [AsymmetricRegularity](KrishnaExtensions/AsymmetricRegularity.lean) | 25 | Every measurable equilibrium of the asymmetric first-price auction is strictly increasing at positive values |
| [AsymmetricInverseBids](KrishnaExtensions/AsymmetricInverseBids.lean) | 32 | Common highest bid (4.16), continuity of the strategies, and the differential equations (4.17) and (4.18) |
| [AsymmetricAggression](KrishnaExtensions/AsymmetricAggression.lean) | 13 | Reverse hazard rate dominance (4.19), Proposition 4.4, and the comparison of the bid distributions |
| [AsymmetricRevenue](KrishnaExtensions/AsymmetricRevenue.lean) | 11 | Price distributions and expected revenue of the two auctions for two bidders with arbitrary laws |
| [AsymmetricAtoms](KrishnaExtensions/AsymmetricAtoms.lean) | 26 | A family of examples with different supports and an atom: equilibrium, price distributions, revenue integrals |
| [AsymmetricAtomExamples](KrishnaExtensions/AsymmetricAtomExamples.lean) | 22 | Example 4.4 and Problem 4.3: equilibria, exact revenues, decimals |
| [AsymmetricDiscrete](KrishnaExtensions/AsymmetricDiscrete.lean) | 20 | Problem 4.5: a mixed equilibrium with discrete values, and the revenue comparison |
| [AsymmetricEfficiency](KrishnaExtensions/AsymmetricEfficiency.lean) | 7 | Proposition 4.5: efficiency of the second-price auction, inefficiency of the first-price auction |
| [AsymmetricVerification](KrishnaExtensions/AsymmetricVerification.lean) | 2 | Solutions of (4.18) with the boundary conditions are equilibria against all bids |
| [AsymmetricPower](KrishnaExtensions/AsymmetricPower.lean) | 6 | A linear equilibrium with power distributions, an instance of all hypotheses of Proposition 4.4 |
| [AsymmetricReserve](KrishnaExtensions/AsymmetricReserve.lean) | 5 | Problem 4.4: an equilibrium with a reserve price |
| [AsymmetricUniform](KrishnaExtensions/AsymmetricUniform.lean) | 29 | Equations (4.20)-(4.27): the equilibrium with asymmetric uniform distributions, its derivation and its uniqueness |
| [AsymmetricUniformRevenue](KrishnaExtensions/AsymmetricUniformRevenue.lean) | 25 | Example 4.3, and the revenue ranking for all pairs of uniform distributions |
| [ResaleModel](KrishnaExtensions/ResaleModel.lean) | 18 | The first-price auction with announced bids, followed by a take-it-or-leave-it offer of the winner or of the loser |
| [ResaleCore](KrishnaExtensions/ResaleCore.lean) | 6 | Payments as in an efficient second-price auction force `β_i(x) = E[X_j : X_j < x]` and equal distributions |
| [ResaleBuyerOffers](KrishnaExtensions/ResaleBuyerOffers.lean) | 23 | The same for offers by the loser |
| [ResaleSellerOffers](KrishnaExtensions/ResaleSellerOffers.lean) | 22 | Efficient equilibria with offers by the winner: no pooling, bids ordered as the values, equal distributions |
| [ResaleRevealing](KrishnaExtensions/ResaleRevealing.lean) | 27 | Payments (4.29) with revealed values, and the efficient equilibria with resale of the symmetric case |
| [ResaleSequential](KrishnaExtensions/ResaleSequential.lean) | 8 | Perfect Bayesian equilibria of the auction with resale |
| [ResaleEfficiency](KrishnaExtensions/ResaleEfficiency.lean) | 19 | Proposition 4.6 for both kinds of offers, and equations (4.28), (4.30) and (4.31) |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
