# TIODynamicPriceCompetition

Formalization of Jean Tirole, *The Theory of Industrial Organization*, Chapter 6, "Dynamic
Price Competition and Tacit Collusion", pp. 239-276, with the chapter's Answers and Hints
(pp. 271-274): the kinked-demand-curve story and conjectural variations (§6.1-§6.2); efficient
market sharing under asymmetric costs (Exercise 6.1); supergames: the repeated Bertrand game,
trigger strategies, the folk theorem for this game, market concentration, detection lags,
fluctuating demand (Rotemberg-Saloner), growing demand, cost asymmetries, multimarket contact
and random horizons (§6.3); price rigidities in the Maskin-Tirole alternating-move game, with
Markov perfect equilibrium, the one-period-deviation criterion, the kinked-demand equilibrium of
Table 6.1, the Edgeworth cycle, profit bounds and the renegotiation-proof equilibrium (§6.4,
§6.7.2); reputation in the finitely repeated prisoner's dilemma (§6.5); secret price cuts
(Green-Porter) with price and quantity competition (§6.7.1); and folk theorems (§6.7.3), with
every in-text exercise (6.1-6.11). No Review Exercise has `[6]` as its first tag. The audit
passed **534 theorems and 726 declarations across 14 modules**. Verbal, graphical and
cited items are listed in the [source map](docs/source-map.md); departures and book errors are
in [corrections](docs/corrections.md). OPEN: results Tirole only cites (Brock-Scheinkman, Abreu, Bernheim-Whinston, Maskin et al., Fudenberg-Levine-Maskin, Abreu-Pearce-Stacchetti, Maskin-Tirole's focal-price set, uniqueness and the value of excess capacity, Aumann-Shapley, Rubinstein, Fudenberg-Maskin, Benoit-Krishna, Fudenberg-Levine), finitely many descending auctions (footnote 44) and the tit-for-tat equilibrium claim of §6.5.2. Exercise 6.9(iii) is settled. Both "q⁺ > qᵐ" and "q⁺ → qᵐ as the noise vanishes" are false for the program of (ii) under uniform noise (optimal outputs tend to 1/6, not qᵐ; monopoly output is sustained at a kink trigger instead), and both are true for every full-support noise with a positive differentiable density, including Gaussian noise. In that class every optimum has q⁺ > qᵐ for small noise, near-optimal outputs and values converge to monopoly, and an optimum exists under the tail condition zφ(z) → 0.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirement, no copies) Tirole Chapter 5 (`TIOShortRunPriceCompetition`: Bertrand profit and
the Bertrand paradox, efficient rationing, Cournot) and, through it, MWG Chapter 12
(`MWGMarketPower`: Bertrand, repeated games, Nash reversion, the repeated Bertrand game and the
folk theorem of Appendix A), MWG Chapter 9 (`MWGDynamicGames`: the one-shot deviation
principle) and Tirole Chapter 1 (`TIOMonopoly`: monopoly pricing). See
[third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [StaticApproaches](TIODynamicPriceCompetition/StaticApproaches.lean) | 27 | Chapter introduction, §6.1-§6.2: kinked conjecture, kinked demand curve (Figures 6.1-6.2), cost changes, conjectural variations and footnote 11 |
| [MarketSharing](TIODynamicPriceCompetition/MarketSharing.lean) | 57 | §6.1.3: Exercise 6.1 (6.1), efficient market sharing with asymmetric costs, convex Pareto frontier, Figure 6.7 |
| [MarketSharingRationing](TIODynamicPriceCompetition/MarketSharingRationing.lean) | 4 | §6.1.3: Exercise 6.1, rationed consumers buy from the other firm, rationing rules at a common price, the lump-sum transfer |
| [Supergame](TIODynamicPriceCompetition/Supergame.lean) | 35 | §6.3.1: repeated Bertrand, finite horizon, trigger strategies, footnotes 13-14, the folk theorem for this game, Figure 6.3, Exercises 6.2-6.3 |
| [SupergameApplications](TIODynamicPriceCompetition/SupergameApplications.lean) | 38 | §6.3.2.1-§6.3.2.3: n firms, two-period detection lag, Rotemberg-Saloner (6.2)-(6.7'), footnotes 17-18, Exercise 6.4 |
| [MultimarketContact](TIODynamicPriceCompetition/MultimarketContact.lean) | 51 | §6.3.2.4-§6.3.4: Exercise 6.5, footnotes 21 and 54, multimarket contact (6.8)-(6.9), Exercise 6.6, random horizon |
| [SecretPriceCuts](TIODynamicPriceCompetition/SecretPriceCuts.lean) | 87 | §6.7.1: Green-Porter with price competition (6.10)-(6.16), optimal punishments, footnotes 44-47, Exercises 6.8-6.9 |
| [AlternatingMoves](TIODynamicPriceCompetition/AlternatingMoves.lean) | 50 | §6.4, §6.7.2.1-§6.7.2.2: alternating moves, Markov perfect equilibrium, one-period-deviation criterion, (6.17), Table 6.1, Exercise 6.10, Edgeworth cycle |
| [MarkovProfitBounds](TIODynamicPriceCompetition/MarkovProfitBounds.lean) | 26 | §6.4.2, §6.7.2.3-§6.7.2.4: profits bounded away from zero, footnote 49, the 4/7 claim, renegotiation-proof equilibrium, Exercise 6.11 |
| [Reputation](TIODynamicPriceCompetition/Reputation.lean) | 48 | §6.5: prisoner's dilemma (Figure 6.4), Kreps-Milgrom-Roberts-Wilson crazy types, footnotes 36-37 and 39 |
| [FolkTheorems](TIODynamicPriceCompetition/FolkTheorems.lean) | 28 | §6.7.3: reservation utilities, feasibility, Friedman's theorem, footnote 50, Figures 6.5-6.6, finitely repeated games |
| [GreenPorterLimit](TIODynamicPriceCompetition/GreenPorterLimit.lean) | 31 | §6.7.1: Exercise 6.9 (iii), the program of (ii), `q⁺` versus `qᵐ`, uniform-noise counterexample and vanishing-noise limit, monopoly output at a kink trigger |
| [GreenPorterGaussian](TIODynamicPriceCompetition/GreenPorterGaussian.lean) | 24 | §6.7.1: Exercise 6.9 (iii) with Gaussian noise: `q⁺ > qᵐ` at every optimum, vanishing-noise limit `q⁺ → qᵐ`, `V⁺ → Πᵐ/(1 − δ)` |
| [GreenPorterFullSupport](TIODynamicPriceCompetition/GreenPorterFullSupport.lean) | 28 | §6.7.1: Exercise 6.9 (iii) for the full-support noise class `IsGpNoise`: `q⁺ > qᵐ`, vanishing-noise limit, existence of an optimum, Gaussian instance, uniform noise outside the class |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
