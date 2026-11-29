# TIOGameTheoryManual

Formalization of Jean Tirole, *The Theory of Industrial Organization*, Chapter 11,
"Noncooperative Game Theory: A User's Manual", pp. 423-459, with the chapter's Answers and Hints
(pp. 453-457) and Review Exercise 39 (pp. 470-471): games and strategies and Nash equilibrium
(§11.1-§11.2); perfect equilibrium in games of perfect and "almost perfect" information,
bargaining and repeated games (§11.3); Bayesian equilibrium (§11.4); perfect Bayesian
equilibrium, reputation, the chain store, sequential bargaining, warranties and signal jamming,
equations (11.1)-(11.14) (§11.5); and the Supplementary Section on existence and refinements,
with the Spence and Gal-Or signalling examples, equations (11.15)-(11.23) (§11.6), with every
in-text exercise (11.1-11.14) and equations (11.24)-(11.29) of the Answers. The general game
theory the chapter restates is bridged to the MWG formalisation rather than redone. The audit
passed **786 theorems and 1288 declarations across 18 modules**. Verbal, graphical
and cited items are listed in the [source map](docs/source-map.md); departures and book errors
are in [corrections](docs/corrections.md). Results Tirole only cites are recorded as OPEN in the
source map; the two results Answer 11.3 cites (Green-Laffont, the expected-externality
mechanism) are no longer OPEN: they are bridged to MWG Chapter 23.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It declares (Lake `path`
requirements, no copies) MWG Chapter 13 (`MWGAdverseSelection`: Spence signalling, the
intuitive criterion), MWG Chapter 23 (`MWGMechanismDesign`: Groves, Green-Laffont, the
expected-externality mechanism) and Tirole Chapter 9 (`TIOInformationStrategicBehavior`), and imports
through them MWG Chapter 7 (`MWGNoncooperativeGames`: game trees, Kuhn's theorem), Chapter 8
(`MWGSimultaneousMoveGames`: Nash, dominance, existence, Bayesian games, first-price auctions,
trembling-hand perfection), Chapter 9 (`MWGDynamicGames`: subgame perfection, backward
induction, Rubinstein bargaining, repetition, weak PBE, sequential equilibrium) and Chapter 12
(`MWGMarketPower`: the folk theorem). See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [NashEquilibrium](TIOGameTheoryManual/NashEquilibrium.lean) | 70 | Introduction, §11.1-§11.2: Games 1-3 as MWG extensive forms with bimatrix normal forms, Kuhn (fn 6), Tirole's Nash, mixed Nash and dominance bridged to MWG Ch 8, prisoner's dilemma, matching pennies, battle of the sexes, first-order conditions, differentiated Bertrand, Exercises 11.1, 11.2, 11.4 |
| [NashEquilibriumTwo](TIOGameTheoryManual/NashEquilibriumTwo.lean) | 45 | §11.2 exercises: Groves mechanism (Exercise 11.3), location game (Exercise 11.5), voluntary public good (Exercise 11.6) and footnote 39, with Answers 11.3-11.6 |
| [PerfectEquilibrium](TIOGameTheoryManual/PerfectEquilibrium.lean) | 60 | §11.3-§11.3.1: subgames and perfect equilibrium (MWG Ch 9), Game 1, weak dominance and the agent normal form, Stackelberg prices, Rubinstein bargaining with Shaked-Sutton (11.24)-(11.29), Exercises 11.7-11.9 |
| [PerfectEquilibriumTwo](TIOGameTheoryManual/PerfectEquilibriumTwo.lean) | 30 | §11.3.2: finitely and infinitely repeated prisoner's dilemma, grim trigger (perfect iff δ ≥ 1/5), footnotes 10, 12, 13 and the folk theorem (MWG Ch 12) |
| [BayesianEquilibrium](TIOGameTheoryManual/BayesianEquilibrium.lean) | 65 | §11.4: Bayesian equilibrium bridged to MWG 8.E, game of incarnations, Game 4, Bayesian Cournot, first-price auctions, Exercises 11.10-11.11 with footnote 40, grab the dollar and purification |
| [AuctionUniqueness](TIOGameTheoryManual/AuctionUniqueness.lean) | 32 | Footnote 18 and Exercise 11.10 in full generality: every symmetric equilibrium (any measurable bid function, random tie-breaking) is linear on `(0, 1]` with `b(0) ≤ 0`, and conversely; envelope lemma; corrections for the ties-lose rule and the bottom type |
| [AuctionMixed](TIOGameTheoryManual/AuctionMixed.lean) | 15 | Footnote 18 and Exercise 11.10 with mixed strategies (Markov kernels): abstract bid distributions, the relational uniqueness core, every symmetric mixed equilibrium is the pure linear one |
| [AuctionAsymmetric](TIOGameTheoryManual/AuctionAsymmetric.lean) | 23 | Two bidders, asymmetric pure and mixed equilibria: no atoms, monotonicity, common top, no gaps and the Maskin-Riley/Lebrun comparison; every equilibrium is the symmetric linear one |
| [AuctionAsymmetricN](TIOGameTheoryManual/AuctionAsymmetricN.lean) | 36 | `n` bidders, asymmetric pure and mixed equilibria: winning probability against heterogeneous rivals with random ties, positivity, no atoms, the pairwise comparison; every equilibrium is the symmetric linear one |
| [PerfectBayesian](TIOGameTheoryManual/PerfectBayesian.lean) | 34 | §11.5 introduction, §11.5.1: PBE conditions (11.1)-(11.2) bridged to MWG weak PBE, Games 5 and 6, footnote 21, the reputation game (11.3)-(11.4) |
| [PerfectBayesianTwo](TIOGameTheoryManual/PerfectBayesianTwo.lean) | 55 | Exercise 11.12 (chain store, corrected thresholds) and §11.5.2 sequential bargaining (11.5)-(11.6) |
| [SignalingApplications](TIOGameTheoryManual/SignalingApplications.lean) | 66 | §11.5.3-§11.5.4: warranty as a signal of quality (11.7)-(11.10) with corrected supporting beliefs, signal jamming (11.11)-(11.14), footnote 27 |
| [ExistenceRefinements](TIOGameTheoryManual/ExistenceRefinements.lean) | 54 | §11.6.1-§11.6.2.1: existence theorems bridged to MWG, trembles (11.15) and trembling-hand perfection, the general signalling game, weak and equilibrium dominance (11.16), (11.16'), the intuitive criterion (11.17) |
| [SignalingExamples](TIOGameTheoryManual/SignalingExamples.lean) | 75 | §11.6.2.2 Example 1: Spence education signalling, separating and pooling equilibria, weak dominance, the intuitive criterion, footnotes 31-35, bridge to MWG 13.C |
| [SignalingExamplesTwo](TIOGameTheoryManual/SignalingExamplesTwo.lean) | 45 | §11.6.2.2 Example 2: Gal-Or limit pricing as sequential Cournot signalling, footnotes 36-37, (11.18)-(11.23), the numerical case |
| [SignalingExamplesThree](TIOGameTheoryManual/SignalingExamplesThree.lean) | 27 | Exercises 11.13-11.14 with their Answers |
| [ReviewExercises](TIOGameTheoryManual/ReviewExercises.lean) | 40 | Review Exercise 39: increasing stakes (lending) and decreasing stakes (two-market chain store) |
| [MechanismDesignBridge](TIOGameTheoryManual/MechanismDesignBridge.lean) | 14 | Answer 11.3: Tirole's public-decision setting as an MWG Ch 23 quasilinear environment; Green-Laffont impossibility (rich and differentiable cases) and the expected-externality (AGV) mechanism |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
