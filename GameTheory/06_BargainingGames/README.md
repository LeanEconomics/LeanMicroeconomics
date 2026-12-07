# ORBargainingGames

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 7, "Bargaining Games", pp. 117-131 (chapter body pp. 117-131, Notes p. 131): the
bargaining game of alternating offers as an extensive game with perfect information of project 05
(histories of types I-IV, preferences over agreements in time and disagreement satisfying the four
conditions of p. 119, discounted representations, split-the-pie, Example 120.1), its Nash
equilibria (claims 7.2.k-n) and the one deviation property for this infinite horizon game
(Exercise 123.1, proved by truncating deviations for any preferences continuous at infinity)
(§7.2); assumptions A1-A4, Rubinstein's theorem with the Shaked-Sutton proof step by step
(Proposition 122.1: existence of the stationary SPE and the characterisation of every SPE), the
sufficient conditions for A4, Example 125.1 with bridges to MWG Chapter 9 (linear split-the-pie,
O&R SPE ⇔ MWG `IsSPNE`) and MWG Chapter 22 (concave utilities, O&R SPE ⇔ MWG `UIsSPNE`), and
fixed per-period costs (Exercise 125.2) (§7.3.1); efficiency, stationarity, the first mover
advantage and the comparative statics of impatience (Proposition 126.1) (§7.3.2); a single
proposer (Exercise 127.1), simultaneous proposals and a discrete pie (Exercise 128.1 [a]-[c])
(§7.4.1-§7.4.2); opting out (Exercise 129.1) (§7.4.3); the risk of breakdown as an infinite
horizon chance game with its outcome lottery, the example after (130.1) and the Nash bargaining
limit through MWG Chapter 22 (Exercise 130.2) (§7.4.4); and three players (the four-state
construction showing that every agreement is an SPE outcome for `δ ≥ 1/2`, Exercise 131.1)
(§7.4.5).
The audit passed **878 theorems and 1148 declarations across 12 modules**. Every numbered item and
exercise part is formalised. The Fishburn-Rubinstein representation (claim 7.2.f) is false as
printed (counterexample) and is proved with Fishburn and Rubinstein's zero-agreement condition or
with full stationarity; it discharges the representation hypothesis under A2 and in Example 120.1.
Verbal passages are listed in the
[source map](docs/source-map.md). Departures from the printed text are in
[corrections](docs/corrections.md): among them counterexamples to Proposition 122.1 and to the
efficiency and first-mover claims with a single agreement, to the interval property of the
Pareto frontier used in its proof (claim 7.3.j), to claim 7.2.l for inefficient agreements, to
the sufficient condition 7.3.d, to the stationarity claim 7.3.v, to claim 7.3.t for costs
`c ≥ 1`, to the example after (130.1) without continuity, and to the uniqueness of the strategies
in Exercise 131.1.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirements, no copies) project 05, `ORPerfectInformation` (O&R Chapter 6: `ExtensiveGameForm`,
`ExtensiveGame`, `outcome`, `outcomeFrom`, `IsSubgamePerfect`, `IsNashEquilibrium`,
`IsInfiniteHistory`, `embedSeq`, `isSubgamePerfect_iff_oneDeviation`, `ChanceGameForm`,
`ChanceGame.ofExpectedPayoff`, `stepLottery`, `playLottery`, `SimultaneousGameForm`; through it
project 01, `ORStrategicGames`, for `IsPreference`), and MWG Chapter 22, `MWGWelfareBargaining`,
which is imported directly by `SplitThePie` (and through it by `Properties`, `Procedures`,
`OptingOut` and `Breakdown`): its `RubinsteinData`, `IsStationary`, `UIsSPNE`, `statProfile`,
`uSPNE_unique` and `exercise_22_E_11a`, `exercise_22_E_11a_exists`, `exercise_22_E_11b`,
`exercise_22_E_11c` give the concave-utility bridge (`isSubgamePerfect_iff_uIsSPNE_toMWG`), the
example after (130.1) (`claim_7_4_l`) and the Nash bargaining limit (`claim_7_4_m`). MWG
Chapter 9, `MWGDynamicGames` (a dependency of both), supplies `BargainingGame`,
`BargainingProfile`, `xstar` and `rubOffer` for the linear split-the-pie bridge
(`isSubgamePerfect_iff_isSPNE_toMWG`, `example_125_1_xstar`). Through these come project 03
(`ORRationalizability`), project 02, MWG Chapters 21, 10, 8 and 7 and the earlier MWG and Kreps
chapters they require, and LeanEconomics. See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [AlternatingOffers](ORBargainingGames/AlternatingOffers.lean) | 68 | §7.1-§7.2: the game form (types I-IV, player function, cells `(x, t)` and `D`), conditions C1-C4 (`IsBargainingPref`), discounted representations, `AlternatingOffersGame`, split-the-pie, claims 7.2.a-j (7.2.f: converse; existence in FishburnRubinstein*), Example 120.1 |
| [FishburnRubinstein](ORBargainingGames/FishburnRubinstein.lean) | 27 | §7.2: claim 7.2.f false as printed (`claim_7_2_f_printed_false`), full stationarity, a zero agreement gives full stationarity |
| [FishburnRubinsteinRep](ORBargainingGames/FishburnRubinsteinRep.lean) | 15 | §7.2: the representation `δᵗuᵢ` for every `δ` under full stationarity (Debreu utility, fundamental domain) |
| [FishburnRubinsteinCorollaries](ORBargainingGames/FishburnRubinsteinCorollaries.lean) | 17 | §7.2-§7.3: claim 7.2.f corrected (also Euclidean), common `δ` under A2, Proposition 122.1 without the representation hypothesis, Example 120.1 existence |
| [OneDeviation](ORBargainingGames/OneDeviation.lean) | 41 | §7.2-§7.3: the one deviation property for infinite games continuous at infinity, Exercise 123.1, Nash equilibria of claims 7.2.k-o (7.2.l corrected) |
| [Rubinstein](ORBargainingGames/Rubinstein.lean) | 122 | §7.3.1: A1-A4, Pareto frontier, the stationary profile and its subgame perfection, Proposition 122.1 (existence and characterisation, corrected), Steps 1-3, (123.2), (124.1), claims 7.3.a, e-s |
| [SplitThePie](ORBargainingGames/SplitThePie.lean) | 120 | §7.3.1: claims 7.3.c, d (corrected), Example 125.1, bridges to MWG Chapters 9 and 22, split-the-pie instances of Proposition 122.1, per-period costs (claim 7.3.t, Exercise 125.2 (a) for all `c₁ < c₂`, corrected for `c₁ > 1`, (b)) |
| [Properties](ORBargainingGames/Properties.lean) | 36 | §7.3.2: efficiency, stationary strategies, first mover advantage, comparative statics, impatience, claims 7.3.u-z3, Proposition 126.1 |
| [Procedures](ORBargainingGames/Procedures.lean) | 80 | §7.4.1-§7.4.2: one proposer (Exercise 127.1), simultaneous proposals (claim 7.4.d), the discrete pie `Γ(ε)` (Exercise 128.1 [a]-[c]) |
| [OptingOut](ORBargainingGames/OptingOut.lean) | 104 | §7.4.3: the game with an outside option, Exercise 129.1, claims 7.4.g, h under A1-A4 (Shaked-Sutton with a floor, existence and every SPE) and for split-the-pie, the boundary case |
| [Breakdown](ORBargainingGames/Breakdown.lean) | 118 | §7.4.4: the chance game with risk of breakdown, its infinite horizon outcome lottery, (130.1), claims 7.4.k-m, Exercise 130.2 |
| [ThreePlayers](ORBargainingGames/ThreePlayers.lean) | 130 | §7.4.5: the three-player game, its one deviation property, the four-state construction (claims 7.4.o-q), Exercise 131.1 |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
