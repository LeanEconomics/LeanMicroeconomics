# ORPerfectBayesian

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 12, Sections 12.3 "Games with Observable Actions: Perfect Bayesian Equilibrium"
and 12.4 "Refinements of Sequential Equilibrium" (pp. 231-246), with the Notes on these sections
(p. 254); Sections 12.1-12.2 and 12.5 are project 11. Bayesian extensive games with observable
actions (Definition 231.1), the outcome `O_h(s)` of a behavioral profile and the compound lottery
`O(σ₋ᵢ, sᵢ, µ₋ᵢ | h)`, perfect Bayesian equilibrium (Definition 232.1, with a proved instance),
the associated extensive game with its perfect recall and full-support chance move,
Proposition 234.1 (Exercise 234.2: every sequential equilibrium of the associated game is a
perfect Bayesian equilibrium) and Example 234.3 (the converse fails), the no-reversal refinement
and Example 236.1, the bargaining Exercise 237.1, signaling games and Spence's education model
(Example 237.2, Exercise 238.1 on finite grids), the Kreps-Wilson chain store (Example 239.1,
Exercise 243.1 and the claims of pp. 240-243), and the refinements of §12.4: Example 244.1,
Beer or Quiche (Example 244.2), Example 246.1 and the pre-trial negotiation (Exercise 246.2). The
audit passed **847 theorems and 1113 declarations across 21 modules**. Every numbered item and
exercise subpart is formalised; of the 38 unnumbered claims, the verbal ones (interpretations,
motivation, Figure 242.1, citations) are listed as such in the [source map](docs/source-map.md),
and the associated game and Proposition 234.1 are proved both for game forms with one mover per
history (every game of the chapter) and, with the simultaneous movers sequentialised inside
information sets, for every Bayesian extensive game with observable actions (the general
construction reduces to the one-mover one, sequential equilibria included). O&R's perfect
Bayesian equilibrium implies MWG's weak perfect Bayesian equilibrium and Tirole's perfect
Bayesian equilibrium on the associated game (the converses fail), and agrees with MWG's
signaling-game PBE for pure profiles. Departures from the printed text are in
[corrections](docs/corrections.md): among them the false parenthetical of p. 241
(`claim_12_3_x_printed_false`), the qualifier missing from "K − k* is independent of the length
of the game" (`claim_12_3_ae_printed_false`), the omitted mixed responses in Beer or Quiche
(`example_244_2_printed_false`), Exercise 238.1 (sequential equilibrium is undefined for the
continuum game; proved on every finite grid) and the prior missing from Exercise 246.2.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirement, no copies) project 11, `ORSequentialEquilibrium` (O&R §§12.1-12.2, 12.5:
assessments, sequential rationality, consistency, `IsSeqEquilibrium`, existence
`claim_12_2_k`, the game of Figure 244.1 `triForm`), and through it project 10,
`ORImperfectInformation` (`ImperfectGameForm`, behavioral strategies, perfect recall), project 05,
`ORPerfectInformation` (`SimultaneousGameForm`, the chain-store game form `chainStoreForm` and
its unique subgame perfect equilibrium `claim_6_5_e`), the Tirole project
`TIOGameTheoryManual` (Chapter 11: `IsTPBE`, the Spence game `spence` and its equilibria) and
MWG Chapter 13, `MWGAdverseSelection` (`SignalingGame`, `SigModel`, the education
pooling/separating intervals, the intuitive criterion (13.AA.4)); MWG Chapter 9,
`MWGDynamicGames` (`IsWeakPBE`), and the other O&R, MWG and Kreps chapter projects they require
come in transitively. See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](ORPerfectBayesian/Basic.lean) | 70 | §12.3: Definition 231.1 (`BEGOA`), `O_h(s)` and the compound lottery (claims 12.3.d, e), Definition 232.1 (`IsPBE`) with an instance, claims 12.3.g, h, signaling games (claim 12.3.p) |
| [Associated](ORPerfectBayesian/Associated.lean) | 36 | §12.3: the associated extensive game (claim 12.3.b), perfect recall, full support, candidates as assessments (claim 12.3.c) |
| [Bridges](ORPerfectBayesian/Bridges.lean) | 49 | §12.3: O&R PBE ⇒ MWG weak PBE and Tirole PBE (converses fail), signaling games ⇔ MWG Chapter 13 `SignalingGame.IsPBE` |
| [SEtoPBE](ORPerfectBayesian/SEtoPBE.lean) | 17 | §12.3: Proposition 234.1, Exercise 234.2, claim 12.3.i |
| [AssociatedGeneral](ORPerfectBayesian/AssociatedGeneral.lean) | 77 | §12.3: the associated game with simultaneous moves (`sqForm`, claim 12.3.b general: movers sequentialised, chance assembly step), perfect recall, full support, strategies and beliefs (claim 12.3.c general) |
| [InfoCountGeneral](ORPerfectBayesian/InfoCountGeneral.lean) | 6 | §12.3: the size of the information sets of the general associated game |
| [PayoffGeneral](ORPerfectBayesian/PayoffGeneral.lean) | 32 | §12.3: payoffs, path probabilities, outcomes, conditional expected payoffs and Bayes' rule on the general associated game |
| [SEtoPBEGeneral](ORPerfectBayesian/SEtoPBEGeneral.lean) | 17 | §12.3: Proposition 234.1, Exercise 234.2, claim 12.3.i with simultaneous moves (correction 27) |
| [BridgesGeneral](ORPerfectBayesian/BridgesGeneral.lean) | 3 | §12.3: O&R PBE ⇒ MWG weak PBE and Tirole PBE on the general associated game |
| [AgreementGeneral](ORPerfectBayesian/AgreementGeneral.lean) | 59 | §12.3: with one mover per history the general associated game agrees with the old one (histories, information sets, payoffs, beliefs, sequential equilibria); old Proposition 234.1 from the general one |
| [Examples](ORPerfectBayesian/Examples.lean) | 78 | §12.3: Example 234.3 (a)-(c), claims 12.3.j, k (each off-path belief from its own trembles); a PBE with suitable trembles is a sequential equilibrium |
| [NoReversal](ORPerfectBayesian/NoReversal.lean) | 44 | §12.3: the no-reversal refinement (claim 12.3.l), Example 236.1 (SE and PBE), claims 12.3.m, n |
| [Bargaining](ORPerfectBayesian/Bargaining.lean) | 90 | §12.3: Exercise 237.1 (two-period bargaining, a pure sequential equilibrium) |
| [Spence](ORPerfectBayesian/Spence.lean) | 51 | §§12.3.1, 12.4: claim 12.3.r, Example 237.2 (a)-(c) with MWG and Tirole bridges, Example 246.1 (a)-(c) |
| [SpenceSE](ORPerfectBayesian/SpenceSE.lean) | 42 | §12.3.1: Spence's model on finite grids (Definition 232.1), Exercise 238.1 (correction 14) |
| [ChainStore](ORPerfectBayesian/ChainStore.lean) | 82 | §12.3.2: Example 239.1 (the game and the pair), claims 12.3.t-af (corrections 15-21) |
| [ChainStorePBE](ORPerfectBayesian/ChainStorePBE.lean) | 23 | §12.3.2: Exercise 243.1 (the pair is a PBE), Example 239.1, claim 12.3.ac |
| [Refinements](ORPerfectBayesian/Refinements.lean) | 6 | §12.4: Example 244.1 (a)-(d), claim 12.4.c |
| [SigMixed](ORPerfectBayesian/SigMixed.lean) | 19 | §12.4: mixed strategies in two-type, two-message, two-response signaling games; PBE and SE reduce to scalar conditions |
| [BeerQuiche](ORPerfectBayesian/BeerQuiche.lean) | 24 | §12.4: Example 244.2 (Beer or Quiche, correction 23), claims 12.4.d, e |
| [PreTrial](ORPerfectBayesian/PreTrial.lean) | 22 | §12.4: Exercise 246.2 (a)-(c) (pre-trial negotiation, D1 criterion; corrections 25-26) |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
