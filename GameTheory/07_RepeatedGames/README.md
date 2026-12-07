# ORRepeatedGames

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 8, "Repeated Games", pp. 133-161 (chapter body pp. 133-160, Notes pp. 160-161):
the discounting, limit of means and overtaking criteria on payoff streams, the infinitely
repeated game of Definition 137.1 as an extensive game with simultaneous moves of project 05,
and its Nash and subgame perfect equilibria for each criterion (§8.1-§8.3); strategies as
machines, Examples 141.1-141.3 and Exercise 143.1 (§8.4); minmax payoffs, enforceability,
feasible payoffs as cycles and the Nash folk theorems (Propositions 144.1, 144.3, 145.2) (§8.5);
the perfect folk theorems for the limit of means (Proposition 146.2), the overtaking criterion
(Proposition 149.1) and discounting (Proposition 151.1), the first two with full proofs of what
the book leaves to the reader, handling deviations in infinitely many periods (§8.6-§8.8); the
one-deviation property for discounting (Lemma 153.1), closedness of the subgame perfect
equilibrium payoff set (Lemma 153.3, compact action sets) and Abreu's simple strategies
(Proposition 154.1) (§8.9); and finitely repeated games: the last-period argument
(Proposition 155.1), the Nash folk theorem (Proposition 156.1, Exercise 157.1), unique Nash
payoffs (Proposition 157.2), the example of Figure 158.1 and Benoît and Krishna's perfect folk
theorem (Proposition 160.1, stated without proof in the book, proved here in full through a
corrected version of the three-stage sketch of pp. 159-160) (§8.10).
The audit passed **570 theorems and 780 declarations across 10 modules**. Every numbered item and
exercise part is formalised; nothing is OPEN (Lemma 153.3 is proved for compact action sets
with continuous payoffs via outcome paths, the book's diagonal proof having a gap for infinite
ones). Verbal passages are listed in the [source map](docs/source-map.md). Departures
from the printed text are in [corrections](docs/corrections.md): among them counterexamples to
claim 8.5.g (Nash equilibrium payoffs of the limit of means game with irrational weights), to
the limit of means and overtaking criteria being preference relations, to Exercise 143.1 without
two distinct actions, and to the existence of the minimal payoffs `m(i)` of §8.9 (no subgame
perfect equilibrium in repeated Matching Pennies for `δ < 1/2`); the three-stage sketch of
claim 8.10.m is not an equilibrium as printed and is corrected.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirements, no copies):

- project 05, `ORPerfectInformation` (O&R Chapter 6): `SimultaneousGameForm`,
  `SimultaneousGame`, `outcomeFrom`, `IsNashEquilibrium`, `IsSubgamePerfect`,
  `IsInfiniteHistory` and the finite-horizon one deviation property
  `SimultaneousGame.exercise_103_3_1`, for the bridges `definition_137_1`,
  `isNE_disc_iff_isNashEquilibrium`, `isSPE_disc_iff_isSubgamePerfect`, `def_8_10_a`,
  `isFinSPE_iff_isSubgamePerfect`; through it project 01, `ORStrategicGames` (`StrategicGame`,
  `IsPreference`, `bestResponse`, the Prisoner's Dilemma `prisonersDilemma` with `example_16_2`,
  `example_16_2_dominance`, `claim_2_3_c`), and MWG Chapter 9, `MWGDynamicGames`, whose
  `OneShotDeviation` supplies `osValue`, `osPlay` and `oneShot_deviation_principle_discounted_iff`
  (Lemma 153.1, `lemma_153_1_value`) and whose `Repeated` supplies `proposition_9_B_4_instance`
  (the MWG cross-check `claim_8_2_c_mwg`, imported directly by `FinitelyRepeated`);
- project 02, `ORMixedCorrelatedEvolutionary` (O&R Chapter 3): `MixedStrategy`, for the mixed
  minmax of claim 8.5.f (`mixedMinmax`, `claim_8_5_f`);
- MWG Chapter 12, `MWGMarketPower`: `IsRepeatedSPNE` (the bridge
  `isSPE_disc_iff_isRepeatedSPNE`), `minimaxValue`, `bestReplyValue` (O&R's minmax payoff,
  `def_8_5_b`), `minimax_le_spne_value` (`minimax_le_discPayoff`, Proposition 144.1 at every
  history) and the two-player `folk_theorem` (the cross-check `proposition_145_2_mwg`).

Through these come project 03 (`ORRationalizability`), MWG Chapters 10, 8 and 7 and the earlier
MWG and Kreps chapters they require, and LeanEconomics. See
[third-party notices](THIRD_PARTY_NOTICES.md).

The machines of §8.4 (`Machine Q I O`, a Moore machine with any input and output alphabets, with
`Machine.state`, `Machine.act`, `Machine.Executes`, `Machine.numStates`, `Machine.comap`,
`Machine.startAt`) are written for reuse by project 08 (O&R Chapter 9, complexity
considerations in repeated games): Chapter 9's machines, whose transitions read only the
opponent's action, embed through `opponentMachine` (`opponentMachine_act`,
`opponentMachine_executes`). The repeated-game API (`RHist`, `RStrategy`, `play`, `pathFrom`,
`outcome`, `stream`, `IsNE`, `IsSPE` for any criterion, `discValue`, `cont`) and the
finite-horizon API (`finVal`, `finPayoff`, `IsFinNE`, `IsFinSPE`, `isFinSPE_iff_oneShot`) are
likewise intended for later projects.

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Criteria](ORRepeatedGames/Criteria.lean) | 79 | §8.3: payoff-based preferences, weak separability, discounting (`discPrefers`, `discPayoff`), limit of means (`lomPrefers`, `HasLoMPayoff`, the book's `liminf` form), overtaking (`overtakes`), claims 8.3.c-s, u (limit of means and overtaking are not transitive) |
| [RepeatedGame](ORRepeatedGames/RepeatedGame.lean) | 57 | §8.1-§8.3: histories, strategies, outcome paths, `IsNE`/`IsSPE` for any criterion, Definition 137.1 (`RepeatedGameData`) and the project 05 bridges, continuations (claim 8.9.d), the MWG bridge `isSPE_disc_iff_isRepeatedSPNE`, the Prisoner's Dilemma and `G₂` (Figures 134.1, 146.1), claims 8.1.a, 8.3.b, x, Exercise 139.1 |
| [Machines](ORRepeatedGames/Machines.lean) | 37 | §8.4: generic machines, their joint operation, Examples 141.1-141.3 (grim, `M₁`, `M₂`, Figure 142.2), claims 8.4.c-i (eventual periodicity), Exercise 143.1 (corrected) |
| [NashFolk](ORRepeatedGames/NashFolk.lean) | 72 | §8.5: minmax payoffs, enforceability, punishments, feasibility as cycles (claim 8.5.a), Proposition 144.1, Exercise 144.2, the trigger profile, Proposition 144.3, Exercise 145.1, Proposition 145.2, claims 8.5.e-k (8.5.g false as printed), Exercise 146.1 |
| [PerfectFolkLimitOfMeans](ORRepeatedGames/PerfectFolkLimitOfMeans.lean) | 61 | §8.6: the block-averaging lemma, the machine of Proposition 146.2 and its subgame perfection, claims 8.2.b, 8.5.h, 8.6.b-g, Exercise 148.1 [a], [b] (long-lived and short-lived players) |
| [PerfectFolkOvertaking](ORRepeatedGames/PerfectFolkOvertaking.lean) | 34 | §8.7: the machine of Proposition 149.1 (`Norm`, `P(j, t)`), the potential argument for arbitrary deviations, claims 8.7.b, c, Proposition 149.1 |
| [PerfectFolkDiscounting](ORRepeatedGames/PerfectFolkDiscounting.lean) | 69 | §8.8-§8.9: Lemma 153.1 and Exercise 153.2, the reward machine of Proposition 151.1, claims 8.1.b, 8.2.b (discounting), 8.8.c, 8.9.a, Exercise 152.1 [a]-[c], notes claim (b) |
| [PenalCodes](ORRepeatedGames/PenalCodes.lean) | 50 | §8.9: Lemma 153.3 (finite action sets: compactness of the SPE set; compact action sets: outcome paths and penal codes), claims 8.9.b, c (with the no-SPE counterexample), Proposition 154.1 (Abreu's simple strategies) |
| [FinitelyRepeated](ORRepeatedGames/FinitelyRepeated.lean) | 69 | §8.10 and Notes: the T-period game, its one deviation property and project 05 bridge, Propositions 155.1, 156.1, 157.2, Exercise 157.1, Figure 158.1, claims 8.2.a, c, 8.10.b-k |
| [FinitePerfectFolk](ORRepeatedGames/FinitePerfectFolk.lean) | 42 | §8.10.3: the three-stage machine, claims 8.10.l, m, Proposition 160.1 (Benoît-Krishna) with an instance of all its hypotheses |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
