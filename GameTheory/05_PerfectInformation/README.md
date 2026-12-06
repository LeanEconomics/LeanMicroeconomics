# ORPerfectInformation

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 6, "Extensive Games with Perfect Information", pp. 89-115 (chapter body
pp. 89-114, Notes pp. 114-115): extensive games with perfect information in O&R's own form
(Definition 89.1: histories as lists in book order, infinite histories as sequences, a player
function, preference relations over terminal histories, with payoff representations),
strategies, outcomes, Nash equilibrium, strategic and reduced strategic forms (Definitions 92.1,
93.1, 94.1, 95.1, Examples 91.1, 95.2, 96.1, Exercise 94.2) (§6.1); subgames and subgame perfect
equilibrium (Definitions 97.1, 97.2), the Stackelberg example (Example 97.3, Exercise 98.1), the
one deviation property for finite horizon games with any action sets (Lemma 98.2, Exercise
99.1), Kuhn's theorem (Proposition 99.2, directly and through a bridge to MWG Chapter 9), its
limits (Exercise 100.1), the no-indifference results, deletion of subgames and the armies game
(Exercises 100.2-101.3) and chess in abstract form (§6.2); chance moves (Exercise 102.1, false as
printed for arbitrary preferences over lotteries, proved for expected payoffs) and simultaneous
moves (Exercises 103.1-103.3) (§6.3); the interpretation of a strategy (§6.4); the chain-store
game and the centipede game as a family of games, with Exercise 108.1 (§6.5); and O&R's
iterated elimination of weakly dominated actions (project 03: domination by mixed strategies):
backward induction versus elimination (through MWG's Exercise 9.D.1 and a pure-to-mixed bridge),
Figures 109.1 and 110.1, forward induction in Examples 110.1 and 111.1 and Exercises 114.1 and
114.2, with every order of elimination covered where the tables allow (§6.6).
The audit passed **862 theorems and 1247 declarations across 10 modules**. Every numbered item and
exercise part is formalised, with nothing OPEN (that every order of elimination in Exercise
114.1 [1] ends with the same outcome is proved through a kernel-checked certificate);
verbal passages are listed in the [source map](docs/source-map.md). Departures from the printed
text are in [corrections](docs/corrections.md): among them counterexamples to Exercise 102.1 [1]
and [2] as printed, to Example 97.3 (a) and (c) without their unstated hypotheses, to the note
after Definition 95.1 for infinitely many players and to the parenthesis of p. 108 (corrected
through Lemma 60.1), the gap in
the book's "finite horizon", and the centipede game as a family of games.

The core definitions — `ExtensiveGameForm` (with `Strategy`, `outcome`, `outcomeFrom`,
`subform`, `HasFiniteHorizon`), `ExtensiveGame` (with `IsNashEquilibrium`, `IsSubgamePerfect`,
`strategicForm`, `IsPayoffRep`), `ChanceGame` and `SimultaneousGameForm`/`SimultaneousGame` —
make no finiteness assumption and are intended for the later O&R projects (bargaining, repeated
games, imperfect information).

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirements, no copies) project 01, `ORStrategicGames` (O&R Chapters 1-2: `StrategicGame`,
`IsNashEquilibrium`, `IsPreference`, `proposition_22_2_b_pref`), project 03,
`ORRationalizability` (O&R Chapter 4: `IsWeaklyDominated`, `IsWeaklyDominatedIn`,
`IsIEWDAStep`, `IsIEWDATerminal`, `SurvivesIEWDAFamily`, `lemma_60_1`, `claim_4_3_b`, the
two-player table lemmas; through it project 02, `ORMixedCorrelatedEvolutionary`), and MWG
Chapter 9,
`MWGDynamicGames` (`exists_backwardInduction`, `isSPNE_iff_oneShotOptimal`, the strict
backward-induction uniqueness `eq_dirac_of_strict_bi`, `proposition_9_B_2`, `exercise_9_D_1`
with `WDDeletionStep`), and through them MWG Chapters 8 and 7 (`MWGSimultaneousMoveGames`, used
for `WDStep2`/`WDTerminal2`; `MWGNoncooperativeGames`, the finite trees
`ExtensiveForm`), the earlier MWG and Kreps chapters they require and LeanEconomics. See
[third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ExtensiveGame](ORPerfectInformation/ExtensiveGame.lean) | 91 | §6.1-§6.2 definitions: Definition 89.1 (game forms, histories, finite and infinite, terminal histories, player function, preferences, payoff representations), Definitions 92.1, 93.1, 94.1, 97.1, 97.2, claims 6.1 (b)-(e), (j), (l), 6.2 (a), (b) |
| [StrategicForm](ORPerfectInformation/StrategicForm.lean) | 100 | §6.1: tools for concrete games, Example 91.1, strategies of Figures 91.1 and 93.1, reduced strategies, Definition 95.1, Figure 96.1, Examples 95.2 and 96.1, Exercise 94.2 [1]-[2], claims 6.1 (f), (h), (i), (m)-(u) |
| [FiniteBridge](ORPerfectInformation/FiniteBridge.lean) | 51 | The bridge from finite O&R games to MWG's finite trees (histories reversed): subgame perfection, one-shot optimality, backward induction, uniqueness, iterated weak dominance |
| [SubgamePerfect](ORPerfectInformation/SubgamePerfect.lean) | 63 | §6.2: Lemma 98.2, Proposition 99.2, Example 97.3 (a)-(c), Exercises 98.1, 99.1, 100.1 [1]-[2], claims 6.1 (u), 6.2 (c), (e), (f), (h), (j), (k) |
| [SPEExercises](ORPerfectInformation/SPEExercises.lean) | 66 | §6.2: Exercises 100.2 [1]-[2], 101.1, 101.2, 101.3 (armies), claim 6.2 (l) |
| [Extensions](ORPerfectInformation/Extensions.lean) | 136 | §6.3-§6.4: chance moves (claim 6.3 (b), Exercise 102.1 [1]-[2] printed false and corrected), simultaneous moves (claim 6.3 (c), Exercises 103.1, 103.2, 103.3 [1]-[2]), claims 6.4 (a), (c), cheap talk (claim 6.6 (n)) |
| [NotableGames](ORPerfectInformation/NotableGames.lean) | 111 | §6.5: the chain-store game (Figure 105.1, claims 6.5 (b)-(e)), the centipede game family (Figure 107.1, claims 6.5 (g)-(k)), Exercise 108.1 |
| [IteratedDominance](ORPerfectInformation/IteratedDominance.lean) | 82 | §6.6: O&R's iterated elimination (project 03) with pure-to-mixed bridges, best-reply certificates and every-order tools, claims 6.6 (a)-(h), (j)-(l), Figures 109.1, 110.1, 111.1, 112.1, Examples 110.1 and 111.1, Exercises 114.1 [1]-[2] and 114.2 |
| [B114Certificate](ORPerfectInformation/B114Certificate.lean) | 133 | §6.6, Exercise 114.1: data and a Boolean checker for every order of elimination (3648 listed states as bitmasks, one full-support best-reply belief per action), kernel-checked by `decide +kernel` in 131 chunks (about 3 minutes) |
| [IteratedDominanceOrders](ORPerfectInformation/IteratedDominanceOrders.lean) | 29 | §6.6: soundness of that checker for O&R's procedure (mixed dominators, any set per stage); Exercise 114.1 [1] for every order: `exercise_114_1_1_every_order`, `exercise_114_1_1_every_order_outcome` |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
