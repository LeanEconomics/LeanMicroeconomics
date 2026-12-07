# ORCore

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 13, "The Core" (pp. 257-275), with the Notes (pp. 274-275). Coalitional games with
transferable payoff (Definition 257.1) on a finite player set in a universe, cohesiveness and
superadditivity (Definition 258.1), the core (Definition 258.2) and its description by linear
inequalities, Examples 259.1, 259.2, 260.1 and 260.3 and Exercises 259.3, 260.2, 260.4, 261.1,
261.2 and 261.3; balanced games and the Bondareva-Shapley theorem (Proposition 262.1), the
book's separation argument (263.1) in corrected form and Exercise 263.2; markets with
transferable payoff, the worth (264.1), Proposition 264.2, Example 265.1, Exercise 265.2,
competitive equilibria of markets, Proposition 267.1 and Exercises 267.2 and 268.1; coalitional
games without transferable payoff (Definitions 268.2 and 268.3) and the embedding of TU games;
exchange economies, their cores and competitive equilibria, Proposition 272.1, equal treatment
in replica economies (Lemma 272.2), the Debreu-Scarf theorem (Proposition 273.1) and Exercise
274.1 for every k. The audit passed **280 theorems and 430 declarations across 11
modules**. Every numbered item and exercise subpart is formalised; verbal, graphical and cited
items are listed as such in the [source map](docs/source-map.md), and two items are OPEN:
Scarf's NTU nonemptiness theorem, which the book cites without stating its conditions
(claim 13.5 d), and the Arrow-Hahn existence theorem in its general form (claim 13.6 b; proved
when every endowment is ≫ 0, and with only Σω ≫ 0 for strongly monotone preferences and for
indecomposable economies with strong monotonicity in desired goods). Departures from the printed text are in [corrections](docs/corrections.md):
among them the strict separation (263.1) (`claim_13_3_e_core`), the uniqueness claim of p. 266
(`claim_13_4_e_printed_false`), "every market with transferable payoff has a competitive
equilibrium" (`claim_13_4_h_printed_false`), Exercise 267.2 (`exercise_267_2_printed_false`)
and equal treatment in every competitive equilibrium of kE (`claim_13_6_p_printed_false`).

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirements, no copies) MWG Chapter 18, `MWGCoreFoundations` (the TU core `tuCore`, the NTU
game `NTUGame` and `ntuCore`, balanced games and the Bondareva-Shapley theorem
`isBalanced_of_core`/`core_nonempty_of_isBalanced`, convex games and marginal vectors
`marginal_vector_mem_core`, the glove game `example_18_AA_7_core`, the core of an economy
`CoreEconomy`, its replicas, equal treatment `proposition_18_B_2` and the Debreu-Scarf theorem
`proposition_18_B_3`), with MWG Chapter 16's `WelfareTheorems.Appendix` reached transitively,
and MWG Chapter 17, `MWGPositiveEquilibriumTheory` (existence of Walrasian equilibrium
`footnote_17_BB_82`, `proposition_17_C_1_economy`, the quasiequilibrium theorem
`proposition_17_BB_2` and `exercise_17_BB_2`). See
[third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](ORCore/Basic.lean) | 31 | §13.1-13.2, §13.5: Definitions 257.1, 258.1, 258.2, 268.2, 268.3, claims 13.1 a, 13.2 a-b, 13.5 a-c, bridges to MWG's `tuCore` and `ntuCore` |
| [Examples](ORCore/Examples.lean) | 20 | §13.2: Examples 259.1, 259.2, 260.1 (with MWG's glove game), 260.3, Exercises 259.3 and 260.2 |
| [Exercises13_2](ORCore/Exercises13_2.lean) | 19 | §13.2: Exercises 260.4 (convex games), 261.1 (simple games), 261.2 (zerosum games), 261.3 (pollute the lake) |
| [Balanced](ORCore/Balanced.lean) | 23 | §13.3: balanced collections and games, bridge to MWG's generalised partitions, Proposition 262.1, the separation argument (263.1) (correction 9), Exercise 263.2 |
| [Market](ORCore/Market.lean) | 25 | §13.4.1-13.4.2: markets with transferable payoff, (264.1), claim 13.4 a, Proposition 264.2, Example 265.1, Exercise 265.2 |
| [MarketEquilibrium](ORCore/MarketEquilibrium.lean) | 38 | §13.4.3: claims 13.4 c-h, competitive equilibrium of a market, Proposition 267.1, Exercise 267.2 (corrections 13-16) |
| [ReplicatedMarket](ORCore/ReplicatedMarket.lean) | 12 | §13.4.3: Exercise 268.1 (indivisible inputs, correction 17) |
| [Exchange](ORCore/Exchange.lean) | 47 | §13.6.1-13.6.2: exchange economies, competitive equilibrium (claims 13.6 b, d), the game of an economy, Proposition 272.1, replicas, bridges to MWG 18.B |
| [Replica](ORCore/Replica.lean) | 24 | §13.6.2: Lemma 272.2, claims 13.6 m-q, Proposition 273.1 (Debreu-Scarf) |
| [Exercise274](ORCore/Exercise274.lean) | 32 | §13.6.2: Exercise 274.1 for every k, claims 13.6 k and p (correction 23) |
| [ExchangeExistence](ORCore/ExchangeExistence.lean) | 9 | §13.6.1: claim 13.6 b with only Σω ≫ 0, for strongly monotone preferences and for indecomposable economies (MWG 17.BB.2), with instances |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
