# ORMachineGames

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 9, "Complexity Considerations in Repeated Games", pp. 163-175 (Notes p. 175):
machines that read only the opponent's action, their joint operation, the discounted payoff `Uᵢ`
and the complexity `c(M)` (number of states), the machine game of Definition 165.1 with
additive, lexicographic and payoff-only preferences, the folk theorem without complexity costs
(claim 9.2.b) and Examples 166.1-166.2 (§9.2); best responses to a finite machine as a
discounted Bellman problem with an optimal stationary policy, Lemmas 168.1 and 168.2, the
machines of Figure 169.1, Exercise 169.1 (three-player machine games), Lemma 170.1 (one-to-one
correspondence of the players' actions on an equilibrium path), the introductory and cycling
phases and Proposition 171.1, and equilibrium after every history (§9.3); the lexicographic
Prisoner's Dilemma (Figures 173.1 and 174.1, Exercises 173.1 and 173.2, claims 9.4.a-i) and the
repeated game with an extensive constituent game, with machines over terminal histories and its
unique equilibrium (Figure 174.2, Exercise 174.1) (§9.4).
The audit passed **351 theorems and 520 declarations across 7 modules**. Every numbered item and
exercise part is formalised, and no item is OPEN. Lemmas 168.2, 170.1 and Proposition 171.1
(with claims 9.3.k, l, n) are proved for finite action sets and then for arbitrary action sets
(the book's generality, compact action sets, §8.3), although the Derman step of the book's proof
fails there (`claim_9_3_b_printed_false`): the equilibrium machines use finitely many actions,
and the finite-action results are applied to the game restricted to them (module
`ArbitraryActions`). Claims 9.4.b and 9.4.f and Exercise
174.1 (b), which the book states without proof, are proved in general with explicit machines and
thresholds for δ (`claim_9_4_b`, `claim_9_4_f`, `exercise_174_1_b`). Verbal passages are listed
in the [source map](docs/source-map.md). Departures from the printed text are in
[corrections](docs/corrections.md): among them counterexamples to the Derman step for compact
action sets, to the set `Aⱼ(q)` as printed (the stage payoff lacks the factor `1 − δ`) and to the
"only if" of claim 9.3.c at off-path states; Proposition 171.1 as printed (without `ℓ ≥ 1`) is
trivially true and is proved with `1 ≤ ℓ < t*` and `c(Mᵢ*) = t* − 1`.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirement, no copies) project 07, `ORRepeatedGames` (O&R Chapter 8), through its module
`NashFolk`: the generic machines `Machine` (`Machine.state`, `Machine.act`,
`Machine.numStates`, `Machine.startAt`), the embedding `opponentMachine` of Chapter 9 machines
into Chapter 8 ones (`opponentMachine_act`, with `claim_8_4_d` showing it is not onto), the joint
run `runState`, `runPath`, `execProfile`, the repeated-game API (`RProfile`, `outcome`,
`discValue`, `discPayoff`, `discPrefers`, `discPayoff_head`, `IsNE`) and, for claim 9.2.b, the
Nash folk theorem's ingredients (`IsFeasible`, `IsStrictlyEnforceable`, `trigger`, `cyclePath`,
`periodic_disc_uniform`, `disc_deviation_nonpos` from the proof of `proposition_145_2`). Through
it come project 01, `ORStrategicGames` (`StrategicGame`, `IsNashEquilibrium`, `IsPreference`,
`Profile`, `prof2`), project 05, `ORPerfectInformation` (`seqPrefix`), project 02,
`ORMixedCorrelatedEvolutionary`, MWG Chapter 12, `MWGMarketPower` (`minimaxValue`, for the
minmax payoff of `pd5U`), project 03, `ORRationalizability`, MWG Chapters 10, 9, 8 and 7 and the
earlier MWG and Kreps chapters they require, and LeanEconomics. See
[third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [MachineGame](ORMachineGames/MachineGame.lean) | 34 | §9.1-§9.2: opponent-reading machines (`MMachine`), induced sequences (`mState`, `mPath`), `Uᵢ` (`payoffU`, `mgU`), finite machines and complexity (`FinMachine`, `complexity`), Definition 165.1 (printed clause equivalent to joint monotonicity), additive, lexicographic and payoff-only games, claims 9.2.a, e, Figure 166.1 (`pd5U`) |
| [Examples](ORMachineGames/Examples.lean) | 55 | §9.2: value-function bounds for discounted streams, Example 166.1 (grim, threshold `1/2` sharp), Example 166.2 (Figure 167.1, the four-state bound), claim 9.2.b (folk theorem with opponent-reading trigger machines) |
| [BestResponse](ORMachineGames/BestResponse.lean) | 51 | §9.3: the Bellman operator against a finite machine, claims 9.3.a-d (with counterexamples to the Derman step for compact action sets, to the printed `Aⱼ(q)` and to the printed "only if"), Lemmas 168.1, 168.2, Exercise 169.1 (`n`-player machine games) |
| [Structure](ORMachineGames/Structure.lean) | 64 | §9.3: Figure 169.1 and claims 9.3.e-j, Lemma 170.1, claim 9.3.k, the introductory and cycling phases (`cycleStart`, `cycleEnd`, `def_9_3_a`), claim 9.3.l, Proposition 171.1, claim 9.3.n (equilibrium after every history) |
| [Lexicographic](ORMachineGames/Lexicographic.lean) | 90 | §9.4: lexicographic equilibria from value functions, general cycle machines (`cyc_isNE_sym`), Figure 173.1, Exercises 173.1 (a), (b), 173.2, Figure 174.1, claims 9.4.a-i (9.4.b, f in general) |
| [ExtensiveConstituent](ORMachineGames/ExtensiveConstituent.lean) | 31 | §9.4: Figure 174.2, claim 9.4.j, Exercise 174.1 (a), (b) (every sequence), (c) (machines over terminal histories, unique equilibrium) |
| [ArbitraryActions](ORMachineGames/ArbitraryActions.lean) | 26 | §9.3 for arbitrary action sets: restriction to the actions the machines use (`arbRestrict`, `arbExt`, `arb_sim`), a finite machine game in which an undominated profile is an equilibrium (`arbGame`, `arb_reduce`), Lemma 168.2 (bounded payoffs, truncated deviations), Lemma 170.1, Proposition 171.1, claims 9.3.k, l, n (`_arbitrary`), instance with actions `ℝ` |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
