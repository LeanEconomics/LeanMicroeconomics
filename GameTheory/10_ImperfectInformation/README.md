# ORImperfectInformation

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 11, "Extensive Games with Imperfect Information", pp. 199-218 (Notes pp.
217-218): finite extensive games with imperfect information (Definition 200.1), Example 202.1,
pure strategies (Definition 203.1), experience records (Exercise 203.2) and perfect recall
(Definition 203.3), with a bridge to MWG's extensive forms under which O&R's perfect recall is
exactly MWG's `PerfectRecall` (§11.1); the four principles of equivalence (inflation-deflation,
addition of a superfluous move, coalescing of moves, interchange of moves) as relations, each
proved to preserve the reduced strategic form, the book's games `Γ₁`-`Γ₅` and Figure 204.1, and
Exercise 208.1 (§11.2); the framing example of Figure 212.1 (§11.3); mixed and behavioral
strategies (Definition 212.1), outcomes and outcome equivalence, Kuhn's theorem (Proposition
214.1, through MWG's `kuhn_theorem`), the counterexamples of Figures 214.1 and 215.1 and
Exercise 216.1 (§11.4); Nash equilibrium in mixed and behavioral strategies, their equivalence
under perfect recall and its failure in Figure 214.1, and Exercises 217.1-217.3 (§11.5).
The audit passed **531 theorems and 963 declarations across 12 modules**. Every numbered item
and exercise subpart is formalised; of the 51 unnumbered claims 46 are formalised, 4 are verbal
and 1 is OPEN in part: Thompson's converse (claim 11.2.o) is false as formalised when chance
moves are allowed (`claim_11_2_o_printed_false`), and its version without chance moves
(`ThompsonConverseNoChance`) is not proved. Claim 11.2.n (Exercise 208.1 (b) with chance moves)
is false as printed (`claim_11_2_n_printed_false`, `claim_11_2_n`), and the chain of Figures
210.1/211.1 is formalised in ten steps (`claim_11_2_p`); see the [source map](docs/source-map.md).
Departures from the printed text are in [corrections](docs/corrections.md): Exercise 217.2 (a)
is false as printed when the split information set contains a history and a continuation of it
(`exercise_217_2_a_printed_false`), and is proved without such absent-mindedness
(`ImperfectGameForm.exercise_217_2_a`); the payoff weights for Figure 214.1 on p. 216 are
misprinted (`fig214_1_payoff_weights_printed_false`, corrected `fig214_1_behavPayoff`); the
experience record `X₁((L, A))` on p. 203 is misprinted (`claim_11_1_f`); inflation-deflation,
superfluous moves at chance histories and interchange of moves need explicit hypotheses
(`IsInflation`, `IsSuperfluous`, `IsInterchange`).

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirements, no copies) project 05, `ORPerfectInformation` (O&R Chapter 6: `ExtensiveGameForm`,
`ChanceGameForm` and outcome lotteries, the reduced strategic form `reducedForm`, and the finite
bridge `toMWG`), and through it MWG Chapter 7, `MWGNoncooperativeGames` (`ExtensiveForm`,
`PerfectRecall`, mixed and behavior strategies, `kuhn_theorem`), and MWG Chapter 8,
`MWGSimultaneousMoveGames` (`IsMixedNash`, `isBestResponse_iff_support`, existence of mixed
equilibria); and project 02, `ORMixedCorrelatedEvolutionary` (O&R Chapter 3: its finite
two-player examples, used for the framing example), and through it project 01,
`ORStrategicGames` (the mixed extension `mixedExt`, maxminimizers `IsMaxminimizer₁`,
`securityLevel₁`). The other O&R, MWG and Kreps chapter
projects these require, and LeanEconomics, come in transitively. See
[third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](ORImperfectInformation/Basic.lean) | 31 | §11.1: Definition 200.1 (`ImperfectGameForm`, `ImperfectGame`), Example 202.1, Definition 203.1, claims 11.1.a-c, e-j (Figures 202.1, 203.1, 214.1), strategic form and outcome lotteries |
| [Recall](ORImperfectInformation/Recall.lean) | 56 | §11.1: Exercise 203.2 (experience records), Definition 203.3, perfect recall characterised, claim 11.4.f; the bridge to MWG `ExtensiveForm` (strategies, perfect recall ⇔ MWG `PerfectRecall`, Kuhn through the bridge) |
| [Equivalence](ORImperfectInformation/Equivalence.lean) | 77 | §11.2: labelled game forms, same reduced strategic form, the simulation engine, the four principles (claims 11.2.b, d, f, h) and their preservation of the reduced strategic form (claims 11.2.j-m), `Equivalent`, `ThompsonConverse` (claim 11.2.o) |
| [EquivalenceExamples](ORImperfectInformation/EquivalenceExamples.lean) | 45 | §11.2: Figure 204.1 and the games `Γ₁`-`Γ₅` (claims 11.2.a, c, e, g, i), Exercise 208.1 (a), (b) |
| [EquivalenceClosure](ORImperfectInformation/EquivalenceClosure.lean) | 26 | §11.2: Exercise 208.1(b) fails with chance moves (claim 11.2.n), no principle creates or removes a chance move, Thompson's converse fails with chance moves (claim 11.2.o), `ThompsonConverseNoChance` (OPEN) |
| [EquivalenceChain](ORImperfectInformation/EquivalenceChain.lean) | 28 | §11.2: the chain of transformations of Figures 210.1 and 211.1 (claim 11.2.p) |
| [Framing](ORImperfectInformation/Framing.lean) | 29 | §11.3: Figure 212.1 (top, middle and strategic games), claims 11.3.a-d (superfluous move, maxminimizers in each frame) |
| [MixedBehavioral](ORImperfectInformation/MixedBehavioral.lean) | 55 | §11.4: Definition 212.1 (MWG bridge), outcomes of mixed and behavioral profiles, outcome equivalence, claims 11.4.b-g, i-k, Proposition 214.1 (Kuhn, via MWG) |
| [MixedBehavioralExamples](ORImperfectInformation/MixedBehavioralExamples.lean) | 61 | §11.4: claim 11.4.a, Figures 214.1 and 215.1 (claims 11.4.h, l), Exercise 216.1 with uniqueness, the corrected payoff of Figure 214.1 |
| [Nash](ORImperfectInformation/Nash.lean) | 17 | §11.5: mixed and behavioral Nash equilibrium (claims 11.5.a-c, MWG bridge), equivalence under perfect recall (claim 11.5.d), existence, Figure 214.1 (claims 11.5.e, f) |
| [NashSplit](ORImperfectInformation/NashSplit.lean) | 41 | §11.5: Exercise 217.2 (a) corrected, its printed form false, the general refinement result, Exercise 217.2 (b) |
| [NashExercises](ORImperfectInformation/NashExercises.lean) | 65 | §11.5: Exercise 217.1 (a), (b) (Figure 217.1), Exercise 217.3 (a), (b) (the card game, unique equilibrium in behavioral and mixed strategies) |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
