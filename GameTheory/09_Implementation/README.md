# ORImplementation

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 10, "Implementation Theory", pp. 177-196 (Notes pp. 195-196): choice rules,
strategic and extensive game forms, environments, solution concepts, `S`-implementation and
truthful `S`-implementation (Definitions 179.1, 179.2, bridged to MWG's full Nash
implementation) (§10.1-§10.2); dominant strategy equilibrium (Definition 181.1), the revelation
principle for DSE (Lemma 181.4), the Gibbard-Satterthwaite theorem (Proposition 181.2, Lemma
182.2) for weak orders and set-valued rules, Exercises 182.1 and 183.1, the Clarke-Groves
environment, the Groves mechanism (184.1), Proposition 184.2 and the Green-Laffont Exercise
185.1 (§10.3); the revelation principle for Nash implementation (Lemma 185.2), monotonicity and
no veto power, Proposition 186.2, Maskin's Proposition 187.2 with Repullo's game form for
arbitrary `P` and set-valued rules, Muller-Satterthwaite (claim 10.4.k), Solomon's problem
(Examples 186.3 and 190.1), the Yes/No and name-and-number game forms of Example 189.1 and
Exercise 191.1 (§10.4); Example 191.2, lotteries with fines (192.1), virtual SPE-implementation
and Proposition 193.1 with the full multi-stage game form of its proof (§10.5).
The audit passed **342 theorems and 588 declarations across 9 modules**. Every numbered item,
both parts of Lemma 181.4 and all 42 unnumbered claims are formalised; no item is OPEN. Verbal
passages and the cited results of the Notes are listed in the [source map](docs/source-map.md).
Departures from the printed text are in [corrections](docs/corrections.md): Lemma 181.4,
Proposition 181.2 and Lemma 185.2 need nonempty values (counterexamples
`lemma_181_4_a_printed_false`, `proposition_181_2_printed_false`, `lemma_185_2_printed_false`);
"any selection is strategy-proof" in the proof of 181.2 is false
(`claim_10_3_h_printed_false`, repaired by product selections); Exercise 185.1 is false in the
literal Definition 179.2 reading (`exercise_185_1_printed_false`); the strict inequality in the
proof of 187.2 and both parts of Example 189.1 fail as printed (`claim_10_4_i_printed_false`,
`example_189_1_printed_false`, `example_189_1_ii_printed_false`); and claim 10.5.c and
Proposition 193.1 need that no two members of `U` are positive affine transformations of each
other (`claim_10_5_c_printed_false`, `proposition_193_1_printed_false`); with the stage-`K + 1`
lotteries replaced by consequences with fines, Proposition 193.1 holds under the sharp
hypothesis that no two distinct members of `U` differ by a constant
(`proposition_193_1_sharp`), and this characterises the sets `U` on which every choice function
is virtually SPE-implementable (`proposition_193_1_sharp_converse`, `proposition_193_1_iff`).

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirements, no copies) project 05, `ORPerfectInformation` (O&R Chapter 6: extensive games
with perfect information, subgame perfect equilibrium, for the extensive game forms of §10.5),
and through it project 01, `ORStrategicGames` (O&R Chapters 1-2: `StrategicGame`,
`IsNashEquilibrium`, weakly dominant actions); and Tirole Chapter 11, `TIOGameTheoryManual`
(the Groves utility of Exercise 11.3, for Proposition 184.2), and through it MWG Chapter 23,
`MWGMechanismDesign` (full Nash implementation, Maskin's theorem and Proposition 23.BB.1,
dominant strategy implementation, Groves and Green-Laffont, Propositions 23.C.4 and 23.C.5),
and MWG Chapter 21, `MWGSocialChoice` (Muller-Satterthwaite, Proposition 21.E.1, and the
Gibbard-Satterthwaite core, Proposition 21.E.2). The
other O&R, MWG, Tirole and Kreps chapter projects these require, and LeanEconomics, come in
transitively. See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](ORImplementation/Basic.lean) | 37 | §10.1-§10.3: choice rules and functions, strategic and extensive game forms, environments, solution concepts (`dse`, `nash`, `spe`), Definitions 179.1, 179.2 (MWG full-implementation bridge), claims 10.1.a, 10.2.a-e, Definition 181.1 (MWG DSE bridge), claims 10.3.a-c (dictatorial rules) |
| [RevelationDSE](ORImplementation/RevelationDSE.lean) | 19 | §10.3: Lemma 181.4 (a), (b) with nonempty values and counterexamples, claims 10.3.d-g, Exercises 182.1 and 183.1 |
| [GibbardSatterthwaite](ORImplementation/GibbardSatterthwaite.lean) | 30 | §10.3: Lemma 182.2 (via MWG Proposition 21.E.2, extended to weak orders), claim 10.3.h (product selections; printed claim false), Proposition 181.2 with nonempty values, its counterexample and instance |
| [Groves](ORImplementation/Groves.lean) | 45 | §10.3: the Clarke-Groves environment, the Groves mechanism (184.1), claims 10.3.i-l, Proposition 184.2 (own-type, literal and Definition 179.1 readings; MWG and Tirole bridges), Exercise 185.1 (via MWG Proposition 23.C.5; literal reading false) |
| [NashImplementation](ORImplementation/NashImplementation.lean) | 30 | §10.4: Lemma 185.2 with nonempty values and counterexample, claims 10.4.a, b, d-g, Definitions 186.1, 187.1 (MWG bridges), Proposition 186.2, Example 186.3 |
| [Maskin](ORImplementation/Maskin.lean) | 21 | §10.4: Repullo's game form, claims 10.4.h-j (10.4.i weak, printed strict form false), Proposition 187.2 (MWG bridge), claim 10.4.c (constructed counterexample), claims 10.4.k, l (Muller-Satterthwaite) |
| [NashExamples](ORImplementation/NashExamples.lean) | 37 | §10.4: Example 189.1 (Yes/No and name-and-number game forms, corrected (i) and (ii), counterexamples), claim 10.4.m, Example 190.1 (Figure 190.1, every `ε > 0`), claims 10.4.n-o, Exercise 191.1 |
| [SPEImplementation](ORImplementation/SPEImplementation.lean) | 39 | §10.5: Example 191.2 (Figure 191.1, unique SPE), finitely supported lotteries, (192.1) and claims 10.5.a-d (10.5.c corrected, printed form false) |
| [VirtualSPE](ORImplementation/VirtualSPE.lean) | 84 | §10.5: the multi-stage game form of the proof of Proposition 193.1, claims 10.5.e-k (truthful announcements by backward induction over all histories, unique SPE), Proposition 193.1 corrected, its counterexample and instance; the sharp version with fines (no two members differ by a constant), its converse and the characterisation |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
