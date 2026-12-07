# ORStableSetsNucleolus

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 14, "Stable Sets, the Bargaining Set, and the Shapley Value", Sections 14.1-14.3
(pp. 277-289; the Shapley value, §14.4, is not part of this project), with the sentences of the
Notes (pp. 297-298) on these sections. Imputations, domination and the excess; the core as the
undominated imputations (claims 14.2 a-b); stable sets (Definition 279.1, Proposition 279.2,
Example 279.3, Exercises 280.1-280.5, including the complete classification of the stable sets
of Exercise 280.3 and the abstract stable sets of a two-agent exchange economy); the bargaining
set (Definition 282.1, Examples 282.2 and 282.3, Exercise 283.1, and an NTU version); the kernel
(Definition 284.1, Lemma 285.1, Examples 285.2 and 285.3); the nucleolus, defined by objections
and counterobjections (Definition 286.1) and shown equal to the set of lexicographic minimisers
of the sorted excess vector (Lemma 286.2), Lemma 287.1, equation (288.2), nonemptiness and
uniqueness (Propositions 288.1 and 288.4, Corollary 288.3) and Exercises 289.1 and 289.2. The
audit passed **343 theorems and 435 declarations across 12 modules**. Every numbered item and
exercise subpart is formalised; verbal, graphical and cited items are listed as such in the
[source map](docs/source-map.md). Lucas's ten-player game without a stable set, which the book
cites (claim 14.2 e), is formalised from Lucas's proof (RAND RM-5543 = Trans. AMS 137, 1969):
`claim_14_2_e` for its superadditive (Gillies) cover and `claim_14_2_e_printed` for the printed
game; no item is OPEN. Exercise 289.2 (Peleg's theorem) is proved in general for
a positive quota, including its least core step (`wm_leastCoreUnique`).
Departures from the printed text are in [corrections](docs/corrections.md): among them the
reversed inequality in the proof of Lemma 287.1, the non sequitur in the proof of Lemma 286.2,
the internal stability needed in the proof of Proposition 279.2 (b), and the nonempty
imputation set needed by Propositions 288.1 and 288.4 and Corollary 288.3
(`proposition_288_1_printed_false`, `corollary_288_3_printed_false`,
`proposition_288_4_printed_false`), Exercise 289.2 with `w(N) = 0`
(`exercise_289_2_printed_false`) and claim 14.2 b and Exercise 280.1 without cohesiveness.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (a Lake `path`
requirement, no copies) O&R Chapter 13, `ORCore` (`../13_Core`: the TU game `TUGame`, coalitions,
cohesiveness, the core `TUGame.core`, simple and zerosum games, the majority, production,
indivisible-good and market games, exchange economies and their cores) and, through it, MWG
Chapter 22's `MWGWelfareBargaining.Nucleolus` (the three-player nucleolus `IsNucleolus` of
Exercise 22.F.5, bridged in `NucleolusBridge`) and MWG Chapter 17's `bb_exists_maximal` (used for
Exercise 280.5). See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](ORStableSetsNucleolus/Basic.lean) | 29 | §14.1-14.2: imputations, domination, excess, claims 14.2 a-c, Definition 279.1, Proposition 279.2, Exercises 280.1 and 280.4 (corrections 2, 3, 5) |
| [StableExamples](ORStableSetsNucleolus/StableExamples.lean) | 27 | §14.2: Example 279.3, claims 14.2 d and g, Exercises 280.2 and 280.5 (abstract stable sets, exchange economy) |
| [Exercise280](ORStableSetsNucleolus/Exercise280.lean) | 22 | §14.2: Exercise 280.3, the full classification of the stable sets (correction 6) |
| [BargainingSet](ORStableSetsNucleolus/BargainingSet.lean) | 48 | §14.3.1: Definition 282.1, claim 14.3 c, Examples 282.2 and 282.3, Exercise 283.1 (corrections 8-10) |
| [Kernel](ORStableSetsNucleolus/Kernel.lean) | 19 | §14.3.2: Definition 284.1, claims 14.3 g-h (NTU bargaining set), Lemma 285.1, Examples 285.2 and 285.3 |
| [Nucleolus](ORStableSetsNucleolus/Nucleolus.lean) | 48 | §14.3.3: Definition 286.1, the sorted excess vector and its lexicographic order (claims 14.3 k-n), Lemmas 286.2 and 287.1 (corrections 13, 14) |
| [NucleolusExistence](ORStableSetsNucleolus/NucleolusExistence.lean) | 31 | §14.3.3: equation (288.2), Proposition 288.1, Corollary 288.3, claim 14.3 o, Proposition 288.4 (correction 15) |
| [NucleolusBridge](ORStableSetsNucleolus/NucleolusBridge.lean) | 16 | Bridge to MWG Exercise 22.F.5's three-player nucleolus, with a counterexample to agreement in general (correction 21) |
| [NucleolusExercises](ORStableSetsNucleolus/NucleolusExercises.lean) | 33 | §14.3.3: Exercises 289.1 and 289.2 (weighted majority games), the aunt game's nucleolus, Notes (corrections 17-20) |
| [LucasGame](ORStableSetsNucleolus/LucasGame.lean) | 28 | §14.2, claim 14.2 e: Lucas's ten-player game, its imputations, core and regions B, E, F, the coalitions that can dominate, and Lucas's step (I) |
| [LucasNoStableSet](ORStableSetsNucleolus/LucasNoStableSet.lean) | 13 | §14.2, claim 14.2 e: Lucas's steps (II) and (III) ((15)-(18)); Lucas's game has no stable set |
| [LucasSuperadditive](ORStableSetsNucleolus/LucasSuperadditive.lean) | 29 | §14.2, claim 14.2 e: Gillies's superadditive cover (same imputations, dominance and stable sets), `claim_14_2_e` |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
