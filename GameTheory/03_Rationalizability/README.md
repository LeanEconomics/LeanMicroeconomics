# ORRationalizability

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 4, "Rationalizability and Iterated Elimination of Dominated Actions",
pp. 53-65: beliefs (possibly correlated) about the other players' actions and rationalizability
in both of the book's forms, belief hierarchies (Definition 54.1) and best-response sets
(Definition 55.1), with their equivalence (Lemma 56.1), Lemma 56.2 on correlated equilibria and
Exercises 56.3-56.5 and 57.1 (a)-(d) (§4.1); independent beliefs, which give the same notion as
O&R's and as MWG's with two players and a different one in the three-player game of
Figure 58.1; never-best responses and strict domination (Definitions 59.1 and 59.2, Lemma 60.1,
also in every subgame, and an instance of their non-equivalence for a non-vNM preference,
§4.2.1); iterated elimination of strictly dominated actions
(Definition 60.2, Example 61.1, Proposition 61.2, with the existence of a surviving set that the
book states without proof, §4.2.2); and weak domination (Definition 62.1), iterated elimination
of weakly dominated actions, the order dependence of Figure 63.1, dominance solvability and
Exercises 63.1, 63.2, 64.1 (a)-(b) and 64.2 (§4.3). Exercise 56.4 is also proved with the
book's beliefs, Borel probability measures on `[0, 1]`. The audit passed **281 theorems and 402
declarations across 10 modules**. Every numbered item and exercise part is formalised and nothing
is OPEN; verbal passages are listed in the [source map](docs/source-map.md). Departures from the
printed text are in [corrections](docs/corrections.md): among them a counterexample to
Exercise 56.5 with one player, the mismatched index in the support condition of
Exercise 57.1 (c), beliefs and mixed strategies on infinite action sets as probability mass
functions, the case `|Aᵢ| = 1` in the book's proof of Lemma 60.1, nonempty action sets in
Proposition 61.2 and Exercise 64.2, and Stiemke's alternative in place of the hint to
Exercise 64.2.

The core definitions — `Belief`, `beliefValue`, `IsBRToBelief`, `IsRationalizingFamily`,
`IsRationalizable`, `rationalizableSet`, `IsRationalizableIndep`, `IsNeverBestResponse`,
`IsStrictlyDominated`, `IsWeaklyDominated`, `SurvivesIESDA` and `SurvivesIEWDA` — are available
to the later O&R projects.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirement, no copies) project 02, `ORMixedCorrelatedEvolutionary` (O&R Chapter 3:
`CorrelatedStructure`, `CorrelatedStructure.IsCE`, `IsObedient`, `proposition_45_3`,
`obedient_outcomeDist` and the Guess-the-average game `gtaGame`), and through it project 01,
`ORStrategicGames` (O&R Chapters 1-2: `OthersProfile`, `StrategicGame.IsNashEquilibrium`, the
games of §2.3 and the location game of Example 18.6), and MWG Chapter 8
(`MWGSimultaneousMoveGames`: `correlated_iff_not_dominated`, `MixedStrictlyDominated`,
`MixedWeaklyDominated`, `MSDStep`, `RationalizableConv`, `rationalizableConv_iff_two`,
`stiemke_alternative` and the game `bernheim` of Figure 57.1), with MWG Chapter 7's
`NormalForm` as the form of the games and the earlier MWG and Kreps chapters and LeanEconomics
they require. See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Rationalizable](ORRationalizability/Rationalizable.lean) | 45 | Chapter opener, §4.1: beliefs (claim 4.1 (b)), Definitions 54.1 and 55.1, Lemma 56.1, claims 4.1 (a), (e)-(j), (o), (p), independent beliefs, bridge to MWG's correlated beliefs |
| [Dominance](ORRationalizability/Dominance.lean) | 36 | §4.2.1 and opening of §4.3: Definitions 59.1, 59.2 and 62.1, claims 4.2 (b), (c), 4.3 (a), (b), Lemma 60.1 (also in subgames) |
| [IteratedStrict](ORRationalizability/IteratedStrict.lean) | 32 | §4.2.2: Definition 60.2 with the bridge to MWG's `MSDStep`, existence (claim 4.2 (h)), Proposition 61.2, claims 4.2 (e), (g), Example 61.1, claim 4.1 (o) (MWG side) |
| [CorrelatedVsIndependent](ORRationalizability/CorrelatedVsIndependent.lean) | 20 | Figure 58.1: `M2` rationalizable with correlated but not with independent beliefs (claim 4.1 (o), three players) |
| [FiniteExamples](ORRationalizability/FiniteExamples.lean) | 30 | Lemma 56.2, claims 4.1 (k)-(m), (q)-(s), 4.2 (i), (j), Exercises 56.3 and 56.5 |
| [InfiniteExamples](ORRationalizability/InfiniteExamples.lean) | 21 | Exercise 56.4 (Cournot duopoly), Exercise 57.1 (a)-(d) (location on `[0, 1]`, distance-informed rationalizability) |
| [WeakDominance](ORRationalizability/WeakDominance.lean) | 44 | §4.3: iterated elimination of weakly dominated actions (claim 4.3 (d)), Figure 63.1 (claim 4.3 (e)), Exercise 63.2 (dominance solvability), Exercise 64.2, claim 4.3 (g) |
| [WeakDominanceExercises](ORRationalizability/WeakDominanceExercises.lean) | 35 | Exercise 63.1 (location game on a grid), Exercise 64.1 (a)-(b) (Brams–Taylor) |
| [NonExpectedUtility](ORRationalizability/NonExpectedUtility.lean) | 10 | Claim 4.2 (f): with a worst-outcome (non-vNM) preference over lotteries a never-best response need not be strictly dominated; the preference has no expected-utility representation |
| [CournotMeasure](ORRationalizability/CournotMeasure.lean) | 8 | Exercise 56.4 with beliefs that are Borel probability measures on `[0, 1]` (rationalizability with measure-valued beliefs in two-player games) |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
