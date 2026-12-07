# ORMixedCorrelatedEvolutionary

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 3, "Mixed, Correlated, and Evolutionary Equilibrium", pp. 31-52: the mixed
extension of a finite game and mixed strategy Nash equilibrium (Definitions 32.1 and 32.3),
existence (Proposition 33.1, both through MWG's Proposition 8.D.2 and by the book's route
through Proposition 20.3), the support characterisation (Lemma 33.2, Definition 44.1) and mixed
strategies on infinite action sets as probability measures (§3.1.1); every example and exercise
of §3.1.2, including the complete equilibrium sets of Guess the average, the investment race and
Air strike in all three regimes; the extended and perturbed games of §3.2.3-§3.2.4, with
Harsanyi's Theorem 5, approachability and Exercise 42.1 (a)-(c); correlated equilibrium
(Definition 45.1, Propositions 45.3, 46.2 and 47.1, Examples 46.1 and 46.3, Exercise 48.1,
§3.3); and evolutionarily stable strategies (Definition 49.1, Example 49.2, the game of
Figure 50.2, Exercise 51.1, §3.4). The audit passed **419 theorems and 583 declarations across
13 modules**. Every numbered item and exercise part is formalised. Glicksberg's theorem is proved
for compact metrizable action sets (through LeanEconomics' Fan–Glicksberg theorem), the agreement
result of §5.3 behind the remark on p. 48 for finite state spaces, and the failure of fictitious
play outside strictly competitive games (Notes) with an example of our own; Robinson's theorem
(fictitious play in zero-sum games: every cluster point of the beliefs is an equilibrium) is
proved. OPEN are Harsanyi's Theorems 2 and 7 and non-convergence in Shapley's own game
(statements recorded). Verbal passages are listed in the [source map](docs/source-map.md).
Departures from the printed text are in [corrections](docs/corrections.md): among them
counterexamples to Exercise 35.1 for one player, to Exercise 36.3 with empty sets and to the
uniqueness claim for Figure 50.2 at `γ = 1`, the sign of the hint to Exercise 36.3, the missing
incentive argument in the proof of Proposition 47.1, the omitted case `c = 1` of Example 49.2,
and the failure of approachability for the interior equilibrium of BoS when "each type is
strictly optimal" is read literally.

The core definitions — `MixedStrategy`, `MixedProfile`, `expectedPayoff`, `mixedExtGame`,
`IsMixedNE`, `CorrelatedStructure` with `CorrelatedStructure.IsCE` and `IsObedient`, and
`IsESS` — are the base reused by the later O&R projects.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirement, no copies) project 01, `ORStrategicGames` (O&R Chapters 1-2: `StrategicGame`,
`StrategicGame.IsNashEquilibrium`, `payoffTable` and the BoS and Matching Pennies tables,
`IsPartitionOf`, the maxminimizers and Proposition 22.2, `proposition_20_3_payoff`, and
`BayesianGame` with its bridge to MWG Proposition 8.E.1), and through it MWG Chapter 8
(`MWGSimultaneousMoveGames`: `IsMixedNash`, `proposition_8_D_1`, `proposition_8_D_2`,
`nash_exists_of_quasiconcave`, `continuous_mixedPayoff`, `IsZeroSum2`, Bayesian games), MWG
Chapter 7 (`MWGNoncooperativeGames`: `NormalForm`, `IsMixedStrategy`, `mixedPayoff`,
`mixedExtensionGame`), the earlier MWG and Kreps chapters they require and LeanEconomics
(Kakutani's theorem, through Proposition 20.3; the Fan–Glicksberg theorem
`LeanEconomics.FixedPoint.fanGlicksberg`, imported directly for Glicksberg's theorem). Measure-theoretic mixed strategies use Mathlib's
`MeasureTheory` (product measures, `ProbabilityMeasure`). See
[third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [MixedExtension](ORMixedCorrelatedEvolutionary/MixedExtension.lean) | 51 | Chapter opener, §3.1.1: claims 3.1 (a)-(e), (g) (finite case) and (h)-(i), Definitions 32.1 and 32.3, Proposition 33.1, Lemma 33.2, claim 3.2 (a), Definition 44.1 and claim 3.2 (i), von Neumann's theorem (Notes) |
| [FiniteExamples](ORMixedCorrelatedEvolutionary/FiniteExamples.lean) | 35 | §3.1.2: Example 34.1, claims 3.1 (l)-(n), Exercises 36.1 and 36.3; claims 3.2 (b) and 3.2 (j) |
| [AirStrike](ORMixedCorrelatedEvolutionary/AirStrike.lean) | 24 | Exercise 36.2 in the three regimes `v₃ < θ`, `v₃ > θ`, `v₃ = θ` |
| [CorrelatedEquilibrium](ORMixedCorrelatedEvolutionary/CorrelatedEquilibrium.lean) | 29 | §3.3: Definition 45.1, claims 3.3 (c)-(e), Propositions 45.3, 46.2 and 47.1, obedience constraints |
| [CorrelatedExamples](ORMixedCorrelatedEvolutionary/CorrelatedExamples.lean) | 40 | §3.3: claims 3.3 (a), (b), (f), (g) (with the agreement result of §5.3 on a finite state space), Examples 46.1 and 46.3, Exercise 48.1 (a)-(c) |
| [Evolutionary](ORMixedCorrelatedEvolutionary/Evolutionary.lean) | 29 | §3.4: claims 3.4 (a)-(e), (g) and (h), Definition 49.1, invasion characterisation |
| [EvolutionaryExamples](ORMixedCorrelatedEvolutionary/EvolutionaryExamples.lean) | 37 | §3.4: Example 49.2 (including `c = 1`), claim 3.4 (f), Figure 50.2 and claims 3.4 (i)-(k), Exercise 51.1 |
| [GuessAverage](ORMixedCorrelatedEvolutionary/GuessAverage.lean) | 19 | Exercise 35.1 (Guess the average) |
| [InfiniteAction](ORMixedCorrelatedEvolutionary/InfiniteAction.lean) | 38 | Mixed strategies as probability measures, claims 3.1 (f) and (j), Exercise 35.2 (investment race) |
| [Purification](ORMixedCorrelatedEvolutionary/Purification.lean) | 27 | §3.2.3-§3.2.4: extended games (claims 3.2 (c)-(d)), perturbed games `G(ε)` (claim 3.2 (e)), Harsanyi's Theorem 5 (claim 3.2 (g)), approachability; fictitious play (Notes): claim (d) with an example, Robinson and Shapley statements |
| [FictitiousPlay](ORMixedCorrelatedEvolutionary/FictitiousPlay.lean) | 22 | Notes, claim (c): Robinson's theorem (`robinson_theorem`, `claim_3_notes_c`) via Robinson's vector systems |
| [PerturbedExamples](ORMixedCorrelatedEvolutionary/PerturbedExamples.lean) | 60 | Claim 3.2 (h), Exercise 42.1 (a)-(c): cutoff equilibria of perturbed 2×2 games and their limits |
| [Glicksberg](ORMixedCorrelatedEvolutionary/Glicksberg.lean) | 8 | Claim 3.1 (g): Glicksberg's theorem for compact metrizable action sets via Fan–Glicksberg (weak topology, embedding into a locally convex space) |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
