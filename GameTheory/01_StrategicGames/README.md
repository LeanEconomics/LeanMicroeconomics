# ORStrategicGames

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 1, "Introduction", pp. 1-9, and Chapter 2, "Nash Equilibrium", pp. 11-30: the
rational-choice model and the terminology of §1.7 (preference relations, continuity,
quasi-concavity, profiles, Pareto efficiency, probability measures); strategic games in
preference form with payoff representations (§2.1); Nash equilibrium and best responses (§2.2);
all the examples of §2.3, including the first- and second-price auctions, the war of attrition
and the Hotelling location game with the complete equilibrium sets for two and three candidates;
Kakutani's lemma, the necessity of each of its hypotheses and Proposition 20.3 in preference
form (§2.4); strictly competitive games, maxminimizers, Lemma 22.1 and Proposition 22.2 (§2.5);
and Bayesian games with individual priors, the agent form and Definition 26.1, Example 27.1 and
Exercises 27.2-28.2 (§2.6). The audit passed **413 theorems and 606 declarations across 9
modules**. Every numbered item, exercise part and unnumbered claim is formalised except the
Mertens–Zamir theorem (p. 29), which the book states without proof (OPEN); verbal passages and
the two forward references (claims 1.6 (a) and 2.6 (g), to Chapters 6 and 5) are listed in the
[source map](docs/source-map.md). Departures from the printed text are in
[corrections](docs/corrections.md): among them counterexamples to the one-directional payoff
representation of p. 13, to finite additivity for probability measures on countable sets (p. 7),
to Lemma 20.1 without `X ≠ ∅`, and to the claim that Proposition 20.3 never applies to finite
action sets (p. 20); the attainment of `max`/`min` in §2.5 (worked with `sup`/`inf` in `EReal`,
with a counterexample showing that maxminimizers are not ordinal without attainment); and the
reading of Exercise 28.1 under which the printed claim is true.

The core definitions — `StrategicGame`, `StrategicGame.IsNashEquilibrium`,
`StrategicGame.bestResponse`, `StrategicGame.IsStrictlyCompetitive`, the maxminimizers
`IsMaxminimizer₁`/`IsMaxminimizer₂`, `BayesianGame` and `BayesianGame.agentForm` — are the base
reused by the later O&R projects.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirement, no copies) MWG Chapter 8 (`MWGSimultaneousMoveGames`: `IsNashEquilibrium`,
`bestResponse`, `bimatrix`, the Prisoner's Dilemma of Figure 8.B.1, `nash_exists_of_quasiconcave`
(Proposition 8.D.3) and `footnote_8_5`, `IsZeroSum2` and Exercise 8.D.7, and the Bayesian games
of Section 8.E with `proposition_8_E_1`), and through it MWG Chapter 7
(`MWGNoncooperativeGames`: `NormalForm`, `matchingPennies`), MWG Chapter 1
(`MWGPreferenceChoice`: `Represents`, `proposition_1_B_2`), Kreps Chapter 1
(`ChoicePreferenceUtility`: `Rational`, `Strict`, `Indifferent`, `ContinuousPreference`) and
LeanEconomics (`LeanEconomics.FixedPoint.kakutani`, `kakutani_euclidean`, for Lemma 20.1). See
[third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](ORStrategicGames/Basic.lean) | 55 | §1.4 rational choice (claims 1.4 (a)-(d)), §1.7 terminology (claims 1.7 (a)-(l)), Definition 11.1, payoff representations and claims 2.1 (a)-(e) |
| [NashEquilibrium](ORStrategicGames/NashEquilibrium.lean) | 42 | Definition 14.1, best responses (15.1)-(15.2), claims 2.2 (a)-(c), 2.4 (b), 2.6 (f), MWG bridges; Definitions 21.1 and 21.2 |
| [BayesianGame](ORStrategicGames/BayesianGame.lean) | 30 | Definitions 25.1 and 26.1, posteriors and the agent form (claims 2.6 (a)-(d)), expected payoffs, bridge to MWG Proposition 8.E.1 |
| [Examples](ORStrategicGames/Examples.lean) | 34 | Examples 15.3, 16.1, 16.2, 16.3, 17.1, claims 2.3 (a)-(c), 2.4 (a), 2.4 (i), 2.5 (j), 2.5 (m), Exercise 20.4 [2] |
| [AuctionsAttrition](ORStrategicGames/AuctionsAttrition.lean) | 53 | Examples 18.1 and 18.4, claims 2.3 (d)-(e), Exercises 18.2, 18.3 and 18.5 |
| [Location](ORStrategicGames/Location.lean) | 66 | Example 18.6 (Hotelling location game), Exercise 19.1: unique equilibrium at the median for two candidates, none for three |
| [Existence](ORStrategicGames/Existence.lean) | 35 | Lemma 20.1 (Kakutani), Exercise 20.2 (i)-(iv), Proposition 20.3 (preference and payoff forms), claims 2.4 (c)-(h), Exercise 20.4 [1] |
| [StrictlyCompetitive](ORStrategicGames/StrictlyCompetitive.lean) | 51 | Claims 2.5 (a)-(l), Lemma 22.1, Proposition 22.2 (a)-(c), interchangeability, Exercise 24.1 (a)-(c) |
| [BayesianExamples](ORStrategicGames/BayesianExamples.lean) | 47 | Claim 2.6 (e), Example 27.1, Exercises 27.2, 28.1 and 28.2, claim 2.6 (h) |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
