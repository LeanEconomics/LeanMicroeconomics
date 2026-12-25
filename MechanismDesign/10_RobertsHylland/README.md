# BorgersRobertsHylland

A Lean proof of two theorems that Tilman Börgers, *An Introduction to the Theory of Mechanism
Design* (2015), cites without proof. Roberts' theorem: on the unrestricted domain of
quasi-linear utilities with at least three alternatives, a flexible rule with positive
association of differences maximises a weighted sum of utilities plus a bias. Hylland's theorem:
with at least three candidates and all strict utilities, a strategy-proof random rule that
respects unanimity is a random dictatorship; also in the book's form, for belief-independent
equilibria of finite mechanisms on type spaces.

The library has **126 theorems** (165 declarations). It depends on Mathlib,
`../07_DominantDesign` and `../08_VotingInterdependence`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [RobertsCone](BorgersRobertsHylland/RobertsCone.lean) | 3 | Nonnegative weights for an additive, open, upward closed set of vectors without zero, by separation |
| [RobertsDifferences](BorgersRobertsHylland/RobertsDifferences.lean) | 17 | Utility differences at which an alternative is chosen under PAD, their sums and complements |
| [RobertsTheorem](BorgersRobertsHylland/RobertsTheorem.lean) | 17 | Roberts' theorem, Propositions 7.6 and 7.7 without further hypotheses, finiteness of the range, counterexample for two alternatives |
| [HyllandDefinitions](BorgersRobertsHylland/HyllandDefinitions.lean) | 14 | Lotteries, decision schemes, incentive compatibility, unanimity, random dictatorship; random dictatorships have these properties |
| [HyllandLotteries](BorgersRobertsHylland/HyllandLotteries.lean) | 28 | Lotteries on two candidates and the special utility functions of the proof |
| [HyllandPairWeights](BorgersRobertsHylland/HyllandPairWeights.lean) | 10 | Two agents: the limit argument that gives each pair of candidates a weight, and equality of the weights |
| [HyllandTwoAgents](BorgersRobertsHylland/HyllandTwoAgents.lean) | 2 | Hylland's theorem for two agents and at least three candidates |
| [HyllandTheorem](BorgersRobertsHylland/HyllandTheorem.lean) | 8 | Hylland's theorem for any number of agents, by additive group weights |
| [HyllandConsequences](BorgersRobertsHylland/HyllandConsequences.lean) | 11 | Equivalence, the book's case, payoff types, deterministic rules, counterexamples for two candidates and for negative unanimity |
| [HyllandPareto](BorgersRobertsHylland/HyllandPareto.lean) | 2 | Unanimity is implied by, and weaker than, ex post Pareto efficiency |
| [HyllandMechanism](BorgersRobertsHylland/HyllandMechanism.lean) | 7 | Proposition 10.12 for finite mechanisms and belief-independent Bayesian equilibria |
| [HyllandRandomDictatorship](BorgersRobertsHylland/HyllandRandomDictatorship.lean) | 7 | The random dictatorship mechanism of Definition 10.19, its equilibrium on every type space, and an instance of Proposition 10.12 |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
