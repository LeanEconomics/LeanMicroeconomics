# ORShapleyValue

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 14, "Stable Sets, the Bargaining Set, and the Shapley Value", Section 14.4, "The
Shapley Value" (pp. 289-297; Sections 14.1-14.3 are project 14), with the sentences of the Notes
(pp. 297-298) on this section. Values on TU games, subgames, objections and counterobjections and
the balanced contributions property (Definition 291.1, claim 14.4 f); the Shapley value
(Definition 291.2), its subset formula and a bridge to MWG's Shapley value; Proposition 291.3
(the unique value with balanced contributions), with a bridge to MWG 18's egalitarian solutions;
the axioms SYM, DUM and ADD, the unanimity basis and Proposition 293.1, proved from O&R's axioms
(MWG's dummy and symmetry axioms are different, and the comparison is proved); Examples 294.1,
294.3, 294.4 (the seller's value in the replicated market tends to 1, with an explicit bound)
and 295.3 (including "My aunt and I"); Exercises 294.2 (independence of the axioms), 295.1
(Zamir's game), 295.2 (production economy, against the core and the nucleolus), 295.4
(Milnor-Shapley limit 1/4 and merging), 295.5 (convex games) and 296.1 (random proposers with
ejection, Hart-Mas-Colell); and cost-sharing (§14.4.3). The audit passed **282 theorems and 384
declarations across 8 modules**. Every numbered item and exercise subpart is formalised; verbal
and cited items are listed as such in the [source map](docs/source-map.md). For Exercise 296.1
the random-proposer game is modelled within the library (histories with chance moves, pure
history-dependent strategies, expected payoffs over `T` periods), and subgame perfection of the
stationary profile is proved against every history-dependent deviation, over finitely many
periods and in the limit (play ends with probability one), with expected payoff `φ(N, v)`.
The cited part (e) is proved: in every stationary SPE (answers in the fixed order,
`0 ≤ ρ < 1`) every period's outcome is `x^{S,i}`, rejections on the path are payoff-equivalent,
and the expected payoffs are `φ(S, v)`; with simultaneous answers it fails
(`exercise_296_1_e_simultaneous_false`).
Nothing is OPEN; not formalised are the probability measure on infinite plays (the payoff of a
play is the limit of its `T`-period payoffs) and mixed strategies.
Departures from the printed text are in [corrections](docs/corrections.md): among them the
interchangeability equivalence of claim 14.4 o, false as printed (`claim_14_4_o_printed_false`),
the efficiency needed in claim 14.4 u (`claim_14_4_u_needs_efficiency`), the "fraction" b/ℓ > 1
in Example 294.4, the unspecified quota in Exercise 295.4 (`exercise_295_4_tie`) and the
imprecisions of Exercises 294.2 and 296.1, including the order of answers needed in 296.1 (e).

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (a Lake `path`
requirement, no copies) O&R Chapter 14, §14.1-14.3, `ORStableSetsNucleolus`
(`../14_StableSetsNucleolus`: the weighted majority game `wmGame`, the aunt game `auntGame`, the
production-economy nucleolus `exercise_289_1`) and, through it, O&R Chapter 13, `ORCore`
(`../13_Core`: `TUGame`, the relabelling `TUGame.toMWG`, the core, `prodGame` and
`exercise_259_3`, `indivGame`, convex games), MWG Chapter 18's `MWGCoreFoundations`
(`IsEgalitarianSolution`, `egalitarian_unique`, `formula_18_AA_4`, `proposition_18_AA_1`) and
MWG Chapter 22's `MWGWelfareBargaining` (`shapley`, `dividend`, `CoopDummy`, `CoopSymmetric`).
See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](ORShapleyValue/Basic.lean) | 31 | §14.4.1: values, subgames, objections and counterobjections, Definitions 291.1 and 291.2, claims 14.4 a-i, bridge to MWG 22's Shapley value, subset formula |
| [BalancedContributions](ORShapleyValue/BalancedContributions.lean) | 21 | §14.4.1: Proposition 291.3, claims 14.4 j-m, bridge to MWG 18's egalitarian solutions and subgames |
| [Axioms](ORShapleyValue/Axioms.lean) | 83 | §14.4.2-14.4.3: SYM, DUM, ADD, claims 14.4 n-x, Proposition 293.1, unanimity basis, MWG axiom comparison, Exercise 294.2, cost-sharing (corrections 2-6) |
| [Examples](ORShapleyValue/Examples.lean) | 47 | §14.4.2: Examples 294.1, 294.3, 295.3, Exercises 295.1, 295.2, 295.5 |
| [Limits](ORShapleyValue/Limits.lean) | 51 | §14.4.2: Example 294.4 (replicated market limit), Exercise 295.4 (corrections 7-9) |
| [RandomProposer](ORShapleyValue/RandomProposer.lean) | 15 | §14.4.2: Exercise 296.1 as a stationary payoff recursion (correction 10) |
| [RandomProposerSPE](ORShapleyValue/RandomProposerSPE.lean) | 12 | §14.4.2: Exercise 296.1 (a), (c) in a model of the stochastic game: subgame perfection against history-dependent deviations, expected payoff φ, necessity of superadditivity (correction 10) |
| [RandomProposerStationary](ORShapleyValue/RandomProposerStationary.lean) | 22 | §14.4.2: Exercise 296.1 (e): stationary SPE (one-shot conditions, value as the limit of `T`-period payoffs) have Shapley payoffs with answers in the fixed order; counterexample with simultaneous answers (correction 11) |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
