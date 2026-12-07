# ORKnowledgeEquilibrium

Formalization of Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press,
1994), Chapter 5, "Knowledge and Equilibrium", pp. 67-87 (chapter body pp. 67-84, Notes
pp. 84-85): information functions (Definition 68.1), partitional information (Definition 68.2,
Lemma 68.3, Example 68.4, Exercises 69.1 and 69.2), knowledge functions with properties K1-K6
and the passage between the two primitives (Exercise 71.1, false as printed for infinite state
spaces), the value of information in a decision problem (Exercise 71.2) and the puzzle of the
hats for every number of individuals and white hats (§5.1); mutual knowledge and common
knowledge by iterated knowledge (Definition 73.1) and by self-evident events (Definition 73.2),
Example 73.3, Lemma 74.1 and Proposition 74.2 for any set of states (§5.2); the agreement theorem
(Proposition 75.1, for any set of individuals) and Exercises 76.1 and 76.2 (§5.3); the epistemic
model of §5.4 with Propositions 77.1 (Nash equilibrium), 78.1 (mixed strategy Nash equilibrium)
and 80.1 (rationalizability, also for any number of players), beliefs derived from a common prior,
Exercise 81.1 (correlated equilibrium), the three-player example of Figure 79.1 and the
Aumann–Brandenburger theorem (false as printed in the model of §5.4, proved when players know
their own actions); and the electronic mail game as a Bayesian game with countably many states,
with the knowledge iterates, the posteriors and Proposition 83.1 (§5.5). The audit passed **396
theorems and 540 declarations across 7 modules**. Every numbered item and exercise part is
formalised and nothing is OPEN; verbal passages are listed in the [source map](docs/source-map.md).
Departures from the printed text are in [corrections](docs/corrections.md): among them a
counterexample to Exercise 71.1 (b) on `ℕ`, the empty self-evident event in Example 73.3, the
literal reading of the sentence before Proposition 75.1, the Aumann–Brandenburger claim without
knowledge of own actions, the unstated hypotheses `0 < p` and `ε < 1` of the electronic mail game
and the existence of its all-`A` equilibrium, which the book does not check.

The core definitions — `knowledgeFn`, `IsInfoFn`, `IsPartitional`, `IsSelfEvident`,
`IsCommonKnowledge`, `IsCommonKnowledgeAlt`, `priorCondProb`, `EpistemicModel` and its
conditions `EpistemicModel.IsConsistent`, `EpistemicModel.IsRational`,
`EpistemicModel.KnowsOthersActions` and `EpistemicModel.IsBeliefFromPrior` — are available to
the later O&R projects.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirement, no copies) project 03, `ORRationalizability` (O&R Chapter 4: `Belief`,
`beliefValue`, `IsBRToBelief`, `IsRationalizable`, `pmfToVec`), and through it
project 02, `ORMixedCorrelatedEvolutionary` (O&R Chapter 3: `MixedStrategy`, `IsMixedNE`,
`lemma_33_2_pure`, `CorrelatedStructure.IsCE`, `obedient_outcomeDist`, `proposition_47_1` and the
finite knowledge tools `IsPartitionalInfo`, `knowsEvent`, `IsCommonKnowledgeAt`,
`condProbFin_tower` and `claim_3_3_g_agreement`), and project 01, `ORStrategicGames` (O&R
Chapters 1-2: `OthersProfile`, `StrategicGame.IsNashEquilibrium`, `IsPartitionOf`,
`BayesianGame`, `BayesianGame.Knows` and `exercise_28_2`), with the MWG and Kreps chapters and
LeanEconomics they require. See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Information](ORKnowledgeEquilibrium/Information.lean) | 65 | Chapter opener, §5.1.1-§5.1.2: Definitions 68.1 and 68.2, Lemma 68.3, Example 68.4, Exercises 69.1, 69.2 and 71.1 (a)-(b), claims 5.1 (c), (f)-(h), (j)-(n), (p), bridges to project 02's `Finset` knowledge and project 01's `BayesianGame.Knows` |
| [DecisionHats](ORKnowledgeEquilibrium/DecisionHats.lean) | 29 | §5.1.2 end and §5.1.3: Exercise 71.2 (more information is never worse in a decision problem), claim 5.1 (q), the puzzle of the hats (claims 5.1 (t)-(y)) |
| [CommonKnowledge](ORKnowledgeEquilibrium/CommonKnowledge.lean) | 65 | §5.2: mutual knowledge, Definitions 73.1 and 73.2, the all-words notion and the bridge to project 02, Example 73.3, Lemma 74.1, Proposition 74.2 (printed and general), claims 5.2 (a)-(d), 5.4 (u) |
| [Agreement](ORKnowledgeEquilibrium/Agreement.lean) | 38 | §5.3: conditional probabilities from a common prior, Proposition 75.1, claims 5.3 (b)-(e) and 2.6 (g) of project 01, Exercises 76.1 [1]-[2] and 76.2 [1]-[2] |
| [SolutionConcepts](ORKnowledgeEquilibrium/SolutionConcepts.lean) | 28 | §5.4: the epistemic model (claim 5.4 (b)), Propositions 77.1, 78.1 and 80.1, claims 5.4 (i), (s), (v), Exercise 81.1 |
| [ThreePlayerExample](ORKnowledgeEquilibrium/ThreePlayerExample.lean) | 99 | Figure 79.1 (claims 5.4 (h)-(o)) with the mixed-equilibrium thresholds, agreement of beliefs about a third player (claim 5.4 (q)), the Aumann–Brandenburger theorem (claim 5.4 (p)) and its counterexample as printed; non-degenerate instances (Matching Pennies for Propositions 78.1, 80.1 and Exercise 81.1, a three-player model for claim 5.4 (p)) |
| [EmailGame](ORKnowledgeEquilibrium/EmailGame.lean) | 72 | §5.5: Figure 81.1, claims 5.5 (a)-(d), (f)-(i), (k)-(m), the electronic mail game as a Bayesian game, Proposition 83.1 (uniqueness and existence) |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
