# Source map: The theorems of Roberts and Hylland (Propositions 7.7 and 10.12)

Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015), Propositions 7.7 (p. 136) and 10.12 (p. 196). Lean names are relative to `Borgers.RobertsHylland`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 7.4: Roberts' theorem (pp. 135-136)

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 7.7, p. 136 | Roberts' theorem, cited in the book without proof: a flexible rule on the unrestricted domain satisfies PAD if and only if it maximises a weighted utilitarian criterion with bias. Corrected: weights nonnegative and not all zero, maximum over the range of the rule | `proposition_7_7`; from PAD to the maximisation `roberts_exists_weights`; instance `proposition_7_7_instance`. The printed statement is false: `Borgers.DominantDesign.proposition_7_7_printed_false` |
| Proposition 7.7, the statements used as hypotheses in `BorgersDominantDesign` | Roberts' theorem for all utilities, and for surjective rules on utility functions | `robertsStatement`, `robertsSurjectiveStatement`; `roberts_of_surjective` |
| Proposition 7.7, steps of the proof | Difference vectors at which an alternative is chosen; the cone and its separation from zero; the bias | `chosenDiff`, `forcingDiff`, `loopDiff`, `forcingDiff_ne`, `forcingDiff_add`, `forcingDiff_compl`, `loopDiff_subset`, `loopDiff_add`; `robertsCone_smul_mem`, `robertsCone_exists_weights`; `roberts_exists_bias` |
| Proposition 7.7, the assumption that `A` is finite | Not needed: the range of a flexible rule that satisfies PAD on the unrestricted domain is finite | `roberts_range_finite`, `roberts_infinite_not_surjective` |
| Proposition 7.7, the assumption that `q` is flexible | Needed: with two alternatives the theorem fails, also for implementable rules | `proposition_7_7_two_alternatives_false`; `unanimityRule`, `unanimityRule_surjective`, `unanimityRule_weaklyMonotone` |
| Proposition 7.7 with Propositions 7.5 and 5.1 | The theorem for rules which are weakly monotone in every type, and for rules which are implementable in dominant strategies | `roberts_of_weaklyMonotone`, `roberts_of_implementable` |
| Proposition 7.6, p. 135 | PAD and implementability of flexible rules on the unrestricted domain. Corrected: implementable if and only if PAD holds and the rule is weakly monotone in the type of every agent who is not influential | `proposition_7_6`; with the printed conclusion if every agent is influential `proposition_7_6_influential`. The printed statement is false: `Borgers.DominantDesign.proposition_7_6_printed_false` |

## Section 10.11 Voting revisited: Hylland's theorem (pp. 195-197)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 195 | Candidates, lotteries over candidates, von Neumann-Morgenstern utility functions without ties | `StrictUtility`, `CandidateLottery`, `lotteryUtility`, `IsBestCandidate`, `IsWorstCandidate` |
| p. 195 | Reduced direct mechanisms of the voting model; dominant strategy incentive compatibility | `DecisionScheme`, `HyllandDSIC` |
| p. 195 | Private values; every utility function without ties belongs to a payoff type | The maps `U i : Θ i → StrictUtility C` and the hypothesis that they are surjective, in `hylland_payoff_types`, `hylland_mechanism_ex_post`, `proposition_10_12` |
| p. 195 | Finite mechanisms, mixed strategies and the lottery over candidates that they induce | `mechanismOutcome`, `joinStrategies` |
| p. 195 | Positive and negative unanimity are implied by ex post Pareto efficiency | `claim_10_11_pareto_unanimity`, `IsParetoLottery` |
| p. 195 | They are weaker than ex post Pareto efficiency | `claim_10_11_pareto_stronger` |
| Definition 10.7, p. 177 | Large variety of certainties | `HasLargeVarietyOfCertainties` |
| Definition 10.11, p. 178 | Bayesian equilibrium, for finite mechanisms with private values | `IsBayesianMechanismEquilibrium` |
| Definition 10.12, p. 179 | Belief-independent equilibrium | `IsBeliefIndependent` |
| Definition 10.17, pp. 195-196 | Positive and negative unanimity, direct form | `HyllandPositiveUnanimity`, `HyllandNegativeUnanimity` |
| Definition 10.17, (10.9), (10.10) | The same for a finite mechanism and strategies on a type space | `MechanismPositiveUnanimity`, `MechanismNegativeUnanimity` |
| Definition 10.18, (10.11), p. 196 | Random dictatorship, direct form, any number of agents | `dictatorshipProb`, `IsRandomDictatorship`, `randomDictatorship`, `randomDictatorship_two_iff`, `randomDictatorship_weights_unique` |
| Definition 10.18, (10.11), p. 196 | The same for a finite mechanism and strategies on a type space | `IsMechanismRandomDictatorship` |
| Proposition 10.12, p. 196 | Finite mechanism, large variety of certainties, belief-independent equilibrium: positive and negative unanimity if and only if random dictatorship; any number of agents, at least three candidates | `proposition_10_12` |
| Proposition 10.12, p. 196 | The setting of the book: two agents, three candidates, one number `p` | `proposition_10_12_book` |
| Proposition 10.12 | The hypotheses can be satisfied | `proposition_10_12_instance` |
| Proposition 10.12; Section 8.3, p. 151 | Hylland's theorem, direct form | `hylland_theorem`, `hylland_iff`, `hylland_iff_both`, `hylland_book_direct`, `hylland_instance` |
| Proposition 10.12, step 1 | Two agents: each pair of candidates has a weight, and with three candidates one weight serves all pairs | `exists_near_limit`, `near_limit_add`, `exists_pairCorner`, `pairCorner_le`, `exists_common_corner` |
| Proposition 10.12, step 2 | Two agents, any finite set of at least three candidates | `pair_upper_bound`, `hylland_two_agents` |
| Proposition 10.12, step 3 | Any number of agents: group weights, lower bounds, additivity | `exists_groupWeight`, `group_tops`, `groupWeight_le`, `groupWeight_add` |
| Proposition 10.12, step 4 | From direct mechanisms on utility functions to payoff types and to equilibria of finite mechanisms | `hylland_payoff_types`, `hylland_mechanism_ex_post`, `isExPost_of_dominant`, `exists_exPost_of_beliefIndependent` |
| Proposition 10.12, "if" | A random dictatorship is incentive-compatible and satisfies both unanimity conditions | `hylland_converse_dsic`, `hylland_converse_positive`, `hylland_converse_negative` |
| Proposition 10.12 | Negative unanimity is implied by the other conditions; it cannot replace positive unanimity | `hylland_negative_of_positive`, `hylland_negative_not_sufficient` |
| Proposition 10.12 | With two candidates the result is false | `hylland_two_candidates_false` |
| p. 196 | Relation to the Gibbard-Satterthwaite theorem: without randomisation there is a dictator | `hylland_deterministic` |
| p. 195 | The results of the section generalise to arbitrarily many agents | For Proposition 10.12: `proposition_10_12` |
| Definition 10.19, p. 197 | The `p`-random dictatorship mechanism and its equilibrium | `dictatorshipMechanism`, `dictatorshipStrategy`, `definition_10_19_equilibrium` |
| p. 197 | It is a random dictatorship in the sense of Definition 10.18 | `definition_10_19_random_dictatorship` |
