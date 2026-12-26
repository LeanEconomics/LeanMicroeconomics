# Source map: Robust mechanism design (Chapter 10)

Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015), Chapter 10 (pp. 164-203). Lean names are relative to `Borgers.RobustDesign`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 10.1 Introduction (pp. 164-166)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 164-166 | What robust mechanism design is about; the restrictive assumptions of the traditional models; simplicity of mechanisms | Not formalised: discussion without a formal claim. The traditional models are the cases of `claim_10_3_independent` and `claim_10_3_deterministic` |

## Section 10.2 An example (pp. 166-169)

| Source | Claim | Lean |
| --- | --- | --- |
| Figure 10.1, p. 166 | The joint distribution of the values; the example as a type space with a common prior | `figure_10_1`, `sellerSpace`, `sellerPrior`, `marginal_sellerPrior`, `sellerSpace_isCommonPrior` |
| p. 166 | The types are not independent | `claim_10_2_not_independent` |
| p. 166 | The types 4 and 5 of buyer 1 have the same beliefs; the Crémer-McLean condition fails for buyer 1 and holds for buyer 2 | `claim_10_2_beliefs`, `claim_10_2_cremer_mclean` |
| p. 167 | `p₅ ≥ p₄` is necessary; the payments `t₄ = 4p₄` and `t₅ = 5p₅ - p₄` are optimal and satisfy the omitted constraints | `claim_10_2_two_types` |
| p. 167 | The optimal choice is `p₄ = p₅ = 1` | `claim_10_2_probabilities` |
| Figure 10.2, p. 167 | The optimal allocation rule | `figure_10_2`, `claim_10_2_optimal`, `claim_10_2_unique` |
| Figure 10.3, p. 168 | The payments before beliefs are elicited; exactly two incentive constraints are violated: types 4 and 5 want to pretend to be type 1 | `figure_10_3`, `claim_10_2_figure_3` |
| Figure 10.4, p. 168 | Payments of buyer 1 with expected value zero for truthful types and a positive expected loss for a misreported belief | `figure_10_4`, `claim_10_2_figure_4` |
| Figure 10.5, p. 168 | The payments of the optimal mechanism: the sum of Figures 10.3 and 10.4 | `figure_10_5`, `claim_10_2_figure_5` |
| pp. 167-169 | The rule of Figure 10.2 with the payments of Figure 10.5 is incentive-compatible, individually rational and maximises the expected revenue, which is 37/11, also among random mechanisms | `claim_10_2_feasible`, `sellerRevenue_bound`, `claim_10_2_optimal`, `claim_10_2_unique` |
| p. 169 | Buyer 1 gets the good for free in some cases and pays more than his value in others; on average he pays the same as in Figure 10.3 | `claim_10_2_figure_5` |
| p. 169 | The construction is an instance of a general result | `claim_10_2_proposition_10_6`, `proposition_10_6` |

## Section 10.3.1 Hierarchies of beliefs (pp. 169-172)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 169-170 | Payoff types and utility functions `uᵢ(a, θ)`; probability measures | `Lottery`, `expect`, `prob`; see the corrections for the restriction to finite support |
| Displays (10.1)-(10.4), pp. 170-171 | The recursive construction of coherent hierarchies | `BeliefStage`, `firstStage`, `BeliefStage.next`, `stage`, `truncate` |
| Definition 10.1, p. 171 | The set of infinite hierarchies of beliefs | `Hierarchy` |
| pp. 171-172 | A hierarchy determines the belief about the payoff types and the hierarchies of the others, so no further beliefs need to be specified | `lottery_eq_of_levels`, `claim_10_3_hierarchy_determines`; that every hierarchy *has* such a belief needs beliefs of infinite support (Kolmogorov's theorem) and is not formalised |

## Section 10.3.2 Type spaces (pp. 172-173)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 10.2, p. 172 | Type space | `TypeSpace`, `TypeSpace.payoffTypes` |
| pp. 172-173 | The first-order and higher-order beliefs of a type; the hierarchy `b̂ᵢ(τᵢ)` | `TypeSpace.hierarchyUpto`, `TypeSpace.hierarchy`, `TypeSpace.claim_10_3_first_order`, `TypeSpace.claim_10_3_higher_order` |
| Definition 10.3, p. 173 | Belief-closed subset | `TypeSpace.IsBeliefClosed` |
| p. 173 | In a belief-closed subset it is common certainty that the types are in the subset | `TypeSpace.Certain`, `TypeSpace.claim_10_3_common_certainty`, `TypeSpace.isBeliefClosed_of_certain` |

## Section 10.3.3 Common prior type spaces (pp. 173-176)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 10.4, p. 173 | Common prior type space | `TypeSpace.IsCommonPrior`, `TypeSpace.HasCommonPrior`, `TypeSpace.ofPrior`, `claim_10_3_of_prior` |
| Proposition 10.1, p. 174 | Payoff types are independent conditional on the belief types | `TypeSpace.proposition_10_1`, `TypeSpace.proposition_10_1_general` |
| Displays (10.5)-(10.7), pp. 174-175 | The step of the proof for one agent | `TypeSpace.equation_10_6` |
| Display (10.8), p. 175 | The distribution of the payoff types of the others depends only on the belief type; printed with a wrong condition | `TypeSpace.equation_10_8`, `equation_10_8_printed_false` |
| p. 175 | The example of Section 10.2: payoff types conditional on the four pairs of belief types | `claim_10_3_example` |
| p. 175 | With a further column the payoff types of both players would be stochastic, and independent | `claim_10_3_stochastic`, `TypeSpace.proposition_10_1` |
| p. 175 | With independent types there is only one belief type of every agent | `TypeSpace.claim_10_3_independent`, `TypeSpace.independentSpace_isCommonPrior`, `TypeSpace.claim_10_3_one_belief` |
| p. 175 | With information about payoff-irrelevant variables there are several belief types with the same conditional distribution of the payoff types | `claim_10_3_payoff_irrelevant`, `claim_10_3_payoff_irrelevant_instance` |
| pp. 175-176 | Under the Crémer-McLean condition this distribution is deterministic and different for every belief type | `TypeSpace.claim_10_3_deterministic`, `TypeSpace.claim_10_3_different` |

## Section 10.4 The mechanism designer's uncertainty (pp. 176-177)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 10.5, p. 176 | The universal type space | Not constructed: with beliefs of finite support it would not be the space of the book. Its properties which the chapter uses are `TypeSpace.IsBeliefComplete` and `TypeSpace.LargeVarietyOfCertainties` |
| Definition 10.6, pp. 176-177 | Finite types and the space of finite types | `IsFiniteType`, `isFiniteType_of_finite`, `FiniteType`, `finiteTypes`, `finiteTypes_hierarchy` |
| p. 176 | The space of finite types is infinite | `claim_10_4_infinite` |
| Definition 10.7, p. 177 | Large variety of certainties | `TypeSpace.LargeVarietyOfCertainties` |
| p. 177 | The universal type space and the space of finite types have large varieties of certainties | `TypeSpace.IsBeliefComplete.largeVariety`, `finiteTypes_isBeliefComplete`, `finiteTypes_largeVariety` |
| p. 177 | They have no common prior | `TypeSpace.claim_10_4_no_common_prior`, `TypeSpace.claim_10_4_finite_types` |
| p. 177 | Uniformly distributed payoff types which are common knowledge: a common prior with a large variety of certainties | `commonKnowledgeSpace`, `commonKnowledgeSpace_largeVariety`, `claim_10_4_common_knowledge` |

## Section 10.5 Mechanisms (pp. 177-178)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 10.8, p. 177 | Mechanism | `Mechanism` |
| Definition 10.9, p. 177 | Direct mechanism | `DirectMechanism` |
| Definition 10.10, p. 178 | Reduced direct mechanism | `ReducedMechanism` |

## Section 10.6 Bayesian equilibria and the revelation principle (pp. 178-182)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 10.11, p. 178 | Bayesian equilibrium, in mixed strategies | `IsBayesianEquilibrium`, `StrategyProfile`, `interimUtility` |
| Proposition 10.2, p. 179 | The revelation principle | `proposition_10_2` |
| Definition 10.12, p. 179 | Belief-independent strategies | `IsBeliefIndependent` |
| p. 180 | For most mechanisms there is no belief-independent equilibrium | `claim_10_6_guessing` (an example), `claim_10_6_own_type` (a mechanism which has one) |
| Proposition 10.3, p. 180 | The revelation principle for belief-independent equilibria and reduced direct mechanisms | `proposition_10_3`, `claim_10_6_choice_iff`, `claim_10_6_choice_irrelevant` |
| Definition 10.13, p. 180 | Ex post Bayesian equilibrium | `IsExPostEquilibrium` |
| Proposition 10.4, pp. 180-181 | With a large variety of certainties a belief-independent equilibrium is an ex post equilibrium | `proposition_10_4`, `proposition_10_4_finite_types` |
| p. 181 | Smallest belief-closed subsets; on the space of finite types they are finite | `TypeSpace.isBeliefClosed_iInter`, `TypeSpace.claim_10_6_smallest`, `finiteTypes_isLocallyFinite` |
| p. 182 | An equilibrium is an equilibrium on each smallest belief-closed subset | `claim_10_6_equilibrium_iff` |
| Proposition 10.5, pp. 181-182 | Every finite mechanism has a Bayesian equilibrium on the space of finite types | `proposition_10_5`, `proposition_10_5_general`, `proposition_10_5_finite`, `exists_equilibrium_extension` |

## Section 10.7.1 Belief revelation (pp. 182-185)

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 10.6, p. 183 | Payments can be changed so that only incentive constraints between types with the same belief matter | `proposition_10_6`, `proposition_10_6_iff`, `claim_10_2_proposition_10_6` |
| p. 184 | Condition (i) and the Crémer-McLean condition | `TypeSpace.claim_10_7_cremer_mclean_iff`, `TypeSpace.CremerMcLean.injective` |
| p. 184 | The payments which reveal beliefs | `exists_scoring` |
| p. 184 | Interim expected utilities do not change | `claim_10_7_utility_unchanged` |
| p. 184 | With a prior shared by the designer the expected payments do not change | `claim_10_7_expected_payment` |
| p. 184 | Without a common prior the designer's expected value of the payments may change | `claim_10_8_shared_beliefs` (the expected payments are unchanged for all such payments iff the designer's belief is the common prior) |
| p. 185 | The proposition is not a result on full extraction of the surplus | `claim_10_7_no_full_extraction` |

## Section 10.12 Remarks on the literature (pp. 202-203), and notes to Chapter 10 (p. 237)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 202, note 9 | Linear independence of the beliefs is a stronger condition than condition (i) of Proposition 10.6 | `claim_10_12_linear_independence`, `claim_10_12_converse_false`, `beliefsConvexlyIndependent_of_scoring` |
| Notes 1-8 | References and remarks | Not formalised |

## Section 10.13 Problems (p. 203)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem (a) | A complete proof of Proposition 10.5 | `problem_10_a`, `proposition_10_5_general` |

## Section 10.7.2 Side bets (pp. 185-187)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 185 | With a common prior risk-neutral agents do not bet (Milgrom and Stokey), here for two agents who bet on any event | `claim_10_7_no_bet_common_prior`, `commonPrior_expect`, `commonPrior_sum` |
| pp. 185-187 | The conditions of Proposition 10.7 need inconsistent beliefs: with a common prior they cannot hold | `claim_10_7_common_prior_no_event` |
| p. 186, conditions (i), (ii) | The sets of types that bet and the event on which they bet; the conditions can be satisfied | `TypeSpace.IsBettingEvent`, `betExample_event` |
| Proposition 10.7, p. 186, conditions (i), (ii) | Consequences: `0 ≤ p - ε` and `p + ε ≤ 1` | `TypeSpace.IsBettingEvent.bounds` |
| Proposition 10.7, pp. 186-187 | The mechanism with the bet is Bayesian incentive-compatible; the signs in part (v) are corrected | `proposition_10_7`, `proposition_10_7_general` |
| Proposition 10.7 (v), p. 187 | With the printed signs the proposition is false | `proposition_10_7_printed_false` |
| Proof of Proposition 10.7, p. 187 | The payments of the bet do not interact with the incentives in the original mechanism | `isBayesianIC_add`, `TypeSpace.IsBettingEvent.payment_truthful` |
| Proof of Proposition 10.7, p. 187 | The bet is attractive exactly to the types in `T̂ᵢ` and `T̂ⱼ` | `claim_10_7_bet_attractive`, `TypeSpace.IsBettingEvent.payment_left`, `TypeSpace.IsBettingEvent.payment_right` |
| p. 187 | The payments of the bet add up to zero | `sideBet_sum` |
| p. 187 | The bet can have any size | `claim_10_7_scaled_bet`, `sideBet_scale` |
| p. 187 | Agents with inconsistent beliefs are willing to enter arbitrarily large bets | `claim_10_7_unbounded_bet` |
| p. 187 | The conditions hold if `i` and `j` regard the types of the others as independent of the vector of their own types, but have different beliefs about them | `claim_10_7_independent_beliefs` |
| p. 187 | In a large type space this will typically occur unless there is a common prior | Not formalised: "typically" has no precise meaning. On the space of all finite types the conditions cannot hold for all types: `claim_10_7_belief_complete_no_event` |

## Section 10.7.3 Equilibrium outcomes and payoff types (pp. 188-189)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 188 | The correspondence `F(θ)` from payoff types to sets of outcomes | `outcomeSet` |
| Proposition 10.8, p. 188 | If `F(θ)` is a singleton for every `θ`, truth-telling is an ex post Bayesian equilibrium of the reduced direct mechanism `F` | `proposition_10_8` |
| Proof of Proposition 10.8, p. 188 | The utility of a type who is certain of the payoff types of the others | `interimUtility_certain_payoffTypes`, `truthfulReduced_expost` |
| p. 188 | To implement a unique outcome one can restrict attention to reduced direct mechanisms and ex post Bayesian equilibria | `claim_10_7_expost_iff` |
| p. 188 | The projection `F̂(θ)` | `allocationSet` |
| p. 189 | It is weaker to require that `F̂(θ)` is a singleton than that `F(θ)` is | `claim_10_7_projection`, `claim_10_7_projection_strict` |
| Proposition 10.9, p. 189 | The quasi-linear case, with a stronger assumption on the type space | `TypeSpace.HasSharedCertainties`, `proposition_10_9` |
| Proposition 10.9, p. 189 | The type spaces to which it applies, among them the space of all finite types | `finiteTypes_sharedCertainties`, `TypeSpace.LargeVarietyOfCertainties.shared`, `proposition_10_9_finite_types` |
| Proposition 10.9, p. 189 | A large variety of certainties is not enough | `proposition_10_9_printed_false`, `certaintyExample_equilibrium`, `certaintyExample_allocation` |
| p. 189 | The transfer of agent `i` for `θ` is a transfer that he expects to make in the original mechanism for some type with the payoff type `θᵢ` | `proposition_10_9` (second part), `equilibriumPayment` |
| p. 189 | Robust implementability with transfers is ex post implementability in the sense of Chapter 9 | `claim_10_7_expost_iff_transfers` |

## Section 10.8 Robust mechanism design with a common prior (pp. 189-190)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 189-190 | The designer is a Bayesian decision maker whose belief is the common prior | `designerObjective` |
| p. 190 | The construction of an optimal mechanism: solve the problem with the incentive constraints between types with the same belief only, then change the payments with Proposition 10.6 | `claim_10_8_two_steps`, `IsBayesianIC.payoffTypeIC` |
| p. 190 | In the first step the incentive constraints can be treated for each vector of belief types separately | `claim_10_8_belief_vectors` |
| p. 190 | Conditional on belief types, payoff types are independent | `TypeSpace.proposition_10_1` |
| p. 190 | The methods of Chapter 3 give the optimal mechanism for a given vector of belief types | Not formalised: a reference to a method; the case of Section 10.2 is solved in `claim_10_2_optimal` |
| p. 190 | Expected revenue is unchanged only if the designer shares the beliefs of the agents | `claim_10_8_shared_beliefs` |
| p. 190 | Other auction settings, public goods and bilateral trade; simplicity of the mechanisms | Not formalised: discussion |

## Section 10.9 Robust mechanism design without a common prior (pp. 191-193)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 191 | Reasons for an approach without a prior of the designer | Not formalised: discussion |
| Definition 10.14, p. 191 | Welfare function | `WelfareFunction` |
| p. 191 | The partial order on `ℝᵐ` | `claim_10_9_vector_order` |
| Definition 10.15 (1), p. 192 | Ex post Pareto welfare | `exPostParetoWelfare` |
| Definition 10.15 (2), p. 192 | Interim Pareto welfare | `interimParetoWelfare`, `interimParetoWelfare_eq`, `interimParetoWelfare_directOf` |
| Definition 10.15 (3), p. 192 | Revenue | `revenueWelfare` |
| Definition 10.16, p. 192 | The ranking of mechanisms and equilibria; dominance | `RanksAbove`, `Dominates` |
| pp. 192-193 | The ranking is a partial order | `claim_10_9_partial_order` |
| p. 193 | The designer prefers a mechanism which is ranked higher whatever her beliefs are, if she does not ignore type vectors | `claim_10_9_any_belief` |
| p. 193 | First source of incompleteness: the objective is an incomplete order | `claim_10_9_incomplete_pareto` |
| p. 193 | Second source of incompleteness: the comparison is not uniform across the type space | `claim_10_9_incomplete_types` |
| p. 193 | The set of undominated mechanisms | `undominatedMechanisms` |
| Not in the book | The relation between the ex post and the interim ranking | `claim_10_9_expost_interim` |

## Section 10.10 Conceptual problems in the quasi-linear case (pp. 193-195)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 193 | Bets of arbitrary size can be built into every mechanism | `exists_improvement`, `finiteTypes_bettingCycle`, `matchBet_equilibrium` |
| p. 193 | The other types choose optimally: an equilibrium with prescribed strategies for some types | `exists_equilibrium_prescribed` |
| p. 193 | Interim expected utility can be increased without limit | `claim_10_10_utility_unbounded` |
| Proposition 10.10, pp. 193-194 | Single unit auction, interim Pareto welfare: every mechanism is dominated, and no mechanism is undominated | `proposition_10_10`, `proposition_10_10_empty`, `unitAuction_feasible_nonempty` |
| Proposition 10.10, pp. 193-194 | Without a restriction on the payments a lump sum is enough | `claim_10_10_lump_sum` |
| p. 194 | The same for other problems with quasi-linear utility, such as public goods and bilateral trade | `claim_10_10_other_problems` |
| p. 194 | The space of all finite types contains sufficiently inconsistent beliefs | `finiteTypes_bettingCycle` |
| p. 194 | The designer can charge arbitrarily large fees for arranging bets | `claim_10_10_fees_unbounded` |
| p. 194 | The agents could bet without the designer | Not formalised: outside of the model, as the book says |
| Proposition 10.11, p. 194 | Single unit auction, ex post revenue: every mechanism is dominated, and no mechanism is undominated | `proposition_10_11`, `proposition_10_11_empty` |
| p. 195 | The ex post sum of utilities is not affected by transfers | `claim_10_10_surplus_transfers`, `claim_10_10_agents_sum` |
| p. 195 | For this objective there are no analogues of the two nonexistence results | `claim_10_10_surplus`, `claim_10_10_surplus_auction` |

## Section 10.12 Remarks on the literature (pp. 202-203), and notes to Chapter 10 (p. 237)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 202-203, on Sections 10.7-10.10 | Sources of the results; related work on robust implementation and on undominated mechanisms | Not formalised: statements about the literature |

## Section 10.13 Problems (p. 203)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem (b) | Bilateral trade: a choice of the price by the seller dominates a fixed price, as printed for ex post Pareto welfare | `problem_10_b`, `problem_10_b_finite_types` |
| Problem (b) | The equilibrium in which the seller uses the low price dominates for interim Pareto welfare, and never for ex post Pareto welfare | `problem_10_b_interim`, `problem_10_b_never_expost` |
| Problem (c), first part | A mechanism which interim Pareto dominates the constant mechanism of Problem 9.6 (c) | `problem_10_c`, `problem_10_c_general`, `problem_10_c_weak` |
| Problem (c), second part | It does not dominate the constant mechanism for ex post Pareto welfare | `problem_10_c`, `problem_10_c_general` |

## 10.11 Voting revisited (pp. 195-201)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 195 | Agents, candidates, lotteries over candidates, private values, no indifference. Any finite sets of agents and candidates | `votingUtility`, `typeUtility`, `typeUtility_injective`, `bestOf`, `worstOf`; expected utility `interimUtility_voting`, `interimUtility_voting_self` |
| p. 195 | Every utility function without ties belongs to a payoff type | The hypothesis that the maps `U i` are surjective; instance `voting_model_instance` |
| p. 195 | The results generalise to any number of agents, and Propositions 10.13 and 10.14 to any finite number of candidates (stated without proof) | `proposition_10_12`, `proposition_10_13_general`, `proposition_10_14_general`, `proposition_10_15_general` |
| p. 195 | It is not known whether Proposition 10.15 generalises to more than three candidates | It does: `proposition_10_15_general`, by `truthful_equity` |
| p. 195 | Positive and negative unanimity are implied by, but weaker than, ex post Pareto efficiency | `Borgers.RobertsHylland.claim_10_11_pareto_unanimity`, `Borgers.RobertsHylland.claim_10_11_pareto_stronger` |
| Definition 10.17 (i), p. 196 | Positive unanimity | `PositiveUnanimity` |
| Definition 10.17 (ii), p. 196 | Negative unanimity | `NegativeUnanimity` |
| (10.9), (10.10), p. 196 | The probability of a candidate as a sum over the strategy vectors | `equation_10_9` |
| Definition 10.18, (10.11), p. 196 | Random dictatorship | `IsDictatorial`; two agents `isDictatorial_two_iff`, `bookWeights` |
| Proposition 10.12, p. 196 | Hylland's theorem: with a large variety of certainties, a finite mechanism with a belief-independent equilibrium satisfies both unanimity conditions if and only if it is a random dictatorship | `proposition_10_12`; two agents and three candidates `proposition_10_12_book`; instance `proposition_10_12_instance`. The proof is in `Borgers.RobertsHylland.proposition_10_12` |
| Proposition 10.12 | Translation of beliefs, strategies and equilibria | `beliefMeasure`, `integral_beliefMeasure`, `toCandidateLottery`, `mechanismOutcome_eq`, `isBayesianMechanismEquilibrium_of` |
| Definition 10.19, p. 197 | `p`-random dictatorship: mechanism, formula (ii), strategies | `dictatorship`, `definition_10_19_weights`, `dictatorStrategy`, `dictatorStrategy_unique` |
| Definition 10.19, p. 197 | The strategies are an equilibrium on every type space, belief-independent, and a random dictatorship | `randomDictatorship_equilibrium`, `randomDictatorship_beliefIndependent`, `randomDictatorship_isDictatorial`, `dictatorship_weights` |
| p. 197 | It is enough to consider the random dictatorships of Definition 10.19 | `claim_10_11_without_loss`, `outcomeAt_eq_of_dictatorial` |
| p. 197 | The welfare functions of the section | `ranksAbove_interim_iff`, `ranksAbove_expost_iff`, `ranksAbove_equity_iff` |
| Endnote 8, p. 197 | If a weight is one, no mechanism is ranked above dictatorship by interim Pareto welfare. False on the space of finite types; true with a common prior | `endnote_8_printed_false`; `endnote_8_common_prior` |
| Definition 10.20, p. 197 | `p`-random dictatorship with compromise | `StrictRanking`, `CompromiseStrategy`, `agreed`, `choiceSet`, `pick`, `compromise` |
| Definition 10.20 (ii), p. 197 | The probabilities without an acceptable candidate | `definition_10_20_fallback` |
| Definition 10.20 (iii), p. 197 | The probabilities with acceptable candidates | `definition_10_20_compromise`, `definition_10_20_outside` |
| p. 198 | A strategy which does not list the most preferred candidate is weakly dominated | `claim_10_11_add_best`; `IsWeaklyDominatedBy` |
| p. 198 | A strategy with an untrue ranking of the acceptable candidates is weakly dominated. True if the weight of the agent is positive | `claim_10_11_true_ranking`; false for weight zero: `claim_10_11_true_ranking_zero_weight` |
| p. 198 | Truthful strategies | `IsTruthful`, `IsTruthfulProfile` |
| p. 198 | Not all weakly dominated strategies are ruled out | `claim_10_11_drop_worst`; every strategy has a truthful substitute without the worst candidate: `improve_le` |
| p. 198 | In a truthful equilibrium, on any type space, no type expects less than from random dictatorship | `claim_10_11_truthful_interim` |
| p. 198 | It is always an equilibrium that all types accept only their best candidate | `claim_10_11_singleton_equilibrium` |
| p. 198 | The improvement is a consequence of belief-dependent strategies, not of a violation of unanimity | `claim_10_11_belief_dependent` |
| p. 198 | The space of finite types has a large variety of certainties | `finiteTypes_largeVariety` |
| Proposition 10.13, p. 199 | For `p ∈ (0, 1)`, `p`-random dictatorship with compromise has an equilibrium on the space of finite types which interim Pareto dominates `p`-random dictatorship and satisfies positive and negative unanimity | `proposition_10_13`; any agents, candidates, weights and type spaces `proposition_10_13_general`; also `p = 0, 1`: `proposition_10_13_all_weights` |
| Proposition 10.13, proof | The property of the type space: it contains the finite type spaces | `TypeSpace.ContainsFiniteSpaces`, `finiteTypes_containsFiniteSpaces`, `exists_two_types` |
| Proposition 10.13, proof | Existence of the equilibria outside the special types | `exists_equilibrium_restricted`, `exists_truthful_equilibrium`, `exists_two_type_equilibrium`, `exists_compromise_equilibrium` |
| Proposition 10.13, proof | The utilities `1, η, 0` and `0, η, 1`; the outcome `b` | `agreementPayoffs`, `claim_10_11_agreement_outcome` |
| Proposition 10.13, proof | The two types are a minimal belief-closed subset of the space of finite types | `claim_10_11_minimal_closed` |
| Proposition 10.13, proof | For `1/2 < η < 1` both players prefer `b` to random dictatorship. False; the condition is `η > max p (1 - p)` | `claim_10_11_agreement_printed_false`; `claim_10_11_agreement_preferred_iff` |
| Proposition 10.13, proof | The strategies `{a, b}` and `{c, b}` are an equilibrium of these types. The condition is `η ≥ max p (1 - p)` | `claim_10_11_agreement_equilibrium_iff` |
| Proposition 10.13, proof | Outside the special types any equilibrium in truthful strategies can be used. False | `proposition_10_13_proof_printed_false`, `exists_truthful_equilibrium_worst` |
| Proposition 10.14, pp. 199-200 | No mechanism with an equilibrium on the space of finite types ex post Pareto dominates `p`-random dictatorship, `p ∈ [0, 1]` | `proposition_10_14`; any agents, candidates (at least two), weights, mechanisms and type spaces with `TypeSpace.CertainOfTypes`: `proposition_10_14_general` |
| Proposition 10.14, proof | The type who is certain of the types of the others, with the utilities `1`, `1 - ε`, `0`, and his deviation | `exists_blocking_utility`, `outcome_ge_of_certain`, `TypeSpace.IsBeliefComplete.certainOfTypes` |
| Definition 10.21, p. 200 | Ex post equity | `equityOf`, `equityWelfare` |
| Proposition 10.15, p. 200 | For `p ∈ [0, 1]`, `p`-random dictatorship with compromise has an equilibrium in truthful strategies on the space of finite types which dominates `p`-random dictatorship in terms of ex post equity | `proposition_10_15`; any agents, candidates (at least three), weights and type spaces `proposition_10_15_general`; both propositions with the same equilibrium `proposition_10_13_15_general` |
| Proposition 10.15, proof, p. 200 | Welfare one half for `b`; welfare of random dictatorship (printed 1, correct 0) | `claim_10_11_agreement_equity` |
| Proposition 10.15, proof, p. 200 | The set `{a, b}` printed for player 2 | `claim_10_11_printed_sets_false` |
| Proposition 10.15, proof, p. 200 | The types of the proof of Proposition 10.13 for `p = 0` and `p = 1`: no equilibrium | `claim_10_11_agreement_degenerate` |
| Proposition 10.15, proof, p. 200 | Truthful strategies never give less ex post equity than random dictatorship. False; true if nobody lists his worst candidate | `proposition_10_15_proof_printed_false`; `truthful_equity`, `equityOf_pick_ge` |
| Proposition 10.15, proof, p. 201 | First case: the same best candidate | `claim_10_11_common_best` |
| Proposition 10.15, proof, p. 201 | Second case: the same worst candidate. The other candidates have the probabilities `p` and `1 - p`, not 0.5 | `claim_10_11_common_worst`; `claim_10_11_half_printed_false` |
| Proposition 10.15, proof, p. 201 | Third case: the best candidate of one agent is the worst one of the other | `claim_10_11_top_is_bottom` |
| Proposition 10.15, proof, p. 201 | Third case: random dictatorship yields welfare zero. False | `claim_10_11_zero_welfare_printed_false` |
| Endnote 7, p. 196 | Sources of Hylland's theorem | Not formalised: a reference |

## 10.12 Remarks on the literature, on Section 10.11 (p. 202)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 202 | Relation of random dictatorship with compromise to approval voting and to the mechanism of Heitzig and Simmons | Not formalised: verbal comparison with other papers |
