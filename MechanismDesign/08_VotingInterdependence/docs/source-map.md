# Source map: Voting and informational interdependence (Chapters 8-9)

Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015), Chapters 8-9 (pp. 141-163). Lean names are relative to `Borgers.VotingInterdependence`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 8.1 Introduction (pp. 141-142)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 141 | With transferable utility and equal welfare weights, payments between agents are welfare neutral | Not formalised here: a remark on the quasi-linear models of the other projects |

## Section 8.2.1 Setup (pp. 142-143)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 142 | The set of all linear orders over `A`, the strict order derived from a linear order, preference profiles | `LinearPref`, `StrictlyPrefers`, `PrefProfile`, `strictlyPrefers_iff`, `exists_linearPref`, `exists_top` |
| Definition 8.1, p. 142 | Direct mechanism | `DirectMechanism` |
| Definition 8.2, p. 143 | Dominant strategy incentive compatibility | `IsDSIC` |
| p. 142 | The revelation principle for dominant strategies | `claim_8_2_revelation_principle`, `claim_8_2_truth_dominant` |
| p. 143 | The alternatives may be lotteries, so randomisation is not excluded | Not formalised: a remark on the interpretation of `A` |
| p. 143 | Examples of domain restrictions: a set of candidates ranked above or below all others; von Neumann-Morgenstern preferences | Not formalised: no claim is made; the definitions for an arbitrary domain are `IsDSICOn`, `IsDictatorialOn`, `IsMonotoneOn`, `IsSetMonotoneOn`, `RespectsUnanimityOn` |

## Section 8.2.2 The Gibbard-Satterthwaite theorem (pp. 143-145)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 8.3, p. 143 | Dictatorial mechanism | `IsDictatorial` |
| Proposition 8.1, p. 143 | With at least three alternatives and range `A`: incentive-compatible if and only if dictatorial | `proposition_8_1`, `proposition_8_1_general`, `proposition_8_1_instance` |
| Proposition 8.1 | Agreement with Proposition 23.C.3 of MWG, derived from Proposition 8.1 | `gibbard_satterthwaite_utility_form` |
| p. 144 | The range of `f` may be a strict subset of `A` | `claim_8_2_range` |
| p. 144 | Preferences over alternatives that are never chosen have no influence | `claim_8_2_irrelevant_alternatives` |
| p. 144 | With two alternatives the result is false: majority voting is incentive-compatible | `claim_8_2_majority_dsic`, `claim_8_2_majority_range` |
| p. 144 | Majority voting is not dictatorial | `claim_8_2_majority_not_dictatorial`, `claim_8_2_majority_not_dictatorial_of_three`, `claim_8_2_majority_not_dictatorial_printed_false` |
| p. 144 | The number of alternatives for which the theorem holds, with at least two agents | `claim_8_2_exact_number` |
| p. 144 | The sufficiency part of Proposition 8.1 is obvious | `claim_8_2_sufficiency` |
| Definition 8.4, p. 144 | Monotone mechanism | `IsMonotone` |
| Proposition 8.2, pp. 144-145 | Incentive compatibility implies monotonicity | `proposition_8_2`, `dsic_single_change` |
| Definition 8.5, p. 145 | Set-monotone mechanism | `IsSetMonotone` |
| Proposition 8.3, p. 145 | Monotonicity implies set-monotonicity | `proposition_8_3` |
| Definition 8.6, p. 145 | Respecting unanimity | `RespectsUnanimity` |
| Proposition 8.4, p. 145 | A monotone mechanism with range `A` respects unanimity | `proposition_8_4` |

## Section 8.2.3 Every monotone direct mechanism is dictatorial (pp. 145-149)

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 8.5, pp. 146-149 | With at least three alternatives and range `A`, a monotone mechanism is dictatorial | `proposition_8_5`, `proposition_8_5_general`, `dictatorial_of_monotone_fin` |
| p. 146 | There is a dictator for every alternative | `dictator_for` |
| Figure 8.1 | Agent `n` ranks `a` first, all others rank it last; `a` is chosen | `profile_8_1`, `figure_8_1` |
| Figure 8.2 | All agents rank `a` first and `b` last; `a` is chosen | `switchedProfile`, `figure_8_2` |
| Figure 8.3 | `b` moves to second place for an agent; `a` is chosen | `raisedProfile`, `figure_8_3` |
| Figure 8.4 | `b` moves to first place for that agent; `a` or `b` is chosen | `figure_8_4` |
| Figures 8.5, 8.6 | The first agent for whom the choice switches from `a` to `b` | `pivotal_agent`, `all_switched` |
| Figure 8.7 | `a` is chosen | `profile_8_7`, `figure_8_7` |
| Figure 8.8 | `b` is chosen | `profile_8_8`, `figure_8_8` |
| Figure 8.9 | `a` is chosen | `profile_8_9`, `figure_8_9` |

## Section 8.3 Restricted domains (pp. 149-151)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 149 | Single-peaked preferences and their domain | `IsSinglePeakedAt`, `IsSinglePeaked`, `singlePeakedProfiles`, `isSinglePeaked_fin_iff`, `isSinglePeaked_iff_mwg`, `exists_singlePeaked` |
| p. 149 | The definition as printed | `IsSinglePeakedPrinted`, `singlePeaked_printed_iff`, `singlePeaked_printed_no_onto` |
| Section 8.3 | Where the proof of Proposition 8.5 fails on this domain | `claim_8_3_interior_not_worst`, `claim_8_3_figure_8_1`, `claim_8_3_proposition_8_5_fails` |
| Proposition 8.6, p. 150 | On the single-peaked domain there are incentive-compatible, nondictatorial mechanisms with range `A` | `proposition_8_6`, `proposition_8_6_instance`, `proposition_8_6_one_agent_printed_false` |
| p. 150, odd `N` | The median voting mechanism | `medianRule`, `medianOf`, `le_medianOf_iff`, `proposition_8_6_odd` |
| p. 150 | The median as a function of one agent's report: the range of possible medians | `claim_8_3_median_range`, `median_between` |
| p. 150, even `N` | The median with one additional fixed vote | `phantomMedian`, `proposition_8_6_even` |
| p. 151 | With quasi-linear utility there are simple incentive-compatible rules such as the fixed-price rule for bilateral trade | `claim_8_3_fixed_price` |
| p. 151 | Hylland's theorem on random dictatorships | Not formalised here: it is Proposition 10.12, in the project on the theorems of Roberts and Hylland |

## Section 8.4 Bayesian incentive compatibility (pp. 151-152)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 151 | The compromise problem: types, mechanisms, utilities, Bayesian incentive compatibility | `CompromiseTypes`, `CompromiseTypes.law`, `uniformTypes`, `CompromiseMechanism`, `utilityOne`, `utilityTwo`, `IsBIC`, `thresholdMechanism_isBIC` |
| p. 152 | The compromise is efficient when `θ₁ + θ₂ ≥ 1`; `a` and `c` each give a utility sum of 1, so their probabilities are welfare neutral | `claim_8_4_welfare`, `claim_8_4_efficient`, `expectedWelfare_eq`, `claim_8_4_first_best` |
| p. 152 | Equivalence with a public goods model with liquidity constraints | `claim_8_4_public_good` |
| p. 152, Börgers and Postl | No Bayesian incentive-compatible mechanism implements the first best | `claim_8_4_impossibility`, `claim_8_4_impossibility_welfare` |
| p. 152 | The same claim read literally | `claim_8_4_impossibility_printed_false`, `softMechanism_isBIC` |
| p. 152 | Second-best mechanisms: analytical results for parameterised classes and numerical results | Not formalised: no precise statement in the book |

## Section 8.5 Remarks on the literature (pp. 152-153)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 152 | The Gibbard-Satterthwaite theorem is equivalent to Arrow's theorem (Satterthwaite) | Not formalised: named only |
| p. 153 | Moulin's converse of Proposition 8.6: all rules based on the best alternatives are generalised median rules | Not formalised: named only; the easy direction is `problem_8_d_phantoms` |
| p. 153 | Results of Gershkov et al., Dutta et al., Miralles, Jackson and Sonnenschein; matching markets | Not formalised: surveyed without precise statements |
| Endnote 1 | Reny's proof is inspired by a proof of Arrow's theorem by Geanakoplos | Not formalised: historical remark |

## Section 8.6 Problems (pp. 153-154)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 8.6(a), Proposition 8.2 | True on products of individual domains for every range, false on some other sets of profiles | `problem_8_a_proposition_8_2`, `problem_8_a_proposition_8_2_fails` |
| Problem 8.6(a), Proposition 8.3 | True on every domain and for every range | `problem_8_a_proposition_8_3` |
| Problem 8.6(a), Proposition 8.4 | True on every domain for the alternatives in the range; false if the range is smaller than `A` | `problem_8_a_proposition_8_4`, `problem_8_a_proposition_8_4_onto`, `problem_8_a_proposition_8_4_fails` |
| Problem 8.6(b) | The third alternative is used in Figures 8.9 and 8.1 only; without it the last step fails | `problem_8_b`, `figure_8_7`, `figure_8_1` |
| Problem 8.6(c) | A monotone mechanism with range `A` never picks a Pareto-dominated alternative | `problem_8_c` |
| Problem 8.6(d) | Other incentive-compatible, nondictatorial rules on the single-peaked domain | `problem_8_d`, `problem_8_d_phantoms`, `limitedRule` |
| Problem 8.6(e) | Compromise when efficient, otherwise `a` or `c` with equal probability: not Bayesian incentive-compatible | `problem_8_e`, `problem_8_e_high`, `problem_8_e_low`, `equalSplitMechanism` |

## Section 9.1 Introduction (pp. 155-156)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 155 | Private values and informational interdependence: the utility of an agent may depend on the information of the others | `IsExPostPrivate`, `expostPayoff`, `interdependentValue` |
| p. 156 | With dependent signals the permissive results of Section 6.4 can be generalized | Not formalised: a remark without a statement; the chapter treats independent signals only |
| p. 156 | With private values efficient rules can be implemented by VCG mechanisms, whatever the dimension of the signals is | `claim_9_3_vcg_private` (arbitrary sets of types) |
| p. 156 | With interdependent values the dimension of the signals is crucial for whether efficient rules can be implemented | `claim_9_1_one_dimension` (one-dimensional signals, two alternatives: ex post implementable if and only if own weight and welfare weight never have opposite signs), against `proposition_9_1_positive` |

## Section 9.2 An example (pp. 156-157)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 156 | The set-up: signals in the unit square, decision rule, transfer rule, incentive compatibility | `interdependentSquare`, `interdependentExamplePayoff`, `IsInterdependentExampleRule`, `IsInterdependentExampleIC` |
| p. 157 | First best rules are those that maximize the sum of the utilities | `IsInterdependentExampleFirstBest`, `interdependentExampleWelfare`, `claim_9_2_first_best` |
| p. 157, note 1 | The transfer is constant on the set of reports that lead to the same decision (taxation principle) | `claim_9_2_constant_payment` |
| p. 157 | For every `θ₁` in `(0, 1)` some report `θ₂` leads to `a` and some to `b` | `claim_9_2_two_reports` |
| (9.1), p. 157 | Agent 1 must be indifferent: `t_a - t_b = θ₁ - 0.5` for all `θ₁` in `(0, 1)` | `equation_9_1` |
| p. 157 | The first best cannot be implemented | `claim_9_2_impossible`, `claim_9_2_impossible_ae` (also not almost surely, if the distribution has full support) |
| p. 157 | What incentive compatibility allows in the example | `claim_9_2_monotone`, `claim_9_2_implementable` (if and only if the decision is increasing in `θ₁`, whatever `θ₂` is) |
| p. 157 | No instrument elicits a component of the signal without implications for the payoff of the agent | `claim_9_2_dimension` (the decision does not depend on `θ₂` except for countably many `θ₁`, and the utility never does) |
| p. 157 | First extension of Jehiel and Moldovanu: signals relevant for others but not for the agent himself | `claim_9_2_irrelevant_component`, `claim_9_2_extension_instance`; without any own relevance the claim is false: `claim_9_2_no_own_relevance` |
| p. 157 | Second extension: signals relevant for the agent and the others with different weights | `proposition_9_1` and its variants, see Section 9.3 |

## Section 9.3 Impossibility of implementing welfare-maximizing decision rules (pp. 158-161)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 158 | The signals: independent, with positive densities on the cube | `interdependentCube`, `IsInterdependentPrior`, `interdependentUniform_prior` |
| p. 158, note 2 | General convex signal spaces in the paper of Jehiel and Moldovanu | Not formalised: a reference to the literature |
| (9.2), p. 158 | The utility functions | `interdependentValue`, `interdependentWeight`, `interdependentWelfare`, `interdependentWelfare_eq` |
| p. 158 | The linear form is not essential for the argument | Not formalised: no general form is stated |
| p. 158 | Direct mechanisms, interim probabilities and interim transfers | `IsInterdependentRule`, `interdependentProb`, `IsInterdependentTransfer`, `interdependentInterim`, `interdependentPayment`, `interdependentInterim_eq` |
| p. 158 | Bayesian incentive compatibility | `IsInterdependentBIC`, `interdependentBIC_iff` |
| p. 158 | First best rules | `IsInterdependentFirstBest`, `exists_interdependentFirstBest` |
| (9.3), p. 159 | The VCG transfers of Chapter 7 | `expostGroves` |
| (9.4), p. 159 | With private values the utility is true welfare minus a term which the agent cannot influence, and truth-telling is optimal | `equation_9_4`, `claim_9_3_vcg_private` |
| (9.5), (9.6), p. 159 | The same transfers with interdependent values, and the utility they lead to | `expostGroves`, `equation_9_6` |
| p. 159 | The utility is then no longer aligned with true welfare | `claim_9_3_vcg_misaligned`, `claim_9_3_vcg_fails` (example of Section 9.2, all functions `τ`) |
| Proposition 9.1, pp. 159-160 | No first best mechanism is Bayesian incentive-compatible | `proposition_9_1` |
| Proposition 9.1 | Instances with uniform signals | `proposition_9_1_instance_three` (all conditions as printed, three agents), `proposition_9_1_instance_two` (two agents, local version) |
| p. 160 | The first condition can be much weakened; one type of the agent is sufficient | `proposition_9_1_local`, `proposition_9_1_rigidity` (no regularity), `proposition_9_1_primitive`, `proposition_9_1_positive` (conditions on weights and densities only) |
| p. 159 | When the first condition can hold at all | `InterdependentCondition`, `claim_9_3_condition_single_agent`, `claim_9_3_condition_two_agents`, `proposition_9_1_instance_three` |
| p. 159 | Whether the first condition can hold for two agents with unbounded densities | OPEN: `claim_9_3_condition_two_agents` uses bounded densities |
| p. 160 | The second condition holds with probability one for randomly chosen weights | `claim_9_3_generic` (at least two agents), `claim_9_3_single_agent` (never with one agent) |
| p. 160 | Earlier impossibility results needed individual rationality or budget balance | Not formalised: a comparison; `proposition_9_1` has no such requirement |
| (9.7), p. 160 | Envelope Theorem for the interim utility | `equation_9_7`, `interdependentIndirect_hasFDerivAt` |
| (9.8)-(9.10), pp. 160-161 | The cross derivatives are equal, and the ratio of the weights | `equation_9_10` |
| p. 161 | If utilities were equal to welfare, the first best rule would be incentive-compatible without transfers | `interdependentFirstBest_truthful` |
| (9.11), p. 161 | The same ratio with the weights of welfare | `equation_9_10` applied to `interdependentWeight` |
| p. 161 | The contradiction | `proposition_9_1_local`, `proposition_9_1` |

## Section 9.4 Characterizing all incentive-compatible mechanisms (pp. 161-163)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 161-162 | Second-best and revenue-maximizing mechanisms as a question | Not formalised: no claim is made; for the example see `problem_9_a` |
| p. 162 | Interim expected utilities are convex | `claim_9_4_convex` |
| p. 162 | They are determined by the decision rule up to a constant | `claim_9_4_determined` |
| p. 162 | A rule is part of a Bayesian incentive-compatible mechanism if and only if at the interim level it generates subgradients of convex functions | `claim_9_4_implementable` |
| p. 162, note 3 | Ex post incentive compatibility | `IsExPostIC` |
| p. 162 | Truth-telling is then a Bayesian equilibrium for every belief, also for beliefs that are not product measures | `claim_9_4_beliefs` (if and only if) |
| p. 162 | With private values: ex post equilibrium if and only if dominant strategy | `claim_9_4_private_values`; in general `claim_9_4_dominant_expost`, `claim_9_4_expost_not_dominant` |
| p. 162 | Characterizations of Chapter 5 for ex post incentive compatibility | `claim_9_4_expost_sections`, `claim_9_4_expost_implementable` |
| p. 162 | Jehiel et al.: for generic utility functions only constant rules can be implemented | OPEN in this generality: the book states neither the class of utility functions nor the notion of genericity. An explicit class: `claim_9_4_only_constant`, `claim_9_4_only_constant_instance` |
| p. 162 | The finding does not hold for the utility functions (9.2) | `claim_9_4_linear_implementable`, `claim_9_4_linear_nonconstant` |
| p. 163 | The agents without influence are willing to reveal their information | `claim_9_4_dictator_others` |
| pp. 162-163 | Dictatorial rules are not ex post incentive-compatible | `claim_9_4_dictator`, `claim_9_4_dictator_not_expost`, `claim_9_4_dictator_instance` |

## Section 9.5 Remarks on the literature (p. 163)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 163 | Origin of the example, of Proposition 9.1 and of Section 9.4 | Not formalised: references |

## Section 9.6 Problems (p. 163)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem (a) | The second-best mechanism of the example, for every distribution of the signal | `interdependentPriceRule`, `interdependentPriceRule_ic`, `problem_9_a` |
| Problem (a) | Independent components, `θ₁` without atoms: `a` if `θ₁ > 1 - E θ₂`, payment `1/2 - E θ₂`, unique almost surely | `problem_9_a_independent` |
| Problem (a) | Uniform distribution: agent 1 decides, no payments, welfare `9/8`; the first best has `7/6` | `problem_9_a_uniform`, `problem_9_a_uniform_first_best` |
| Problem (b) | All ex post equilibria of the second-price auction with common values | `problem_9_b`, `expost_auction_iff`, `problem_9_b_interval`, `problem_9_b_reply` |
| Problem (b) | Symmetric, linear and degenerate equilibria | `problem_9_b_symmetric`, `problem_9_b_linear`, `problem_9_b_degenerate` |
| Problem (c) | Without money a deterministic mechanism is ex post incentive-compatible if and only if it is constant | `problem_9_c` |
