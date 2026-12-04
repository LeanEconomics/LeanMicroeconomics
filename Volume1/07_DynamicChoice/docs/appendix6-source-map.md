# Appendix 6 source inventory

Appendix 6, printed pp. 485–533, belongs to Chapter 7. Its full formalization remains
pending. This checkpoint develops nonnegative discrete Bellman theory, general measurable
positive-reward and one-sided signed convergence, the signed optimal-value liminf bound,
bounded-discounted optimal-value and envelope convergence, and the delayed-loss counterexample.
It also constructs conditional infinite-history laws, proves their signed tower law, and
derives A6.7/A6.8 verification on date-indexed countable partial histories, directly
instantiated by the constructed infinite-history laws.
The entries distinguish these partial results from the general signed, potentially
unbounded theory and from the stationary discounted applications.

| Source | Required development | Status |
| --- | --- | --- |
| A6.1, pp. 485–489 | Examples 1–7, listed below | Examples 1–2 and 6 complete; Examples 3–5 and 7 pending. |
| A6.2, pp. 489–494 | Finite and infinite horizons, histories, feasible contingent strategies, transition laws, induced path probabilities and conditional expected values, including quasi-integrable extended values | Partial foundations. `DiscreteDecisionProblem` isolates nonnegative extended values, discrete transition probabilities, the tower law and contingent pasting. `onePeriodProblem` constructs these laws directly on an arbitrary outcome space, with a binary witness. `extendedExpectation`, `QuasiIntegrable`, `extendedExpectation_difference` and `quasiIntegrable_difference` now supply general signed expectation and decomposition when either expected component is finite. `conditionalPathLaw` now constructs infinite-history laws on arbitrary measurable coordinate spaces via Ionescu–Tulcea, with prescribed marginals, uniqueness, persistence of past observations and consistency. `conditionalPathLaw_expectation` proves the signed tower law under either finite uniform bound. `trajectoryProblem` now constructs the date-indexed `SignedPathProblem` interface, including support and composition, and proves perfect recall. `HistoryStrategy` constructs feasible plans from nonempty sets of next-observation probability laws. `pasteHistoryStrategy` and `controlledProblem_pasting` prove the exact contingent trajectory pasting law. Countable coordinate spaces ensure all finite-history selectors are measurable. `restrictPathProblem` handles the common measurable probability-one subset. `ActionStrategies` now supplies the action-labelled adapter: each history has its own feasible action type and probability law for each action. `actionLawStrategy_surjective` implements every feasible-law plan by pure actions, preserving all conditional laws and optimal values. No measurable selection over uncountable partial histories is claimed. |
| Proposition A6.1, pp. 494–495 | Bellman's equation for the optimal value and the contingent epsilon-optimal strategy construction | Partial. `bellman_nonnegative` derives the equation from tower/pasting laws. `contingent_expectation_sup` proves interchange of discrete expectation and contingent selection without finite-state, boundedness or attainment assumptions. `signed_contingent_sup_lower` and `signed_contingent_sup_upper` prove signed selection with either one-sided bound, retaining infinite values. `controlled_bellman` derives signed Bellman from primitive feasible laws and constructed pasting, on countable coordinate spaces. `bellman_signed_on_full_set` preserves the probability-one qualification. `action_bellman` is the direct primitive-action wrapper. The book sets aside uncountable measurable selection; no claim to solve it is made here. |
| Definitions A6.2–A6.3, p. 496 | Conserving and unimprovable strategies | Defined as `Conserving` and `Unimprovable` for `DiscreteDecisionProblem`. `SignedConserving` and `SignedUnimprovable` supply the signed definitions on supported conditional kernels with date-indexed history types. `signedUnimprovable_iff_maximum` proves that no profitable one-period deviation is equivalent to the exact maximization equality in the source, using the proved signed tower law. |
| Equations A6.3–A6.4, pp. 496–497 | Iterated preservation and iterated no-improvement inequalities | Partial. `conserving_transitionIterate` and `unimprovable_transitionIterate` prove the finite iteration identities/inequalities for the nonnegative discrete interface. `signed_conservation_iterates` and `signed_no_improvement_iterates` additionally prove the signed iterations under the respective one-sided bounds, from one-step conditions and kernel composition, on date-indexed histories. `trajectoryProblem` supplies these primitive kernel laws from the infinite-history construction; the iteration assertions themselves are derived, not assumed. |
| Proposition A6.4, p. 497 | Every everywhere-optimal strategy is conserving and unimprovable | Partial. `optimal_conserving_unimprovable` proves both implications in the nonnegative discrete interface. `signed_optimal_conserving` additionally proves the conserving implication for general date-indexed signed path kernels under either finite uniform utility bound, with no countability assumption. `signed_optimal_unimprovable` proves the other implication from the constructed signed Bellman theorem; `controlledProblem_pasting` supplies its pasting hypothesis from feasible laws. |
| Proposition A6.5, p. 497 | Both converse implications in finite-horizon problems | Partial. `conserving_optimal_finite` and `unimprovable_optimal_finite` prove both converse implications when terminal-history utility is common to strategies. `signed_terminal_value` identifies every conditional value at the terminal date with the observed terminal utility. `signed_conserving_optimal_finite` and `signed_unimprovable_optimal_finite` prove both converses for signed date-indexed histories under either one-sided bound, retaining infinite endpoints. |
| Counterexamples, pp. 497–499 | Waiting for reward `(t+1)/(t+2)` versus never taking, and taking reward `-1` versus waiting forever | Complete. `StoppingPaths` constructs conditional deterministic kernels and their consistency for every pure take/wait plan. `StoppingExamples` proves the literal increasing payoff has supremal value one at every live history, no optimal strategy, and never taking as the unique conserving strategy with actual value zero; it is not unimprovable. For the loss payoff, never taking is optimal everywhere, while always taking is unimprovable but strictly suboptimal. Any cofinal-taking plan is also unimprovable, including the distinct even-date example. |
| Definition A6.6 and Proposition A6.7, pp. 499–501 | Upper/lower history envelopes and convergence, conserving optimality under upper convergence and unimprovable optimality under lower convergence | Partial foundations. `upperHistoryEnvelope`, `lowerHistoryEnvelope`, their monotonicity and own-utility bounds are defined over arbitrary complete lattices and history spaces with perfect recall. `conserving_optimal_upper_convergent` and `unimprovable_optimal_lower_convergent` now prove both sufficiency implications from primitive supported kernels, one-step conditions and one-sided monotone convergence, retaining infinite endpoints and arbitrary strategy spaces. Countable partial histories provide envelope measurability. The interface now permits genuinely date-indexed history spaces. `trajectoryProblem` constructs its support/composition laws from Ionescu–Tulcea and proves perfect recall; `constructed_conserving_optimal` and `constructed_unimprovable_optimal` instantiate both implications directly. Countable coordinate spaces suffice even when infinite paths are uncountable. `controlled_exists_conserving` constructs a single conserving feasible strategy by choosing a maximum from each finite nonempty feasible-law set; `controlled_exists_optimal_upper` proves it optimal under upper convergence. `conserving_optimal_on_full_set`, `unimprovable_optimal_on_full_set` and `controlled_exists_optimal_on_full_set` preserve the common measurable probability-one-subset qualification. `action_exists_conserving`, `action_exists_optimal_upper` and `action_exists_optimal_on_full_set` transfer these results to finite primitive action sets, with no bound on the number of histories or strategies. These are complete in the constructed countable-coordinate action model; no general measurable-selection assertion is made for uncountable partial-history spaces. |
| Proposition A6.8, pp. 501–504 | Positive, negative and bounded discounted rewards, extended values, geometric envelope bounds and continuation-value bookkeeping | Partial. The positive-reward lower-convergence results remain complete. `discounted_upper_envelope_bound` and `discounted_lower_envelope_bound` now prove the exact `2 M δ^t / (1 - δ)` estimates over arbitrary compatible histories; `discounted_upper_envelope_converges` and `discounted_lower_envelope_converges` prove part (c)'s convergence assertions, including `δ = 0`. `BoundedSignedBridge` identifies real and extended utilities/expectations. `negative_rewards_upper_convergence` completes the negative-reward envelope argument, including minus infinity. `proposition_A6_8a`, `proposition_A6_8b` and `proposition_A6_8c` give all three strategy-optimality sufficiency implications through `SignedPathProblem`. `constructed_discounted_optimal` directly connects part (c) to the constructed infinite-history laws. Finite-action existence and common-full-probability-subset handling now follow from `FiniteActionExistence` and `FullProbabilityRestriction`. Continuation accounting in pp. 503–504 remains pending. `zero_discount_optimality_counterexample` proves that its claimed equivalence of original and continuation optimality fails at the permitted zero-discount endpoint; `positive_discount_continuation_order` proves the strictly positive repair for real continuation values. See `corrections.md`. |
| A6.6, pp. 504–506 | State reduction and laws of motion conditional on the current state and action | Pending |
| A6.7, pp. 506–509 | Finite-horizon backward induction and the literal consumption/parking examples | Consumption example complete. `finiteSavings_bellman` proves the exact recursion for every finite remaining horizon and every nonnegative wealth; `finiteSavings_step_attained` and `finiteSavings_choice_feasible` construct the maximizing action. `finiteSavings_terminal_maximum` closes the terminal step. The general state-based recursion and the parking example remain pending. |
| A6.8, pp. 509–512 | Stationary environments and strategies, stationary Bellman equation, bounded fixed-point uniqueness | Pending |
| A6.9, pp. 512–516 | Unimprovability method for infinite-horizon solutions, job search, consumption and the button machine | Partial. Consumption and the literal button machine are complete, including infinite expected-payoff verification and exact policy-improvement calculations; job search and the general stationary reduction remain open. |
| Definition A6.9 and Proposition A6.10(a–d), pp. 516–518 | Upper/lower transience, policy improvement, comparison against lower-transient alternatives and optimality of conserving upper-transient strategies | Partial, with a proved proof gap. `UpperTransient` and `LowerTransient` retain the strategy-specific probability-one bounds and convergence. `PolicyImprovement` proves all four conclusions under an explicit global upper bound for (a,d) or lower bound for (b,c), using almost-sure extended convergence. `TransienceGap` constructs a countable probability model satisfying the printed analytic hypotheses whose upper envelopes converge to zero almost surely while every envelope expectation is infinite. This refutes the proof’s limit-interchange step, not the entire strategic proposition. A fully specified strategic counterexample or a proof under the weaker printed assumptions remains open. See corrections. |
| Proposition A6.11, pp. 519–520 | Convergence of truncated strategy values under the one-sided uniform bound on the positive or negative total reward | General analytic convergence complete. `proposition_A6_11` proves the book's one-sided uniform-bound result on arbitrary measurable path spaces and probability laws, permitting mixed signs and either infinite endpoint. `signed_strategy_value_converges` proves the stronger sufficient condition of one finite expected cumulative component. `signedTruncatedReward_decomposition`, `signedTotalValue_decomposition` and `signed_reward_path_converges` connect the literal finite real sums, canonical extended expectations and infinite utility. `signed_strategy_value_converges_scaled_from_date` covers every date and positive discount normalization. The construction and signed tower law for a given measurable transition system are now available in `ConditionalPaths`; feasible-law strategy pasting is now constructed in `ControlledStrategies`, with the precise scope recorded under A6.2. |
| Counterexample, p. 520 | Delayed unavoidable loss, failure of interchange of optimization and horizon limits | Complete literal construction in `DelayedLoss`. Every fixed countdown plan has total value `-1`, each finite-horizon optimum is `0`, and their limit differs from the infinite-horizon optimum. |
| Proposition A6.12(a–b), pp. 520–521 | Lower bound on limiting optimal truncated values and convergence under positive or bounded discounted rewards | General analytic statements complete. `proposition_A6_12a` covers arbitrary signed extended strategy values, including both infinite endpoints. `positive_optimal_value_converges` proves the positive-reward case of part (b). `proposition_A6_12b_discounted` proves the bounded-discounted case with arbitrary nonempty strategy spaces, arbitrary strategy-indexed probability laws and unattained suprema. `discounted_optimal_value_error` gives the uniform bound; `BoundedSignedBridge` identifies the real values with the signed extended definitions. The construction and signed tower law for a given measurable transition system are now available in `ConditionalPaths`; feasible-law strategy pasting is now constructed in `ControlledStrategies`, with the precise scope recorded under A6.2. |
| A6.12, pp. 521–527 | Literal applications, especially television purchase and Bayesian bandit | Infinite-horizon consumption complete: exact Bellman iteration, finite geometric-limit proof, constructed optimal policy, comparison against arbitrary feasible contingent plans and the Ionescu–Tulcea probability-law bridge. Television purchase and Bayesian bandit remain pending. |
| A6.13, pp. 527–528 | Other optimality criteria, nonstandard preference and continuous-time extensions | Expository scope discussion. No assertion that the preceding theorems establish these extensions. |
| A6.14, pp. 528–530 | Multi-armed bandits, index comparison claims, applicability restrictions and complexity | Pending mathematical claims. Expository comparisons need explicit source qualifications. |
| A6.15, pp. 530–533 | Problems 8–11, listed below | Problems 8–9 complete; Problems 10–11 pending. |

## Literal applications and concluding problems

| Item | Required mathematical content | Status |
| --- | --- | --- |
| 1, p. 486 | Four-period log consumption, initial wealth 1000, interest 5%, discount 0.9 | Complete. `fourDate_budget_iff` proves sequential solvency exactly equivalent to the present-value constraint. `example_1_consumption_optimal` proves global optimality of the exact plan `1000000 / 3439 × (189 / 200)^t`, including zero-consumption alternatives. `finiteSavings_bellman` supplies the backward-induction proof for every remaining horizon, including zero wealth. `fourDateConsumption_backward` identifies the same plan with all four Bellman choices; `example_1_date_two_value` proves the exact displayed value and constant on p. 508. |
| 2, pp. 486 and 150–153 | Infinite-horizon square-root consumption, discount 0.9, equiprobable returns 1.05 and 1.12, exact policy and certified printed approximations | Complete. `sqrtSavings_finite_bellman` proves the literal Bellman iteration; `sqrtSavingsCoefficient_sq` identifies its squared coefficients with finite geometric sums, and `sqrtSavingsCoefficient_converges` proves the exact limit. `fixedFractionPlan` is feasible at every return history and attains that value. `example_2_contingent_optimal` bounds every feasible history-dependent plan. `fairHistoryPathLaw` constructs the infinite fair-return law; `savingsPathUtility_expectation` identifies the reward sum with actual expected infinite utility, and `example_2_path_optimal` proves optimality under that law. Conditional versions cover every observed history. Exact rational bounds certify 12.137869%, 2.87030984 and the initial consumption approximation. |
| 3, pp. 486–487 | Parking, occupancy probabilities 0.9 and 0.7, and unknown occupancy parameter with prior 0.5 | Pending |
| 4, p. 487 | Uniform job offers on `[0,100]`, reservation wage as a function of discount, with and without recall | Pending |
| 5, pp. 487–488 | Television prices uniform on `[2000,3000]`, search cost 100, no recall, free recall and costly recall | Pending |
| 6, pp. 488, 514–516 | Two-button machine, exact four payoffs and transition probabilities, discount 0.98 | Complete. `example_6_optimal` proves always Y maximizes actual expected infinite payoff over all history policies; `example_6_value` gives 355.50. `ButtonPolicyIteration` certifies the initial always-X values, printed rounding, deviations and both improvement steps. |
| 7, pp. 488–489 | Bayesian bandit, payout 12, fee 1, good-type success probability 1/3, initial good-type probability 0.8, discount 0.9 | Pending |
| 8(a–b), p. 530 | Button machine with action-based versus action-and-signal-based transitions, policy as a function of discount | Complete for every discount in [0,1). `problem_8a` proves Y is optimal below 10/11 and X above, with both optimal at the threshold. `problem_8b` proves Y is optimal at every discount for the signal-dependent version. Each result compares actual expected infinite payments against every history-dependent policy, after any observed history. |
| 9, pp. 530–531 | Two-state control problem, rewards 1 and 2, return probability 0.9, discount 0.8 | Complete. `RandomReturnControl.problem_9` compares beta at every visit to X against every full-history policy under constructed infinite path laws. `problem_9_values` gives exact optimal values 230/43 at X and 180/43 at Y; `alpha_gap` gives the strict one-step loss 3/43 for alpha at X. |
| 10, pp. 531–532 | Sequential cost-reducing research, unknown best cost in `{7,4,1}`, success probability 1/2, monopoly production and irreversible research stopping | Pending |
| 11(a–d), pp. 532–533 | Forest harvesting with deterministic growth, random wood prices, irreversible growth cessation and partially observed growth state | Pending |

The reference and existing repository offer useful bounded deterministic and finite-state
Markov infrastructure. Each use requires checking the actual scope against this inventory.

`SignedRewardExamples` is a supplementary nonvacuity check for A6.11: an initial reward
of one followed by an unending sequence of losses of one has positive total one and
negative total magnitude infinity. Its expected truncated values converge to negative
infinity. It does not discharge any of the literal applications in the table above.

## Measurability and verification interfaces

On pp. 492–494 the book explicitly sets aside measurable selection and describes its
proofs as rigorous when the complete-history space is countable. The conditional-law
construction here is more general: given measurable probability kernels, it works on
arbitrary measurable coordinate spaces. This does not supply measurable optimal selectors.

The A6.7 verification interface has a separate partial-history type at every date.
`SignedPathProblem.record` embeds dated observations in their disjoint union for the
history-envelope definitions. `trajectoryProblem` constructs the probability kernels,
their support property and one-step composition law from the original measurable
transitions. The finite conservation and no-improvement conclusions are then proved
by induction, followed by one-sided monotone convergence.

The direct construction-to-optimality wrappers assume countable coordinate spaces,
which ensure countable finite prefixes and hence measurable continuation envelopes.
They do not require countable complete infinite trajectories or bounded rewards on both
sides. Feasible-law strategy pasting, finite-action existence and common-full-probability
restriction are now implemented. Uniform epsilon approximation is essential in the
upper-bounded selection proof: ordinary increasing convergence need not hold when
negative expected values are infinite. The action-labelled adapter is now supplied by `ActionStrategies`. The remaining
general state-reduction, stationary and policy-iteration sections remain partial; the literal applications are tracked individually below.

## The infinite consumption probability model

`ContingentSavingsPlan` assigns wealth and consumption to every finite return history.
Its fields impose only nonnegative consumption, no borrowing and the literal account
law with returns 1.05 and 1.12. A pure policy may depend arbitrarily on the entire
history and on time; the past actions induced by that policy are determined by the
return history. The candidate policy is constructed recursively for every nonnegative
initial wealth. Neither stationarity of competing policies nor their optimality is assumed.

`BinaryPathLaw` constructs complete paths of these histories by Ionescu–Tulcea. Each
transition prepends either return signal with probability one half. Its coordinate
integrals equal the finite branching expectations. Tonelli's theorem identifies the
nonnegative infinite utility integral with the expected reward series. The Bellman bound
proves this series summable for every feasible plan; the candidate attains the exact
bound. The history type is countable, while the complete infinite path space need not be.

## The literal button machine and policy iteration

`ButtonMachine` records the full list of observed button/signal pairs. The action
is chosen from that history before the next random signal is observed. Its
transition probabilities are exactly 3/4 and 1/5, and its realized payments are
10, 0, 15 and 5. `BinaryControlPaths` constructs the infinite history probability
law using the existing Ionescu–Tulcea infrastructure; Tonelli identifies actual
expected random payments with the finite-date expectation series. Nonnegativity
and bounded rewards make this series finite for every discount in [0,1).

The two-state Bellman calculation is then lifted to all history-dependent pure
policies. No stationary restriction or assumed optimal policy is imposed on
competitors. `BinaryControl.fair_expectation` identifies the earlier fair-return
expectation exactly as a special case of the new transition interface.

For the original signal-dependent machine, always Y is optimal, with initial
value 711/2 at discount 49/50. `ButtonPolicyIteration` proves the original
always-X values 105500/461 and 100000/461, certifies the printed roundings 228.85
and 216.92, and checks its one-step deviations. Changing the low-state action to
Y gives values 18650/53 and 350; changing the high-state action to Y then gives
the optimum. All comparisons hold for actual infinite expected payments.

Problem 8(a) instead conditions only on the previous button. Its threshold is
10/11, including indifference at equality. Problem 8(b) has the original
signal-dependent transition and always chooses Y. The printed initial-condition
sentence in 8(a) names button A, but the available buttons are X and Y; its
explicit initial probability 0.75 unambiguously specifies the X state.
The rendered pp. 515 and 530 were checked in addition to the surrounding text.
This completes these examples, not the general state-reduction or policy-iteration
sections and not the other stationary applications.

## Random return control, Problem 9

The rendered pp. 530–531 specify zero reward at Y, return probability 9/10,
rewards one and two at X, and discount 4/5. `RandomReturnControl` preserves each
of these primitives. Histories retain every state, and a competing policy can
choose its action using the complete past. At Y its prescribed action is ignored,
as required by the source. The constructed transition law then yields actual
expected infinite rewards. Beta attains the Bellman bound, with values 230/43
and 180/43; alpha loses 3/43 in its one-step comparison at X.
