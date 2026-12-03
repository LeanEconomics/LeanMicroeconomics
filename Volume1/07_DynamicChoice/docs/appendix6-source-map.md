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
| A6.1, pp. 485–489 | Examples 1–7, listed below | Pending |
| A6.2, pp. 489–494 | Finite and infinite horizons, histories, feasible contingent strategies, transition laws, induced path probabilities and conditional expected values, including quasi-integrable extended values | Partial foundations. `DiscreteDecisionProblem` isolates nonnegative extended values, discrete transition probabilities, the tower law and contingent pasting. `onePeriodProblem` constructs these laws directly on an arbitrary outcome space, with a binary witness. `extendedExpectation`, `QuasiIntegrable`, `extendedExpectation_difference` and `quasiIntegrable_difference` now supply general signed expectation and decomposition when either expected component is finite. `conditionalPathLaw` now constructs infinite-history laws on arbitrary measurable coordinate spaces via Ionescu–Tulcea, with prescribed marginals, uniqueness, persistence of past observations and consistency. `conditionalPathLaw_expectation` proves the signed tower law under either finite uniform bound. `trajectoryProblem` now constructs the date-indexed `SignedPathProblem` interface, including support and composition, and proves perfect recall. General feasible history-based strategy selection and contingent pasting remain pending. |
| Proposition A6.1, pp. 494–495 | Bellman's equation for the optimal value and the contingent epsilon-optimal strategy construction | Partial. `bellman_nonnegative` derives the equation from tower/pasting laws. `contingent_expectation_sup` proves interchange of discrete expectation and contingent selection without finite-state, boundedness or attainment assumptions. General signed path-measure implementation remains pending. |
| Definitions A6.2–A6.3, p. 496 | Conserving and unimprovable strategies | Defined as `Conserving` and `Unimprovable` for `DiscreteDecisionProblem`. `SignedConserving` and `SignedUnimprovable` supply the signed definitions on supported conditional kernels with date-indexed history types. `signedUnimprovable_iff_maximum` proves that no profitable one-period deviation is equivalent to the exact maximization equality in the source, using the proved signed tower law. |
| Equations A6.3–A6.4, pp. 496–497 | Iterated preservation and iterated no-improvement inequalities | Partial. `conserving_transitionIterate` and `unimprovable_transitionIterate` prove the finite iteration identities/inequalities for the nonnegative discrete interface. `signed_conservation_iterates` and `signed_no_improvement_iterates` additionally prove the signed iterations under the respective one-sided bounds, from one-step conditions and kernel composition, on date-indexed histories. `trajectoryProblem` supplies these primitive kernel laws from the infinite-history construction; the iteration assertions themselves are derived, not assumed. |
| Proposition A6.4, p. 497 | Every everywhere-optimal strategy is conserving and unimprovable | Partial. `optimal_conserving_unimprovable` proves both implications in the nonnegative discrete interface. `signed_optimal_conserving` additionally proves the conserving implication for general date-indexed signed path kernels under either finite uniform utility bound, with no countability assumption. The signed unimprovability implication still requires contingent pasting/Bellman theory. |
| Proposition A6.5, p. 497 | Both converse implications in finite-horizon problems | Partial. `conserving_optimal_finite` and `unimprovable_optimal_finite` prove both converse implications when terminal-history utility is common to strategies. General signed histories remain pending. |
| Counterexamples, pp. 497–499 | Waiting for reward `(t+1)/(t+2)` versus never taking, and taking reward `-1` versus waiting forever | Pending |
| Definition A6.6 and Proposition A6.7, pp. 499–501 | Upper/lower history envelopes and convergence, conserving optimality under upper convergence and unimprovable optimality under lower convergence | Partial foundations. `upperHistoryEnvelope`, `lowerHistoryEnvelope`, their monotonicity and own-utility bounds are defined over arbitrary complete lattices and history spaces with perfect recall. `conserving_optimal_upper_convergent` and `unimprovable_optimal_lower_convergent` now prove both sufficiency implications from primitive supported kernels, one-step conditions and one-sided monotone convergence, retaining infinite endpoints and arbitrary strategy spaces. Countable partial histories provide envelope measurability. The interface now permits genuinely date-indexed history spaces. `trajectoryProblem` constructs its support/composition laws from Ionescu–Tulcea and proves perfect recall; `constructed_conserving_optimal` and `constructed_unimprovable_optimal` instantiate both implications directly. Countable coordinate spaces suffice even when infinite paths are uncountable. The finite-action existence assertion and common-full-probability-subset adapter remain pending, so the source item is still partial. |
| Proposition A6.8, pp. 501–504 | Positive, negative and bounded discounted rewards, extended values, geometric envelope bounds and continuation-value bookkeeping | Partial. The positive-reward lower-convergence results remain complete. `discounted_upper_envelope_bound` and `discounted_lower_envelope_bound` now prove the exact `2 M δ^t / (1 - δ)` estimates over arbitrary compatible histories; `discounted_upper_envelope_converges` and `discounted_lower_envelope_converges` prove part (c)'s convergence assertions, including `δ = 0`. `BoundedSignedBridge` identifies real and extended utilities/expectations. `negative_rewards_upper_convergence` completes the negative-reward envelope argument, including minus infinity. `proposition_A6_8a`, `proposition_A6_8b` and `proposition_A6_8c` give all three strategy-optimality sufficiency implications through `SignedPathProblem`. `constructed_discounted_optimal` directly connects part (c) to the constructed infinite-history laws. Finite-action existence, common-full-probability-subset handling and continuation accounting in pp. 503–504 remain pending. |
| A6.6, pp. 504–506 | State reduction and laws of motion conditional on the current state and action | Pending |
| A6.7, pp. 506–509 | Finite-horizon backward induction and the literal consumption/parking examples | Pending |
| A6.8, pp. 509–512 | Stationary environments and strategies, stationary Bellman equation, bounded fixed-point uniqueness | Pending |
| A6.9, pp. 512–516 | Unimprovability method for infinite-horizon solutions, job search, consumption and the button machine | Pending |
| Definition A6.9 and Proposition A6.10(a–d), pp. 516–518 | Upper/lower transience, policy improvement, comparison against lower-transient alternatives and optimality of conserving upper-transient strategies | Pending |
| Proposition A6.11, pp. 519–520 | Convergence of truncated strategy values under the one-sided uniform bound on the positive or negative total reward | General analytic convergence complete. `proposition_A6_11` proves the book's one-sided uniform-bound result on arbitrary measurable path spaces and probability laws, permitting mixed signs and either infinite endpoint. `signed_strategy_value_converges` proves the stronger sufficient condition of one finite expected cumulative component. `signedTruncatedReward_decomposition`, `signedTotalValue_decomposition` and `signed_reward_path_converges` connect the literal finite real sums, canonical extended expectations and infinite utility. `signed_strategy_value_converges_scaled_from_date` covers every date and positive discount normalization. The construction and signed tower law for a given measurable transition system are now available in `ConditionalPaths`; full strategy feasibility/pasting and integration remain open under A6.2. |
| Counterexample, p. 520 | Delayed unavoidable loss, failure of interchange of optimization and horizon limits | Complete literal construction in `DelayedLoss`. Every fixed countdown plan has total value `-1`, each finite-horizon optimum is `0`, and their limit differs from the infinite-horizon optimum. |
| Proposition A6.12(a–b), pp. 520–521 | Lower bound on limiting optimal truncated values and convergence under positive or bounded discounted rewards | General analytic statements complete. `proposition_A6_12a` covers arbitrary signed extended strategy values, including both infinite endpoints. `positive_optimal_value_converges` proves the positive-reward case of part (b). `proposition_A6_12b_discounted` proves the bounded-discounted case with arbitrary nonempty strategy spaces, arbitrary strategy-indexed probability laws and unattained suprema. `discounted_optimal_value_error` gives the uniform bound; `BoundedSignedBridge` identifies the real values with the signed extended definitions. The construction and signed tower law for a given measurable transition system are now available in `ConditionalPaths`; full strategy feasibility/pasting and integration remain open under A6.2. |
| A6.12, pp. 521–527 | Literal applications, especially television purchase and Bayesian bandit | Pending |
| A6.13, pp. 527–528 | Other optimality criteria, nonstandard preference and continuous-time extensions | Expository scope discussion. No assertion that the preceding theorems establish these extensions. |
| A6.14, pp. 528–530 | Multi-armed bandits, index comparison claims, applicability restrictions and complexity | Pending mathematical claims. Expository comparisons need explicit source qualifications. |
| A6.15, pp. 530–533 | Problems 8–11, listed below | Pending |

## Literal applications and concluding problems

| Item | Required mathematical content | Status |
| --- | --- | --- |
| 1, p. 486 | Four-period log consumption, initial wealth 1000, interest 5%, discount 0.9 | Pending |
| 2, pp. 486 and 150–153 | Infinite-horizon square-root consumption, discount 0.9, equiprobable returns 1.05 and 1.12, exact policy and certified printed approximations | Pending |
| 3, pp. 486–487 | Parking, occupancy probabilities 0.9 and 0.7, and unknown occupancy parameter with prior 0.5 | Pending |
| 4, p. 487 | Uniform job offers on `[0,100]`, reservation wage as a function of discount, with and without recall | Pending |
| 5, pp. 487–488 | Television prices uniform on `[2000,3000]`, search cost 100, no recall, free recall and costly recall | Pending |
| 6, p. 488 | Two-button machine, exact four payoffs and transition probabilities, discount 0.98 | Pending |
| 7, pp. 488–489 | Bayesian bandit, payout 12, fee 1, good-type success probability 1/3, initial good-type probability 0.8, discount 0.9 | Pending |
| 8(a–b), p. 530 | Button machine with action-based versus action-and-signal-based transitions, policy as a function of discount | Pending |
| 9, pp. 530–531 | Two-state control problem, rewards 1 and 2, return probability 0.9, discount 0.8 | Pending |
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
sides. Finite-action existence, measurable strategy pasting and restriction to a common
full-probability subset are separate outstanding obligations.
