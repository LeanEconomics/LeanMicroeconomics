# Corrections and departures: Voting and informational interdependence (Chapters 8-9)

Page and item numbers refer to Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015).

1. **Section 8.2.2, p. 144, voting with two alternatives.** The book says that majority voting "with
   some arbitrary tie-breaking rule" is clearly not dictatorial. Incentive compatibility holds for
   every tie-breaking rule (`claim_8_2_majority_dsic`), but the rule is dictatorial with one agent,
   and with two agents if ties are broken in favour of the first agent's best alternative
   (`claim_8_2_majority_not_dictatorial_printed_false`). It is not dictatorial if ties go to a fixed
   alternative and there are at least two agents, or for any tie-breaking rule if there are at least
   three (`claim_8_2_majority_not_dictatorial`, `claim_8_2_majority_not_dictatorial_of_three`).
2. **Proof of Proposition 8.5, p. 147.** Agent `n` is announced as "a dictator for `b`". The proof
   shows that `n` is a dictator for `a` (`dictator_for`). Since the dictators for all alternatives
   are the same agent, nothing else changes.
3. **Definition of single-peaked preferences, p. 149.** Condition (ii) is printed as: if `ℓ ≤ k(i)`,
   then `ℓ - 1` is preferred to `ℓ`. It should be: `ℓ` is preferred to `ℓ - 1`. As printed, the only
   single-peaked preference is `1, 2, …, K` (`singlePeaked_printed_iff`), and no direct mechanism on
   that domain has range `A` (`singlePeaked_printed_no_onto`). The corrected definition is
   `isSinglePeaked_fin_iff`.
4. **Proposition 8.6, p. 150.** At least two agents are needed. With one agent every dominant
   strategy incentive-compatible mechanism with range `A` is dictatorial, also on the single-peaked
   domain (`proposition_8_6_one_agent_printed_false`). `proposition_8_6` assumes two agents.
5. **Proof of Proposition 8.6, p. 150.** The `(N - 1)/2`-th largest of the other agents' best
   alternatives is called `m₋` and the `(N + 1)/2`-th largest `m₊`, but the argument uses `m₋` as
   the smaller of the two. The names must be exchanged (`claim_8_3_median_range`). These two order
   statistics exist for `N ≥ 3`.
6. **Section 8.4, p. 152, the impossibility result.** "Choice of the compromise with probability 1
   if and only if `θ₁ + θ₂ ≥ 1`" must be read as: with probability 1 if `θ₁ + θ₂ ≥ 1`, and with
   probability 0 otherwise; this is the first best (`claim_8_4_first_best`), and it is not Bayesian
   incentive-compatible (`claim_8_4_impossibility`). Read literally the claim is false: with
   uniformly distributed types there is a Bayesian incentive-compatible mechanism that picks the
   compromise with probability 1 exactly if `θ₁ + θ₂ ≥ 1`, and with probability `θ₁ + θ₂` otherwise
   (`claim_8_4_impossibility_printed_false`).
7. **Problem 8.6(c), p. 154.** There must be at least one agent; with none the premise is empty.
8. **Problem 8.6(e), p. 154.** The alternatives are printed as "A and C"; they are `a` and `c`.
9. **Finiteness of `A`.** Definitions 8.1-8.6 and Propositions 8.2-8.4 do not need a finite set of
   alternatives. Propositions 8.1 and 8.5 are also proved without it (`proposition_8_1_general`,
   `proposition_8_5_general`).
10. **Restricted domains.** A mechanism on a restricted domain `D` is a function on all preference
   profiles whose values outside `D` play no role; its range is the image of `D`.
11. **Section 8.4, measurability.** The probabilities of a direct mechanism are measurable
   functions of the two reports, and the density is measurable. The impossibility result holds for
   all densities that are positive on `[0, 1]`, and also excludes mechanisms that agree with the
   first best only up to probability zero.
12. **Section 9.2, p. 157, first extension of the example.** The book says that with signals which
   are relevant for other agents but not for the agent himself it is in general impossible to
   implement a first best rule. If no component of an agent's signal matters for himself, he is
   indifferent between all reports for suitable transfers, and every decision rule, also a first
   best one, is part of a Bayesian incentive-compatible mechanism (`claim_9_2_no_own_relevance`).
   The impossibility holds if some component matters for the agent and another one only for the
   others (`claim_9_2_irrelevant_component`); `claim_9_2_extension_instance` has an instance
   of both.
13. **Section 9.3, p. 158, domain of the mechanism.** The rule and the transfers are printed
   with the domain `[0, 1]^{IK}`. `I` is the set of agents; the exponent should be `NK`.
14. **Proposition 9.1, p. 159, first condition.** The condition asks that all partial derivatives
   of all interim probabilities are different from zero at all signals, for every first best
   rule. The proposition is true as printed (`proposition_9_1`), but the condition holds for no
   weights with one agent (`claim_9_3_condition_single_agent`) and for no weights with two agents
   if the densities are bounded (`claim_9_3_condition_two_agents`): at a corner of the cube some
   derivative is zero. It can be satisfied with three agents (`proposition_9_1_instance_three`).
   For two agents the versions `proposition_9_1_local`, `proposition_9_1_primitive` and
   `proposition_9_1_positive` apply (`proposition_9_1_instance_two`).
15. **Proof of Proposition 9.1, p. 160.** The proof assumes in addition that the interim utilities
   are twice continuously differentiable, which is not a hypothesis of the proposition. The
   assumption is not needed: `equation_9_10` follows from the differentiability of the interim
   probabilities, and `proposition_9_1_local` needs a derivative at a single type. Without any
   differentiability, the interim probability of `a` does not change with the signal about `b`
   except for countably many signals about `a` (`proposition_9_1_rigidity`).
16. **Proposition 9.1, pp. 159-161, division by the welfare weights.** The second condition
   divides by a sum of weights which may be zero although each weight is not. The first condition
   excludes this (`interdependentWeight_ne_zero`). In the other versions the condition is stated
   as a product.
17. **Section 9.3, p. 160, probability one.** The second condition holds for almost all weights only
   if there are at least two agents (`claim_9_3_generic`). With one agent it holds for no weights
   (`claim_9_3_single_agent`).
18. **Section 9.4, p. 162, only constant rules.** The finding of Jehiel et al. for generic utility
   functions does not apply to the utility functions (9.2) of this chapter. They are sums of
   functions of the signals of single agents. For all such weights, if one signal matters for the
   agent who observes it, there are ex post incentive-compatible mechanisms with a rule that is not
   constant (`claim_9_4_linear_implementable`, `claim_9_4_linear_nonconstant`). For an explicit
   class of utility functions with products of the signals of different agents the conclusion is
   proved in `claim_9_4_only_constant`.
19. **Section 9.4, pp. 162-163, dictatorial rules.** The statement that the choice of the best
   alternative given the own information is not ex post incentive-compatible needs two assumptions:
   the choice is not the same for all signals of the agent, and the signals of some other agent
   matter for him. `claim_9_4_dictator` assumes that the weights of the signals of one other agent
   are not zero, as on p. 158.
20. **Problem 9.6(a), p. 163.** The distribution of the signal is not specified. For every
   distribution there is an optimal mechanism with a fixed price for the alternative `a`
   (`problem_9_a`). The explicit price needs further assumptions: `problem_9_a_independent` assumes
   independent components and no atoms for `θ₁`. If `θ₁` has atoms, the decision of an indifferent
   type can depend on `θ₂`, as in `interdependentPriceRule`.
21. **Departures and added hypotheses.** Decision rules are measurable, and the interim expected
   transfers exist for every report (`IsInterdependentRule`, `IsInterdependentTransfer`). The
   versions of Proposition 9.1 in terms of interim probabilities allow arbitrary independent
   distributions on the cube; positive densities are used in the versions in terms of the weights.
   `proposition_9_1_primitive` assumes an interior profile of signals at which `a` and `b` are both
   optimal and all other alternatives are worse. `claim_9_1_one_dimension` is about signals in the
   whole real line and ex post incentive compatibility. `claim_9_4_only_constant` is about two
   agents, two alternatives, signals in the open unit square and deterministic mechanisms. In
   Problem 9.6(b) a tie in the auction is broken by a lottery with a fixed probability strictly
   between zero and one, and signals are nonnegative.
