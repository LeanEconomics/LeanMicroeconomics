# Corrections and departures: Active learning and rational inattention (Chapter 6)

Page and item numbers refer to Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025).

1. **Example 6.1, p. 83.** The book assumes that the cost of learning the state is higher than 1.
   This is not enough: with a UPS cost for which learning the state costs `3/2` the agent can buy
   cheaper partial information and choose `y` (`example_6_1_partial_learning`). `example_6_1` has
   a fixed cost `k` for all information, and `1 < k < 26`, so that learning is worthwhile on the
   larger menu.
2. **Normalized and monotone costs, p. 86.** The normalization is without loss of generality if
   the cost of no information is finite (`claim_6_2_normalized_wlog`). The monotone hull in
   footnote 4 is an infimum over more informative laws; every solution for `c` is a solution for
   the hull, and for a lower semicontinuous `c` there is a converse up to more informative laws
   (`claim_6_2_monotone_wlog_converse`).
3. **Definition 6.3, p. 87.** Experiments have finitely many messages in the definition of prior
   independence and in the cost `c_h`, which is infinite for laws that no such experiment gives.
   Definition 6.4 and equation (6.3) allow arbitrary measurable spaces of messages.
4. **Definition 6.4, p. 87.** The printed formula, the probability of the messages after which `x`
   is optimal, adds up to more than one if there are ties. As in Definition 5.1 we use a
   tie-breaker that depends on the message. Without it Theorem 6.14 is false
   (`theorem_6_14_printed_false_ties`). The cost is normalized and Blackwell-monotone, as assumed
   on p. 86.
5. **Equation (6.4), p. 88.** The denominator is printed `P(s)(m)`; it should be `P(s) P(m)`.
6. **Definition 6.5 and Lemma 6.6, pp. 88-89.** The entropy is defined with the logarithm to the
   base 2, but (6.5) and (6.6) are correct for natural logarithms
   (`lemma_6_6_log_base_printed_false`). With the base 2 the parameter in (6.5) and (6.6) is `λ /
   log 2` (`lemma_6_6_base_two`). `miCost` uses natural logarithms.
7. **Lemma 6.6, p. 89.** The solution of (6.5) is not unique, for example if two alternatives have
   the same payoffs (`lemma_6_6_printed_false`). It is unique if the vectors `exp(v(x, s)/λ)`, `x
   ∈ A`, are affinely independent on the support of the prior (`lemma_6_6_unique`); this condition
   is ours. The denominators of (6.6) are always unique (`lemma_6_6_unique_denominator`). Formula
   (6.6) holds in the states of positive probability. The set of states is finite.
8. **Example 6.7, p. 90.** The solution is unique only if the probability of unequal weights is
   positive (`example_6_7_equal_weights`). The step function is proved for priors with finite
   support, for states of positive probability (`example_6_7`); problem (6.5) is solved for all
   symmetric priors on the plane (`example_6_7_symmetric`).
9. **Definition 6.8, p. 90.** The sign is wrong: with a convex `L` the printed integral is at most
   zero, so only the zero cost satisfies the definition (`definition_6_8_printed_false`). We use
   `L(q) - L(p_μ)`, as Appendix A.6.1 does. So the convex function `L` generalizes `-H`, not `H`.
10. **Definition 6.9, p. 91.** The same sign error (`definition_6_9_printed_false`). We use `D(q,
   p_μ) - D(p_μ, p_μ)`.
11. **Proposition† 6.10, p. 91.** The book gives a rough statement. Our conditions are that `c`
   has finite values, is Blackwell-monotone and is lower semicontinuous on the laws with a given
   mean. Both directions are proved, and `proposition_6_10_characterization` shows that UPS costs
   satisfy all the conditions. The first of two experiments has finitely many messages. Finite
   values are needed (`proposition_6_12_printed_false`). The domain is all laws on the simplex,
   not the smaller domain of Bloedel and Zhong.
12. **Proposition 6.11, p. 91.** The assumption that `c` is bounded is not needed: every UPS cost
   is bounded (`IsUPS.bounded`). The proof uses full information as the experiment, whose cost
   bounds all others; `claim_A_6_laws_converge` has the convergence of the book for every
   experiment.
13. **Proposition 6.12, p. 91.** The proposition is false for costs with infinite values
   (`proposition_6_12_printed_false`) and without lower semicontinuity
   (`proposition_6_12_lsc_needed`). It is proved in both directions for finite, normalized,
   Blackwell-monotone costs that are lower semicontinuous on the laws with a given mean
   (`proposition_6_12`, `proposition_6_12_characterization`).
14. **Relative entropy, p. 92.** The condition is reversed: the sum is used if `π(m) > 0` implies
   `π'(m) > 0`, and the value is `∞` otherwise (`klDivergence`, `relativeEntropy_printed_false`).
15. **Constant marginal cost, p. 92.** The first axiom is not implied by indifference to
   sequential learning alone: for mutual information, learning the state twice costs as much as
   learning it once (`claim_6_4_cmc_printed_false`). It is implied if the cost is also
   prior-independent, for experiments with positive probabilities (`claim_6_4_twice`).
16. **WRE and total information, pp. 92-93.** Both costs are infinite for full information, so
   they are not PS or UPS in the sense of Definitions 6.8 and 6.9, where `D` and `L` are
   real-valued and continuous on the whole simplex (`claim_6_4_wre_printed_false`,
   `claim_6_4_total_information_printed_false`). The integral forms hold for priors with full
   support and experiments with positive probabilities (`claim_6_4_wre_ps_form`,
   `claim_6_4_total_information_ups_form`). The weights `β_{s,s'}` in the formulas for `D` and `L`
   are the weights `α_{s,s'}`.
17. **Likelihood-separable costs, p. 93.** The function `φ` must also satisfy `φ(1) = 0`;
   otherwise no information has a cost (`claim_6_4_likelihood_separable_printed_false`). The
   formula is for laws whose mean has full support, where `q/p_μ` is defined.
18. **Theorem 6.14, p. 94.** The prior needs full support: Obedience and NIAC do not restrict the
   choices in states of probability zero (`theorem_6_14_printed_false_support`). `theorem_6_14`
   holds for every collection of menus. Necessity needs only that some information has a finite
   cost (`theorem_6_14_necessity`).
19. **Convex costs in Theorem 6.14, p. 94.** The cost can be chosen to be convex on the laws with
   a given mean, and lower semicontinuous there (`theorem_6_14_convex`). It cannot be convex on
   all laws if no information is free, as assumed on p. 86: full information is a mixture of
   certainties, so it would be free (`theorem_6_14_convex_printed_false`).
20. **Proof of Theorem 6.14, p. 94.** The book has no proof. The cost is made from a potential, as
   in Rockafellar's theorem on cyclic monotonicity. The potential theorem is proved for an
   arbitrary index set and with bounds (`exists_potential`); the bounds make no information free.
21. **NIAC across priors, p. 95.** The book has only a sentence. In `NIACAcross` an agent with the
   prior `p` considers the experiment revealed in another problem, starting from the own prior
   `p`. All priors have full support (`claim_6_5_prior_independent`).
