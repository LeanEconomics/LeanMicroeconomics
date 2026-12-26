# Corrections and departures: Bayesian choice and passive learning (Chapter 5)

Page and item numbers refer to Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025).

1. **Footnote 3, p. 64.** Blackwell's order of the symmetric experiments is said to be the order of
   the numbers `b` on `[0, 0.5]`. It is the order of `|b - 1/2|`, so the interval should be
   `[0.5, 1]`; on `[0, 0.5]` the order is reversed. See `footnote_3`, `footnote_3_intervals` and
   `footnote_3_printed_false`.
2. **Proof of Proposition 5.4, p. 67.** In the step from (ii) to (iv) the new tie-breaker is an
   average of the tie-breakers of the states. If these differ, the average choice probabilities
   need not come from the average distribution over posteriors with any tie-breaker
   (`proposition_5_4_step_printed_false`). With a common tie-breaker the step is correct
   (`claim_5_1_unconditional`). The proposition is true: `proposition_5_4` goes from (ii) to (i)
   with the Block-Marschak polynomials, and from (i) to (iii) and (iv).
3. **Proposition 5.6, p. 69.** Obedience does not restrict the choices in states of prior
   probability zero, so the proposition needs a prior with full support (`proposition_5_6`,
   `proposition_5_6_printed_false`). For any prior Obedience holds if and only if the choices agree
   in the states of positive probability with some that have a Bayes representation
   (`proposition_5_6_support`).
4. **Tie-breakers in Proposition 5.6, p. 68.** They have to depend on the message, as the book says
   (`claim_5_1_message_ties`), but must not depend on the state: with state-dependent
   tie-breakers, which Definition 5.1 does not exclude, Obedience can fail
   (`proposition_5_6_state_ties`).
5. **Condition (5.2), p. 70, and Proposition 5.9.** The condition allows the utility zero, for which
   every `ρ` has a Bayes representation (`proposition_5_9_printed_false`). We add that the agent is
   not indifferent in both states (`MatchesState`). Priors have full support, and the conditional
   probabilities in Axiom 5.8 are only compared where they are defined (`proposition_5_9`).
6. **Inequality (5.3), p. 70.** The second inequality is weak in general: an uninformed and
   indifferent agent may choose at random (`equation_5_3`, `equation_5_3_printed_false`). It is
   strict if ties are broken in favor of the action `1` (`equation_5_3_strict`). The later sentence
   that Axiom 5.7 implies (5.3) also fails if the two conditional probabilities are equal, a case
   that the text then treats separately.
7. **Proof of Proposition 5.9, p. 70.** "Take the maximum of the first inequality and then the
   minimum of the second" should be the minimum of the first and the maximum of the second, as in
   Axiom 5.8 (`axiom_5_8_min_max`).
8. **Character recognition, p. 71.** The formula for `ρ^{p,s}(c)` holds if the likelihood ratio has
   no atom at `(1 - p) / p` (`claim_5_2_choice`); in general there are two bounds
   (`claim_5_2_choice_bounds`). The probability of `c` is increasing in `p` in the weak sense, and
   for this no condition on ties is needed (`claim_5_2_frequency`).
9. **Definition 5.26, p. 80.** The sum over the states lacks the weights `p(s)`. As printed there
   can be only one state (`definition_5_26_printed_false`); see `MenuBayesRep` and
   `definition_5_26_finite` for the corrected formula.
10. **Theorem 5.27, p. 80.** Acyclicity of `≿*` is necessary for every set `X`
   (`theorem_5_27_necessity`) and sufficient if `X` is finite (`theorem_5_27`), but not if `X` is
   infinite. For `X = ℕ` there is an example where only `0 ≿* 1` holds between different
   alternatives and there is no representation, for any space of states and any integrable
   utility (`theorem_5_27_printed_false`). Under Positivity the conclusion holds for every `X`
   (`theorem_5_27_positivity`).
11. **The relation in Theorem 5.27, p. 80.** As printed `x ≿* x` always holds, because `x` is chosen
   for sure from `{x}`. `SureOver` is the relation between different alternatives.
12. **Theorem A.6.4, pp. 172-173.** Sets of messages are finite and distributions over posteriors
   have finite support; the book allows all Borel measures. The set of states is finite, as in
   the book.
13. **Definitions 5.1-5.3, pp. 64-66.** States and messages are general measurable spaces. We add
   that `v(x, ·)` is integrable with respect to the prior, and that `ρ^s(x, A)` is a measurable
   function of `s` where it is averaged. The tie-breaker in Definition 5.1 may depend on the
   state.
14. **Posteriors after messages of probability zero, p. 63.** The book leaves them undefined. In the
   finite model `posterior` is then the prior; for general spaces every version of the posterior
   is allowed, and the results hold for all of them.
15. **Law of comparative judgment, pp. 72-73.** The weights may be in any linearly ordered
   measurable space, and only the law of the perceived weights `γ(s(x))` under the prior is given.
   That payoffs do not matter is proved for the size of the reward. The sure payment of the third
   alternative is assumed to be more than half of the reward and less than the reward; for these
   values the threshold `t(σ₁)` is positive and increasing (`claim_5_2_opt_out`).
