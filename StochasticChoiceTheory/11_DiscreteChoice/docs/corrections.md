# Corrections and departures: Discrete choice and demand systems (Chapter 10)

Page and item numbers refer to Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025).

1. **Footnote 2 (p. 140).** The printed condition is `ρ(x, ξ) = ρ(π(x), ξ^π)` with
   `ξ^π_x = ξ_{π(x)}`. In the profile `ξ^π` it is `x`, not `π(x)`, that has the attributes
   `ξ_{π(x)}`. With three or more goods the printed condition forces all shares to be equal
   (`claim_10_1_footnote_2_printed_false`). The condition that is meant is `ρ(x, ξ^π) = ρ(π(x), ξ)`
   (`LabelFree`).
2. **Section 10.4 (p. 143), the surplus of logit.** The printed surplus is `log ∑_x e^{v(x)}`. With
   the standard Gumbel shocks Euler's constant has to be added (`claim_10_4_logit_surplus`). The
   gradient is not affected (`claim_10_4_logit`).
3. **Theorem 10.5 (p. 143), "if".** Conditions (i)-(v) are not sufficient with three or more goods.
   For every such set of goods there is an infinitely often differentiable `ρ` that satisfies all
   five conditions and is not a simple IARU (`theorem_10_5_printed_false_if`): one good is available
   with probability 1/2, and choice is logit among the available goods. Its share never exceeds 1/2,
   however large its utility is. The missing condition is full limit demand: `ρ(x, v) → 1` as
   `v_x → ∞`. With this condition the direction is true (`simpleIARURep_of_conditions`). With two
   goods the printed conditions are sufficient (`theorem_10_5_two_goods`).
4. **Theorem 10.5 (p. 143), "only if".** The strict inequalities in (iv) and (v) are not necessary.
   A simple IARU for two goods with bounded shocks is twice continuously differentiable and has
   `∂ρ_x/∂v_y = 0` at some utilities (`theorem_10_5_printed_false_only_if`). The weak inequalities
   are necessary. With a single good condition (ii) fails
   (`theorem_10_5_printed_false_one_good`).
5. **Theorem 10.5 (p. 143), corrected statements.** For `|X|` times continuously differentiable `ρ`:
   `ρ` is a simple IARU iff (i), full limit demand, (iii) and the weak forms of (iv) and (v) hold
   (`theorem_10_5`). It is a simple IARU whose shocks have a continuous and everywhere positive
   joint density iff (i), full limit demand, (iii), (iv) and (v) hold with strict inequalities
   (`theorem_10_5_strict`, `theorem_10_5_printed_conditions`). The proof constructs the density of
   the shocks and does not use the literature cited in Appendix A.10.1.
6. **Condition (i) of Theorem 10.5 (p. 143).** It is redundant: it follows from condition (iii),
   because the shares sum to one (`SymmetricPartials.translationInvariance`). The same holds in
   Theorem 10.11.
7. **Section 10.6.3 (p. 147).** The text says that by condition (iv) the derivative of the demand
   for `x` in the price of `y` is negative. It is positive, as p. 145 and footnote 9 say, because
   prices enter with a negative sign (`claim_10_5_footnote_9`, `claim_10_6_strict_substitutes`).
   The strict inequality needs a continuous positive density of the shocks; in general demand does
   not fall (`claim_10_6_substitutes`).
8. **Section 10.6.1 (p. 146), the theorem of McFadden and Train.** The mode of convergence and the
   continuity of utility are not mentioned. Pointwise convergence on every finite set of profiles
   holds without compactness and continuity (`claim_10_6_mcfadden_train_pointwise`). Uniform
   convergence holds if `E` is compact and utility is continuous in the attributes
   (`claim_10_6_mcfadden_train_uniform`). Without continuity uniform convergence can fail on a
   compact set (`claim_10_6_uniform_needs_continuity`).
9. **Example 10.9 (p. 147).** With the printed cost 1/2 the agent is exactly indifferent after the
   price of `x₂` rises by one: learning the state remains optimal, so that the choice probabilities
   need not be `(0, 0, 1)` (`example_10_9_printed_false`). For every cost strictly between 1/2 and 1
   the choices in the text are the unique optimal ones (`example_10_9`).
10. **Section 10.7 (p. 148), the naive regression.** The text says that the regression gives a zero
   own-price elasticity if prices are `π̃ + η̃` and mean utilities are `⟨β, ξ⟩ - π̃`. With constant
   `⟨β, ξ⟩` the coefficient of the price is `-Var π̃ / (Var π̃ + Var η̃)`
   (`claim_10_7_naive_regression`). It is strictly between the true value -1 and zero if both
   variances are positive (`claim_10_7_naive_regression_bias`), and it is -1/2 for independent
   standard normal shocks (`claim_10_7_naive_regression_printed_false`).
11. **Definition 10.10 (p. 149).** "The Jacobian of `c`" has to be read as the Hessian of `c`. The
   cost function is defined on the positive orthant, so that its derivatives make sense, and only
   its values on the simplex matter (`IsSimpleCost`).
12. **Theorem 10.11 (p. 150).** Positive definiteness of the Jacobian of `ρ` can only be required on
   the vectors with sum zero, because by translation invariance the constant vectors are in its
   kernel (`PosDefJacobian`). With this reading "only if" is true for two or more goods
   (`theorem_10_11_only_if`), and "if" is false for every set with three or more goods, with the
   same example as in Theorem 10.5 (`theorem_10_11_printed_false`). With full limit demand instead
   of zero limit demand the theorem is true for every number of goods (`theorem_10_11`).
13. **Appendix A.10.2 (p. 174), proof of Proposition 10.7.** The step from equal shares to equal net
   utilities fails if both shares are zero: with uniform shocks there are goods with zero shares and
   different net utilities, and after a change of the utility of a third good their shares differ
   (`proposition_10_7_step_printed_false`). The step is true for positive shares
   (`claim_A_10_2_equal_utilities`). Proposition 10.7 is true as stated (`proposition_10_7`): where
   both shares are zero they are at their minimum, so that the derivatives are zero.
14. **Theorem A.10.1 (p. 175), proof of (a) ⇒ (c).** The map that is called `∇V : Rⁿ → Rⁿ` is the
   subdifferential of `V`, which is set-valued until differentiability has been proved. The theorem
   is true as stated (`theorem_A_10_1`, `theorem_A_10_1_continuous`).
15. **Smooth distributions (pp. 141-147).** In Chapter 1 the book calls a distribution
   smooth if it has a density. We ask only that ties have probability zero for all utilities, which is
   weaker. In Theorem 10.5 the two versions agree (`theorem_10_5_density`), so the counterexample to
   the printed "only if" also has a representation by shocks with a density. Share inversion
   (`claim_10_3_inversion`) needs in addition a positive density of the shocks. The equality of
   observed market shares and choice probabilities is a modelling assumption of the book.
