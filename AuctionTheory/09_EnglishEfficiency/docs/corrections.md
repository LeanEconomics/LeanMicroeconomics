# Corrections and departures: Efficiency and the English auction (Chapter 9, Appendix E)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **Lemma 9.1 (p. 137) and the argument for Proposition 9.1 (p. 131).** The functions `φ_i` are
   only required to satisfy the break-even conditions for `p ≤ min_i φ_i⁻¹(ω_i)`, and their
   inverses are claimed to form an ex post equilibrium. Nothing is assumed about `φ_i` above that
   price, and there the claim fails: `lemma_9_1_printed_false` gives two bidders with
   `v_1 = x_1 + x_2 / 2`, `v_2 = x_1 / 2 + x_2`, `ω = (1, 2)`, for whom bidder 1 gains by staying
   longer at `x = (1, 2)`. In the corrected `lemma_9_1` the conditions hold at all prices in the
   form `0 ≤ z ≤ c`, `v_i(z) ≤ p`, with `v_i(z) = p` whenever `z_i < c_i` (`BreakEvenAt`), where
   `c_i = ω_i` for active bidders and `c_i = x_i` for the others. Average crossing implies that
   such functions exist and are unique (`averageCrossing_hasBreakEvenPaths`), so Propositions 9.1
   and 9.2 are true as printed.
2. **Lemma 9.2 (p. 139).** The solution of (9.9) is claimed for all `x_{N∖A}` and all prices
   `p ≤ min_i φ_i⁻¹(ω_i)`. If somebody has left with a high signal, there is no solution at low
   prices: in Example 9.2 with `x_3 = 1`, `v_1 ≥ 1/3` (`lemma_9_2_printed_false`). The corrected
   `lemma_9_2` starts at a profile where the bidders in `A` have the value `p₀` and nobody has a
   higher one, which is the situation after an exit (p. 140). Uniqueness holds up to the price at
   which some bidder in `A` reaches his highest signal.
3. **Lemma 9.2, proof (p. 140).** The existence and uniqueness theorem for differential equations
   needs a Lipschitz condition, but `v` is only assumed continuously differentiable, so the right
   side `(Dv)⁻¹ e` is only continuous; the solution also starts at the boundary point `0`. Here
   existence comes from an inverse function argument, and uniqueness and monotonicity from the
   comparison `averaging`, which is also the core of Lemma E.1.
4. **Strategies (p. 137).** The requirement `β_i^A(x_i, p_{N∖A}) > max p_{N∖A}` cannot be kept for
   the strategies of Lemma 9.1: a bidder whose signal equals `φ_i` at the price of the last exit
   has `β_i^A = max p_{N∖A}`. In the auction defined here (`plannedExit`) a plan that is not above
   the current price means to leave at once. Several bidders may leave at one price; if all
   remaining bidders do so, the object is allotted among them at random at that price (`IsOver`,
   `winners`). No signal profile is excluded from the equilibrium and efficiency results.
5. **Example 9.1 (p. 133).** The parameter is only required to satisfy `α < 1/18`. For `α = 0` the
   single crossing condition fails at `(0, 1/2, 1/2)` (`example_9_1_printed_false`), and for
   `α < 0` the value `v_1` is not nondecreasing in `x_2` and `x_3`. The example is correct for
   `0 < α < 1/18`. The conclusion is proved in a stronger form: no strategies whatever, monotone or
   not, are efficient (`example_9_1`).
6. **Example 9.3 (p. 142).** The printed strategy of bidder 1, `β_1^N = 1` and
   `β_1^A = min {3 x_1 + 2 p, 1}`, is optimal and efficient at signals with `x_2, x_3 < 1`
   (`example_9_3_printed`). At `x = (1, 1, 1)` all three bidders leave at the price `1`; the object
   may go to bidder 2 with the value `1` instead of bidder 1 with the value `7/3`, and bidder 1
   gains by staying (`example_9_3_printed_false`). Any `β_1^N` above `1`, and `3 x_1 + 2 p` without
   the bound, correct this at all signals (`example_9_3`, with `β_1^N = 2`).
7. **Problem 9.2 (p. 144).** "Increasing and differentiable" is not enough: for `Φ(t) = t³` and
   private values `v_i = x_i` the condition fails for `w_i = Φ(v_i)` at the profile `0`
   (`problem_9_2_printed_false`). The statement holds if `Φ' > 0` (`problem_9_2_on`). In
   `problem_9_2` the derivative of `Φ` is also continuous, so that `w` is again a profile of
   continuously differentiable valuations.
8. **Problem 9.1 (b) (p. 143).** "The only strategies to do so" is true for the whole infinite
   sequence of steps, and false for every finite number of steps (`problem_9_1_b_rounds`). Weak
   dominance is defined by comparison at all signals and against all remaining strategies of the
   opponent. With expected payoffs for a given distribution of signals, strategies could only be
   determined up to sets of signals of probability zero.
9. **Lemma 9.3 (p. 140).** The hypothesis that the strategies form an equilibrium is not needed.
   The conditions (9.6) are used up to the price at which some active bidder reaches his highest
   signal; for higher signals it is enough that the strategy exceeds this price
   (`FollowsBreakEven`).
10. **Order of exits (p. 141).** For the symmetric model the claim is proved under the strict form
   of the single crossing condition (6.10) of Chapter 6: at all signal profiles, not only where the
   values are maximal, a signal affects its owner's value more than the others' values
   (`CrossingEverywhere`). Bidders with equal values may leave together, so "lowest" is meant in
   the weak sense.
11. **Example 9.2 (p. 142).** "Small enough `ε`" means `2 ε² - 4 ε + 1 > 0`, that is,
   `ε < 1 - √2/2 ≈ 0.293`. For `ε < 1/2` bidder 1 is the first to drop out.
12. **Appendix E, last remark (p. 293).** A dominant diagonal with `a_ij ≤ 0` for `i ≠ j` does not
   imply the dominant weighted average condition if the diagonal may be negative: `A = -I` is a
   counterexample (`claim_E_dominant_diagonal_printed_false`). It does if the diagonal is positive,
   for dominance within rows and within columns, also with weights (`claim_E_dominant_diagonal`,
   `claim_E_dominant_diagonal_column`).
13. **Appendix E, weights (p. 292).** That the weighted condition is weaker than the dominant
   average condition presupposes `n ≥ 1`, since the weights add up to one.
