# Corrections and departures: Multiple objects and interdependent values (Chapter 18)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **p. 252, crossing.** "The single-crossing condition (18.2) implies that for all `i`, `k`, and
   `l` the function `v_k^i(·, x^{-i})` crosses any `c_l^{-i}(·, x^{-i})` at most once." Condition
   (18.2) restricts only values among the `K` highest, so this holds for `k + l ≤ K + 1`, which
   includes the bid `c_{K-k+1}` that unit `k` must defeat: `claim_18_crosses_once`. For larger `k +
   l` it is false: `claim_18_crosses_once_printed_false` has two buyers and two units, and the
   second value of buyer 1 equals the second competing bid at the signals `1/4` and `1/2`.
2. **p. 253, the smallest winning signals.** `y_k^i(x^{-i})` is defined only if buyer `i` wins unit
   `k` at some signal. `y_l^i ≤ y_k^i` and `x^i ≤ y_{k^i+1}^i` need this for the higher unit:
   `claim_18_thresholds_monotone`, `claim_18_next_threshold`.
3. **p. 254, the price of the first unit.** The text describing Figure 18.1 prints `p_1^i =
   c_1^{-i}(y_1^i, x^{-i})`. The first unit defeats the lowest competing bid, so the price is
   `c_K^{-i}(y_1^i, x^{-i})`, as in the general formula on p. 253 and in the text describing Figure
   18.2.
4. **p. 255, proof of Proposition 18.1.** For `k > k^i` the proof uses `y_k^i(x^{-i}) > x^i` and
   concludes that a higher report results in a loss on unit `k`. If there are ties at `x`, then
   `y_k^i = x^i` is possible and the additional unit brings neither a gain nor a loss. Only the weak
   inequalities hold, and they suffice: `claim_18_next_threshold`, `RaisesAbove.no_regret`. The
   positive surplus of p. 254 needs a signal above the threshold: `claim_18_surplus`.
5. **p. 256, Proposition 18.2.** The functions `φ` are taken from Chapter 9, where the values at the
   zero signals are zero. The assumption `v_k^i(0) = 0` is not made in §18.1, and is added in
   `proposition_18_2` and in all results on two bidders.
6. **p. 256, the decomposition.** The two-bidder Vickrey auction is the same as `K` separate
   second-price auctions if no two competing bids are equal: `claim_18_decomposition`. With ties the
   Vickrey auction draws the winning units jointly, while separate auctions draw each unit
   independently.
7. **p. 257, (18.3).** The upper bound of the prices is printed as `min{φ_k^1(ω_1), φ_l^2(ω_2)}`.
   The arguments of `φ` are prices, not signals; the bound is `min{β_k^1(ω_1), β_l^2(ω_2)}`, with
   the inverse functions: `equation_18_3`. Above this price one of the signals stays at its highest
   value and the other one continues to increase, as in Chapter 9; otherwise `β` is not defined on
   all signals.
8. **p. 257, bids that decrease in the unit.** `β_{k+1}^1 ≤ β_k^1` is derived from `v_{k+1}^1 ≤
   v_k^1` and `v_{l-1}^2 ≥ v_l^2` alone. The proof here also uses the single crossing condition:
   `unitBid_antitone`.
9. **p. 258, Example 18.1.** "Clearly, the single crossing condition is satisfied." This holds for
   the values of the units that the bidders want: `example_18_1_singleCrossing`. The marginal values
   of the second units are zero. They do not increase in the own signal, so the example does not
   satisfy the assumption (18.1) for all units. The marginal values used in
   `claim_18_vickrey_three_bidders` satisfy (18.1) and (18.2) for all units.
10. **p. 259, Example 18.1.** The book considers increasing and continuous strategies of bidder 1.
   Neither property is needed, and bidder 1 may react to the history of the auction: `example_18_1`,
   `example_18_1_dropout`. As in the book, bidders 2 and 3 drop out at their values, which is
   optimal for them.
11. **p. 260, Example 18.2.** The report of buyer 1 is printed as `z^1 = (z_2^1, z_2^1)`. It must be
   `(z_1^1, z_2^1)`.
12. **p. 261, the second example.** The values are printed as functions `v^1(x^1)` and `v^2(x^1)` of
   the signals of buyer 1 alone, but `v^2` contains `x_1^2`. Moreover, "each buyer's signals have a
   greater impact on his own value than on the value of the other buyer" is not true for the second
   signal of buyer 2, which has no effect on any value: `example_18_sum_effects`. The conclusion is
   correct: `example_18_sum`. For Bayesian-Nash equilibria the signal `x_1^2` of buyer 2 has to fall
   into a certain interval with positive probability: `example_18_sum_bayesian`.
13. **p. 262, monotonicity.** "An increase in the value resulting from a change in his own signal
   must increase the chances that a buyer wins." The chances cannot decrease, but they may stay the
   same: `claim_18_monotone`.
14. **Proposition 18.3, pp. 262-263.** As printed, the proposition is false: efficiency does not
   require equal gradients. Let two buyers have signals in the unit square, `m(z) = (z_1 + z_2)/2`,
   and values `m(x^i) + m(x^j)/2`. The generalized VCG mechanism of Chapter 10 applied to the
   numbers `m(x^i)` has truth-telling as an efficient ex post equilibrium, although at all ties the
   gradients with respect to the signals of buyer 1 are `(1/2, 1/2)` and `(1/4, 1/4)`:
   `proposition_18_3_printed_false`. The argument of p. 262 needs level curves with different
   slopes, so it shows that the gradients are parallel. The corrected conclusion is `∇v^j = c ∇v^i`
   for some `c ≤ 1`, or `∇v^i = 0`: `proposition_18_3`.
15. **Proposition 18.3, assumptions.** The proof uses that `v^i` and `v^j` are differentiable at
   `x`, that `x^i` is an interior signal, and that only `i` and `j` have the maximal value there,
   while the other values are continuous. With three tied buyers the conclusion can fail for each
   pair: `claim_18_three_way_tie`. What remains true is that in every direction in which `v^i`
   increases, some tied value increases at most as fast: `equation_18_4`.
16. **(18.4), p. 263.** Monotonicity is said to require the strict inequality `∇v^i · t > ∇v^j · t`
   whenever `∇v^i · t > 0`. Only the weak inequality is necessary; a pure common value is a
   counterexample to the strict one: `equation_18_4_printed_false`. The strict inequality is also
   incompatible with the equal gradients of Proposition 18.3, unless they are zero:
   `claim_18_equal_gradients_strict`.
17. **p. 263, nongeneric.** "A slight perturbation in the valuation functions will cause it to be
   violated." Not every perturbation does so. For every interior tie, and every `δ > 0`, adding `δ`
   times one of two components of the signal of `i` to the value of `j` makes efficiency impossible:
   `claim_18_non_generic`.
18. **Proposition 18.4, p. 265.** The proposition does not mention the single crossing condition for
   each object, which is assumed on p. 264 and is needed for the generalized VCG mechanism:
   `proposition_18_4`.
19. **p. 265, values that are not separable.** "In that case, the arguments leading up to
   Proposition 18.3 imply that efficiency cannot be attained." This is correct if at some interior
   tie for one object the gradients are not parallel and the other objects have a single buyer with
   the highest value: `claim_18_nonseparable`, with the instance `claim_18_nonseparable_example`. It
   is false for all values that are not separable: with the private values `x_a^i + x_b^i / 2` for
   object `a` and `x_b^i + x_a^i / 2` for object `b`, a second-price auction for each object is
   efficient: `claim_18_nonseparable_printed_false`.
