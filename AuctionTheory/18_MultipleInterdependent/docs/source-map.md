# Source map: Multiple objects and interdependent values (Chapter 18)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapter 18 (pp. 251-265). Lean names are relative to `Krishna.MultipleInterdependent`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Chapter 18: Multiple Objects and Interdependent Values (pp. 251-265)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 251 | Overview: the difficulties come from the dimension of the signals, not from the number of objects | Not formalised (verbal) |
| §18.1, pp. 251-252 | `K` identical units, one-dimensional signals, declining marginal values `v_k^i(x)` | `MultiunitValuations`, `marginals`, `marginals_antitone` |
| (18.1), p. 252 | Nonnegative effect of all signals, positive effect of the own signal | `equation_18_1`, `v_mono`, `v_strict` |
| (18.2), p. 252 | Multiunit single crossing condition; for `K = 1` it is (9.1) | `SingleCrossing`, `amongHighest_iff`, `singleCrossing_one_iff` |
| p. 252 | The assumptions can be satisfied for all numbers of buyers and units | `linearUnits_singleCrossing`, `multiunit_instance` |
| §18.1.1, p. 252 | Direct mechanism: the units go to the `K` highest marginal values at the reports | `vcgPayoff`, `vcgGame` |
| p. 252 | Competing bids `c^{-i}(z^i, x^{-i})` | `competingValues`, `competingValues_continuousOn` |
| p. 252 | `v_k^i` crosses `c_l^{-i}` at most once, with a greater slope (only for `k + l ≤ K + 1`) | `claim_18_crosses_once`, `claim_18_crosses_locally`, `claim_18_crosses_once_printed_false` |
| p. 253 | Smallest winning signal `y_k^i(x^{-i})`; it is attained | `winningSignals`, `threshold`, `threshold_isLeast` |
| p. 253 | `y_l^i ≤ y_k^i` for `l < k` | `claim_18_thresholds_monotone` |
| p. 253 | `x^i ≤ y_{k^i+1}^i(x^{-i})` | `claim_18_next_threshold` |
| p. 253 | Prices `p_k^i = c_{K-k+1}^{-i}(y_k^i, x^{-i})`, and the payment as their sum | `price`, `price_update`, `vcgPayoff` |
| Figures 18.1-18.2, p. 254 | At the threshold the marginal value equals the competing bid; positive surplus on every unit won with a signal above the threshold | `claim_18_threshold_value`, `claim_18_surplus` |
| pp. 254-255 | With the prices of the Vickrey auction buyers would report lower signals | `claim_18_vickrey_prices` |
| Proposition 18.1, p. 255 | Truth-telling is an efficient ex post equilibrium of the generalized VCG mechanism | `proposition_18_1`, `proposition_18_1_raisesAbove`, `proposition_18_1_game` |
| p. 255 | Nonnegative profit from the truth, on each unit | `proposition_18_1_nonneg` |
| p. 255 | A higher report wins at least as many units | `claim_18_units_monotone` |
| p. 255 | Private values: the mechanism is the Vickrey auction, and truth-telling is dominant | `claim_18_private_values` |
| §18.1.2, pp. 255-256 | Summary of Propositions 9.1 and 9.2 | Chapter 9 |
| p. 256 | With two bidders the Vickrey auction decomposes into `K` second-price auctions | `competing_two`, `claim_18_decomposition` |
| (18.3), p. 257 | Break-even functions `φ_k^1` and `φ_l^2` | `pairedUnit`, `equation_18_3` |
| p. 257 | The bids `β_k^i` are increasing in the signal and decreasing in the unit | `unitBid`, `unitBid_strictMono`, `unitBid_antitone` |
| pp. 257-258 | A unit is won only if this is profitable and efficient | `unitBid_wins`, `unitBid_loses`, `breakEvenBids_signs`, `breakEvenBids_optimal`, `breakEvenBids_efficient` |
| Proposition 18.2, p. 256 | Two bidders: efficient ex post equilibrium of the Vickrey auction | `proposition_18_2`, `proposition_18_2_strategy`, `proposition_18_2_game`, `proposition_18_2_instance` |
| p. 258 | The same for the Ausubel auction, against all history-dependent strategies | `claim_18_ausubel`, `claim_18_ausubel_game` |
| Example 18.1, p. 258 | The values `x^1 + α x^2`, `x^2`, `x^3` satisfy single crossing | `unitDemandValues_v`, `example_18_1_singleCrossing` |
| Example 18.1, p. 259 | With unit demand the auction ends when the first bidder drops out | `claim_18_unit_demand`, `claim_18_unit_demand_end` |
| Example 18.1, p. 259 | With private values it is optimal to drop out at the value | `claim_18_unit_demand_optimal` |
| Example 18.1, pp. 258-259 | The Ausubel auction with three bidders is not efficient | `example_18_1`, `example_18_1_dropout` |
| p. 259 | Units are sold before all information is revealed; common formats are ill equipped | Not formalised (verbal) |
| §18.2, p. 259 | Signals with `L` dimensions and their gradients | `HasSignalGradient`, `OwnGradient`, `HasSignalGradient.partial_deriv` |
| Example 18.2, p. 260 | Efficiency and incentives make the payment constant on each of two sets of signals | `example_18_2_payments` |
| Example 18.2, p. 260 | Buyer 1 prefers winning iff `x_1^1 ≥ m - m'`, whatever `x_2^1` is | `example_18_2_choice` |
| Example 18.2, p. 260 | No incentive compatible mechanism is efficient | `example_18_2`, `example_18_2_exPost` |
| p. 261 | Second example: effects of the signals on the values | `example_18_sum_effects` |
| p. 261 | Second example: efficiency is impossible | `example_18_sum`, `example_18_sum_bayesian`, `example_18_sum_uniform` |
| pp. 261, 263 | Only information on the own value can be extracted | `claim_18_same_value` |
| p. 261 | Pivotal buyer: `v^i(y) ≥ M^i(y) - M^i(z) ≥ v^i(z)` | `claim_18_pivotal` |
| p. 262 | Incentive compatible mechanisms are monotonic in values | `claim_18_monotone` |
| p. 262, Figure 18.3 | If the level curves cross, there are `y` and `z` with the reversed ranking | `exists_direction`, `exists_reversal`, `proposition_18_3_impossible` |
| Proposition 18.3, pp. 262-263 | Equal gradients at a tie (false; the gradients must be parallel, with the smaller one for the rival) | `proposition_18_3`, `proposition_18_3_nonneg`, `proposition_18_3_printed_false` |
| p. 263 | A tie of three buyers does not restrict each pair of gradients | `equation_18_4`, `claim_18_three_way_tie` |
| p. 263 | The condition is nongeneric: arbitrarily small perturbations violate it | `claim_18_non_generic` |
| p. 263 | Exception: signals that act through a one-dimensional statistic | `claim_18_statistic` |
| (18.4), p. 263 | Single crossing in directions (only the weak inequality is necessary) | `equation_18_4`, `gradient_weak_iff`, `gradient_strict_iff`, `equation_18_4_printed_false`, `claim_18_equal_gradients_strict` |
| §18.2.2, p. 264 | Informationally and additively separable values | `separableValue`, `objectPayoff` |
| p. 264 | Regional licenses as an illustration | Not formalised (verbal) |
| p. 264 | The efficient allocation decomposes into one problem for each object | `claim_18_welfare` |
| pp. 264-265 | One generalized VCG mechanism for each object; no gain from several misreports at once | `objectVCG`, `objectwise_payoff`, `objectwise_exPost` |
| Proposition 18.4, p. 265 | Truth-telling is an efficient ex post equilibrium | `proposition_18_4`, `proposition_18_4_welfare`, `proposition_18_4_instance` |
| p. 265 | A sequence of English auctions is efficient, for instance under average crossing | `claim_18_sequence`, `claim_18_sequence_averageCrossing` |
| p. 265 | Without separability "efficiency cannot be attained" (true under the condition on gradients, false for all such values) | `claim_18_nonseparable`, `claim_18_nonseparable_example`, `claim_18_nonseparable_printed_false` |
| Chapter Notes, p. 265 | Proposition 18.2 does not hold with three or more bidders with multiunit demand | `claim_18_vickrey_three_bidders`, `threeBidderValues_singleCrossing` |
| Chapter Notes, p. 265 | Attributions | Not formalised (verbal) |
