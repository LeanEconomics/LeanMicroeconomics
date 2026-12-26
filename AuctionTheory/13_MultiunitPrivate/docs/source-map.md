# Source map: Multiunit auctions with private values (Chapters 12-13)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapters 12-13 (pp. 173-201). Lean names are relative to `Krishna.MultiunitPrivate`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Chapter 12: An Introduction to Multiple-Object Auctions (pp. 173-184)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 173 | Overview of multiple-object auctions | Not formalised (verbal) |
| §12.1, p. 174 | Bid vectors `b_1 ≥ ... ≥ b_K`; willingness to pay for `n` units | `BidVec`, `totalValue`, `totalValue_succ` |
| (12.1), p. 174 | The demand function is the inverse of the bid vector (range corrected) | `demand`, `equation_12_1`, `equation_12_1_range` |
| p. 175 | Between `b_{k+1}` and `b_k` exactly `k` units are demanded | `claim_12_demand_eq_iff` |
| p. 175 | Demand is nonincreasing in the price | `claim_12_demand_antitone` |
| p. 175 | Submitting a bid vector is equivalent to submitting a demand function | `isGreatest_demand`, `demand_bijOn` |
| pp. 175-176 | Standard auction: the `K` highest of the `N K` bids win; ties broken at random | `IsWinning`, `units`, `tieAverage`, `MultiunitFormat` |
| p. 175 | Example with `K = 6`: winning bids and units `3, 1, 2` | `example_12_winning`, `example_12_units` |
| p. 176 | Aggregate demand, and its intersection with supply | `aggregateDemand`, `aggregateDemand_eq_card`, `demand_eq_supply_iff` |
| §12.1.1, p. 176 | Discriminatory payment rule | `discriminatory` |
| (12.2), p. 176 | Residual supply; it is nondecreasing | `residualSupply`, `equation_12_2`, `claim_12_residualSupply_monotone` |
| p. 176 | The discriminatory payment is an area under the own demand function | `claim_12_discriminatory_area` |
| p. 176 | Example: bidder 1 pays 137 (all bidders: 137, 42, 80) | `example_12_discriminatory` |
| pp. 176-177 | For the same bids the discriminatory auction raises more; no conclusion on equilibrium revenue | `claim_12_payment_order` |
| p. 177 | `K = 1`: the discriminatory auction is a first-price auction | `claim_12_discriminatory_one` |
| §12.1.2, p. 177 | Any price between highest losing and lowest winning bid clears the market (false at the lower end) | `demand_eq_supply_iff`, `claim_12_clearing_printed_false` |
| p. 177 | The market-clearing price is the highest losing bid | `clearingPrice`, `clearingPrice_le_lowestWinningBid`, `uniformPrice` |
| p. 177 | Competing bids `c^{-i}` | `competing`, `competing_antitone` |
| p. 177 | Bidder `i` wins exactly `n` units iff he defeats exactly `n` competing bids | `claim_12_units_iff` |
| (12.3), p. 177 | Residual supply in terms of competing bids | `equation_12_3`, `lt_residualSupply_iff` |
| p. 178 | `p = max(b_{k+1}, c_{K-k+1})` | `claim_12_price_a` |
| p. 178 | `p = max_i b^i_{k_i+1}` | `claim_12_price_b` |
| p. 178 | Example: competing bids, `p = 32`, bidder 1 pays 96 (all bidders: 96, 32, 64) | `example_12_competing`, `example_12_price`, `example_12_uniform`, `claim_12_uniform_area` |
| p. 178 | `K = 1`: the uniform-price auction is a second-price auction | `claim_12_uniform_one` |
| §12.1.3, pp. 178-179 | Vickrey payment rule | `vickrey`, `equation_13_3` |
| p. 179 | Example: bidder 1 pays 72 (all bidders: 72, 32, 60) | `example_12_vickrey` |
| p. 179 | The Vickrey payment is the area under the residual supply function | `claim_12_vickrey_area` |
| p. 179 | The Vickrey payment is the externality exerted on the others | `claim_12_externality` |
| p. 179 | Example: without bidder 1 two of his units go to bidder 2 and one to bidder 3 | `example_12_absent` |
| p. 179 | `K = 1`: the Vickrey auction is a second-price auction | `claim_12_vickrey_one` |
| p. 179 | Variant: all units sold at the average winning bid | `averagePrice`, `averageBid_mul`, `claim_12_average_revenue` |
| §12.2.1, pp. 179-180 | Multiunit Dutch auction; outcome equivalent to the discriminatory auction | `dutchSales`, `dutchPay`, `dutchPayoff`, `dutch_const`, `claim_12_dutch` |
| p. 180 | This equivalence is not strategic | `claim_12_dutch_not_strategic` |
| p. 180 | "With private values" the information in the Dutch auction "is irrelevant" (false) | `claim_13_dutch_printed_false` |
| §12.2.2, p. 180 | Multiunit English auction; outcome equivalent to the uniform-price auction | `ascendingSales`, `endPrice`, `englishPayoff`, `ascending_const`, `claim_12_english` |
| p. 180 | This equivalence is only weak | `claim_12_english_not_strategic` |
| p. 180 | "With private values, this information is irrelevant" (false) | `claim_12_english_information_printed_false` |
| §12.2.3, pp. 180-181 | Ausubel auction; outcome equivalent to the Vickrey auction, same pricing rule | `clinched`, `ausubelPay`, `ausubelPayoff`, `ausubelPay_eq`, `claim_12_ausubel` |
| p. 181, footnote 3 | The residual supply jumps by more than one unit only if there are ties | `claim_12_footnote_3` |
| pp. 181-182, Figure 12.4 | Example: residual supplies at 20, 24, 28, 32 (values just above these prices) | `example_12_residualSupply`, `example_12_residualSupply_printed_false`, `residualSupply_eventually`, `example_12_supplyAbove` |
| pp. 181-182, Figure 12.4 | Example: course of the auction, sales and payments | `clinched_const`, `exists_event`, `example_12_ausubel`, `example_12_ausubel_payment` |
| p. 182 | Clinched units are won whatever happens later | `clinched_le_units`, `clinched_lt_units_open` |
| p. 182, Figure 12.5 | Summary of the equivalences; they are weak | `claim_12_dutch`, `claim_12_english`, `claim_12_ausubel`, `claim_12_dutch_not_strategic`, `claim_12_english_not_strategic`, `claim_12_ausubel_not_strategic` |
| p. 182, footnote 4 | Origin of the word "clinched" | Not formalised (verbal) |
| p. 183 | Outline of Part II, history of treasury and electricity auctions | Not formalised (verbal, empirical) |
| p. 184 | Share auctions of a divisible good | Not formalised (a remark on another model, no claim is stated precisely) |
| p. 184 | Voucher auctions: shares, everybody wins | `voucherShare`, `claim_12_voucher` |
| p. 184 | Voucher auctions are equivalent to a lottery | `claim_12_lottery` |
| p. 184 | Voucher auctions are inefficient | `claim_12_voucher_inefficient` |

## Section 13.1: The Basic Model (pp. 185-187)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 185 | Total value of `k` units; marginal values are declining | `totalValue`, `claim_13_declining` |
| (13.1), p. 185 | The set of value vectors | `valueSet`, `equation_13_1` |
| p. 185 | Independent, identically distributed value vectors with a density | `symmetricSignals`, `IsValueLaw`, `isValueLaw_withDensity`, `uniformValueLaw` |
| (13.2), p. 186 | True demand function (range corrected) | `equation_13_2`, `claim_13_true_demand` |
| p. 186 | Limited demand model, single-unit demand | `limitedSet`, `claim_13_limited`, `claim_13_single_unit` |
| p. 186 | Multiuse model: units go to the best uses | `multiuseValue`, `claim_13_multiuse`, `claim_13_multiuse_law` |
| pp. 186-187 | Every equilibrium of the discriminatory auction is equivalent to one of the Dutch auction (false) | `singleUnit_isBNE`, `claim_13_dutch_printed_false` |
| pp. 186-187 | Every equilibrium of the uniform-price auction is equivalent to one of the English auction (false) | `kindBid_isBNE`, `claim_13_english_equivalence_printed_false` |
| pp. 186-187 | Every equilibrium of the Vickrey auction is equivalent to one of the Ausubel auction | `claim_13_vickrey_ausubel` |

## Section 13.2: Vickrey Auctions (pp. 187-189)

| Source | Claim | Lean |
| --- | --- | --- |
| (13.3), p. 187 | Payment in a Vickrey auction | `equation_13_3` |
| p. 187 | Prices of the successive units are increasing (index corrected) | `claim_13_prices_monotone`, `claim_13_prices_printed_false` |
| p. 188, proof | With truthful bids the units won are those with a value above the price | `claim_13_truthful_signs`, `vickrey_payoff_truthful`, `vickrey_le_truthful` |
| Proposition 13.1, p. 188 | Truthful bidding is weakly dominant | `proposition_13_1`, `proposition_13_1_exPost`, `proposition_13_1_symmetric` |
| p. 188 | Symmetry is not needed | `proposition_13_1` |
| Proposition 13.2, p. 188 | The Vickrey auction is efficient | `proposition_13_2`, `isEfficientAlloc_iff` |
| p. 188 | Ausubel auction: truthful demand reduction is an equilibrium, the allocation is efficient | `claim_13_ausubel`, `claim_13_ausubel_efficient` |
| p. 189 | Example of unfairness: values `(10, 6)` and `(9, 2)` | `example_13_unfair` |
| p. 189 | The bidder with the higher bids pays no more for the same number of units | `claim_13_competing_le`, `claim_13_unfair` |

## Section 13.3: Efficiency in Multiunit Auctions (pp. 189-190)

| Source | Claim | Lean |
| --- | --- | --- |
| (13.4), p. 189 | Efficiency for all values requires bids to be ranked like values (corrected) | `EfficientAt`, `equation_13_4`, `equation_13_4_printed_false` |
| pp. 189-190 | Efficient strategies are separable and symmetric | `proposition_13_3_countable`, `proposition_13_3_continuous` |
| p. 190 | Conversely a single increasing function gives an efficient allocation | `proposition_13_3_if`, `claim_13_weakly_increasing_false` |
| p. 190 | In the Vickrey auction this function is the identity | `claim_13_vickrey_identity` |
| Proposition 13.3, p. 190 | Efficient iff the bids are one increasing function of the marginal values (corrected) | `proposition_13_3`, `proposition_13_3_countable`, `proposition_13_3_continuous`, `proposition_13_3_printed_false` |

## Section 13.4: Uniform-Price Auctions (pp. 190-196)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 190 | Pure strategy equilibria exist | Not formalised (cited from the literature) |
| p. 191 | When exactly `k` units are won, and the price | `claim_12_units_iff`, `claim_12_price_a` |
| p. 191, Figure 13.2 | Outcomes with two units | `uniform_two_outcome`, `claim_13_payoff_regions` |
| p. 191 | A bid above the marginal value is weakly dominated (corrected for ties) | `BidDominates`, `claim_13_overbid`, `claim_13_dominated_printed_false` |
| p. 192 | A first bid below the value is weakly dominated (corrected for ties) | `claim_13_first_unit`, `claim_13_dominated_printed_false` |
| pp. 191-192 | Conversely, the bid vectors with `b_1 = x_1` and `b_k ≤ x_k` are undominated | `claim_13_undominated_of_le`, `claim_13_undominated_iff`, `claim_13_undominated_two`, `isUndominated_iff_bids` |
| p. 192 | Bid shading is the same as reducing the demand function | `claim_13_demand_reduction` |
| p. 192 | Expected payoff with two units as a sum of two integrals | `claim_13_payoff_regions`, `claim_13_payoff_units` |
| p. 193 | Expected payoff in terms of `H_1` and `H_2` | `claim_13_payoff_density`, `claim_13_payoff_two` |
| (13.5), p. 193 | Derivative with respect to `b_2` | `equation_13_5` |
| p. 193 | The derivative at `b_2 = x_2` is negative (corrected) | `claim_13_derivative_at_value`, `claim_13_derivative_neg` |
| p. 193 | Hence `b_2 < x_2` | `shading_profitable`, `demand_reduction` |
| p. 193 | The two effects of a higher second bid | Not formalised (verbal discussion of (13.5)) |
| p. 194 | Every bid but the first may determine the price (false for `N < K`) | `demand_reduction`, `proposition_13_4_printed_false` |
| p. 194 | In a Vickrey auction the own bids do not affect the price of a unit | `competing_update`, `equation_13_3` |
| p. 194 | In the example of Chapter 12 bidder 1's fourth bid is the price | `example_12_price`, `claim_12_price_a` |
| Proposition 13.4, p. 194 | First bids are truthful, the others are shaded (corrected) | `proposition_13_4`, `proposition_13_4_two`, `proposition_13_4_printed_false`, `problem_13_3_truthful` |
| Proposition 13.5, p. 194 | Undominated equilibria are inefficient | `proposition_13_5` |
| Example 13.1, p. 195 | `(x_1, 0)` is an equilibrium | `example_13_1` |
| Example 13.1, p. 195 | Each bidder wins one unit, the price is zero | `example_13_1_outcome`, `example_13_1_ae` |
| Example 13.1, p. 195 | `F_1`, the derivative of the payoff and its bound | `example_13_1_cdf`, `example_13_1_derivative`, `example_13_1_bound` |
| Example 13.1, p. 195 | The equilibrium is inefficient | `example_13_1_inefficient` |
| Example 13.1, p. 195 | No low revenue equilibria if `N > K` (true for undominated equilibria only) | `claim_13_low_revenue`, `claim_13_low_revenue_printed_false` |
| §13.4.2, p. 196 | With single-unit demand truthful bidding is dominant, and the auction is efficient | `claim_13_single_dominant`, `claim_13_single_efficient` |

## Section 13.5: Discriminatory Auctions (pp. 196-201)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 196 | Pure strategy and symmetric equilibria exist | Not formalised (cited from the literature) |
| p. 196 | Winning a unit at a bid equal to its value is no gain | `claim_13_discriminatory_truthful` |
| p. 196 | A first bid above all second bids can be reduced | `claim_13_highest_bid` |
| (13.6), p. 196 | The highest bids on the two units are equal (with suprema) | `equation_13_6` |
| pp. 196-197 | `H_1` stochastically dominates `H_2` | `claim_13_stochastic_dominance` |
| (13.7), p. 197 | Expected payoff, both forms | `equation_13_7`, `claim_13_discriminatory_units`, `claim_13_discriminatory_regions` |
| (13.8), p. 197 | First-order condition for the first bid | `equation_13_8` |
| (13.9), p. 197 | First-order condition for the second bid | `equation_13_9` |
| p. 197 | If `b_1 > b_2` the bids are separable (needs unique solutions) | `claim_13_separable` |
| (13.10), p. 197 | First-order condition for a flat demand | `equation_13_10`, `claim_13_flat_direction` |
| p. 197 | The set of values with the same optimal flat demand is convex | `claim_13_optimal_convex` |
| §13.5.1, pp. 197-198 | No closed form is available; analogy with asymmetric first-price auctions | Not formalised (verbal) |
| p. 198, Figure 13.4 | Without the constraint, bids on the second unit are higher | `claim_13_second_unit_aggressive` |
| p. 198 | Flat demands have positive probability | `proposition_13_6` |
| pp. 198-199 | The multiuse model satisfies the reverse hazard rate condition | `claim_13_multiuse_reverse_hazard`, `claim_13_multiuse_marginals`, `multiuse_reverse_hazard_uniform` |
| p. 199 | Demands are downward sloping if `x_2` is small, with positive probability | `claim_13_sloping`, `proposition_13_6` |
| Proposition 13.6, p. 199 | Flat demands for close values, downward sloping demands for distant ones (hypotheses added) | `proposition_13_6`, `separableBids_of_logConcave` |
| p. 199, Figure 13.5 | The two regions are separated by a curve | `proposition_13_6` |
| p. 200 | Iso-bid lines: vertical and horizontal below the curve | `claim_13_separable` |
| p. 200 | Slope of the iso-bid lines above the curve (corrected) | `claim_13_isobid`, `claim_13_isobid_printed_false` |
| p. 200 | Iso-bid lines "typically" get flatter | Not formalised (no precise claim) |
| Proposition 13.7, p. 200 | Every equilibrium is inefficient | `proposition_13_7` |
| §13.5.2, p. 200 | Single-unit demand: `E[Y_K given Y_K < x]` is an equilibrium | `kthMeanBid`, `claim_13_single_discriminatory` |
| §13.5.2, p. 200 | Single-unit demand: this equilibrium is efficient | `claim_13_single_discriminatory_efficient` |
| §13.5.2, p. 200 | Without symmetry the auction is not efficient | Not formalised here (the case of one unit is in Chapter 4) |

## Problems and Notes of Chapter 13 (pp. 201-202)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 13.1, p. 201 | Three units: `(x_1, (x_2)², 0)` is an equilibrium | `problem_13_1`, `problem_13_1_instance` |
| Problem 13.2, p. 201 | Uncertain supply: bidding the value is weakly dominant | `problem_13_2`, `problem_13_2_supply`, `problem_13_2_strict` |
| Problem 13.3, p. 201 | Many equilibria `(x_1, γ(x_1))` | `problem_13_3`, `problem_13_3_everywhere`, `problem_13_3_instance` |
| Problem 13.3, p. 201 | The assumptions force `X_1 = X_2` | `problem_13_3_degenerate`, `problem_13_3_no_density` |
| Chapter notes, pp. 201-202 | History, existence and asymptotic efficiency | Not formalised (references to the literature) |
