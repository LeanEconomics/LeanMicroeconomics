# Source map: Efficiency and the English auction (Chapter 9, Appendix E)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapter 9 (pp. 129-144) and Appendix E (pp. 289-293). Lean names are relative to `Krishna.EnglishEfficiency`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Chapter 9, introduction (pp. 129-130)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 129 | With private values, dropping out at (bidding) one's value is an equilibrium of the English and the second-price auction, and both allocate efficiently | `claim_9_private_english`, `claim_9_private_second_price`; optimality against arbitrary plans of the others: `stay_until_value_optimal` |
| p. 129 | Revenue comparison with interdependent values | Not formalised here: recalls Chapter 6 |
| p. 130 | Valuations: continuously differentiable, `v_i(0) = 0`, `∂v_i/∂x_j ≥ 0`, `∂v_i/∂x_i > 0` | `Valuations`; monotonicity `Valuations.v_mono`, `Valuations.v_strict` |
| p. 130 | The distribution of signals plays no role; ex post equilibrium | `IsExPostEquilibrium`, `isExPostEquilibrium_iff_noRegret`, `IsExPostEquilibrium.isExPost` |
| p. 130 | The remarks on Example 6.4 and Proposition 6.7 | Not formalised here: Chapter 6 |

## 9.1 The Single Crossing Condition (pp. 130-131)

| Source | Claim | Lean |
| --- | --- | --- |
| (9.1), p. 130 | Pairwise single crossing condition | `SingleCrossingOn`, `Valuations.SingleCrossing`; maximal values `IsMaximal` |
| Figure 9.1, left | At the top, `v_j` crosses `v_i` at most once as a function of `x_j` | `Valuations.singleCrossing_raise`, `Valuations.SingleCrossing.local_gain` |
| Figure 9.1, right | Two iso-value curves with the same value cross at most once (two bidders) | `figure_9_1` |
| (9.2), p. 131 | `v'_ij` is the partial derivative of `v_i` with respect to `x_j` | `Valuations.equation_9_2`, `Valuations.dv_unique` |

## 9.2 Two-Bidder Auctions (pp. 131-134)

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 9.1, p. 131 | Two bidders, single crossing: there is an efficient ex post equilibrium of the English auction | `proposition_9_1` |
| (9.3), pp. 131-132 | Existence of continuous increasing solutions of the break-even conditions | `lemma_9_2_all`, `averageCrossing_hasBreakEvenPaths` (with `averageCrossing_iff_singleCrossing`) |
| pp. 131-132 | The inverses of a solution of (9.3) for `p ≤ min_i φ_i⁻¹(ω_i)` form an equilibrium | False as printed: `lemma_9_1_printed_false`. Corrected: `lemma_9_1` |
| p. 132 | The bidder with the longer stay has the higher value | `maximal_of_last`, `lemma_9_3` |
| p. 132 | Break-even: if the others leave at `β_i(x_i)`, bidder `i`'s value equals the price | `v_exitTime`, `breakEvenPath_exitTime` |
| p. 133 | With two bidders the English and the second-price auction are equivalent | `twoBidder_outcome`, `twoBidder_payoff`, `twoBidder_equilibrium`, `twoBidder_efficient` |
| p. 133 | Proposition 9.1 for the second-price auction | `proposition_9_1_second_price` |
| p. 133 | The equivalence fails with three or more bidders | `example_9_4` |
| Example 9.1, p. 133 | The single crossing condition holds | `example_9_1_singleCrossing` (for `0 < α < 1`); it fails for `α = 0`: `example_9_1_printed_false` |
| Example 9.1, pp. 133-134 | There is no efficient equilibrium for `α < 1/18` | `example_9_1` (no efficient strategies at all, for `0 ≤ α < 1/18`) |
| p. 134 | Single crossing is not sufficient with three bidders | `example_9_1_average` |

## 9.3 The Average Crossing Condition (pp. 134-135)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 134 | The average value `v̄_A`; its derivative is the average of the influences | `average`, `Valuations.hasDeriv_average` |
| (9.4), p. 134 | Average crossing condition | `AverageCrossingOn`, `Valuations.AverageCrossing` |
| (9.5), p. 134 | `v'_jj > v̄'_A > v'_ij` | `equation_9_5` |
| p. 134 | Average crossing implies single crossing | `averageCrossing_singleCrossing` |
| p. 134 | The two conditions are equivalent with two bidders | `averageCrossing_iff_singleCrossing` |
| Figure 9.2 | Picture of (9.5) | `equation_9_5` |

## 9.4 Three or More Bidders (pp. 135-136)

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 9.2, p. 135 | Average crossing: there is an efficient ex post equilibrium of the English auction | `proposition_9_2`; the strategies: `proposition_9_2_strategy` |
| Figure 9.3, pp. 135-136 | The regions `S_j` and `A_j` of the simplex | `figure_9_3_single`, `figure_9_3_average` |
| p. 135 | Private values satisfy the average crossing condition | `private_averageCrossing` |
| p. 135 | Pure common values are a limiting case | `common_limit` |
| Footnote 1, p. 135 | Pure common values violate the single crossing condition | `common_not_singleCrossing` |
| p. 136 | Separable values satisfy the average crossing condition | `separable_dv`, `separable_averageCrossing` |

## 9.5 Proof of Proposition 9.2 (pp. 136-141)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 136-137 | Strategies `β_i^A(x_i, p_{N∖A})`, the course of the auction | `ExitPlan`, `ClockState`, `clockStep`, `winners`, `salePrice`, `englishPayoff` |
| p. 137 | The requirement `β_i^A > max p_{N∖A}` | Replaced by the convention that a plan below the current price means to leave at once: `plannedExit` |
| p. 137 | The signals of those who left can be inferred; strategies are increasing | `inference_unique`, `inferredCaps_eq`, `exitTime_strictMono` |
| (9.6), p. 137 | Break-even conditions in every subauction | `BreakEvenAt`, `IsBreakEvenPath`, `HasBreakEvenPaths`, `breakEvenPath`, `breakEvenPath_spec` |
| Lemma 9.1, p. 137 | The inverses of the break-even functions form an ex post equilibrium | `lemma_9_1`; false as printed: `lemma_9_1_printed_false` |
| p. 137 | Simultaneous exits | Included: `IsOver`, `leavers`, `RegularPlans.price`, `RegularPlans.winners` |
| (9.7), (9.8), p. 138 | After an exit the new inverse strategies agree with the old ones at that price, and are higher later | `equation_9_8`, `subauction_agree` |
| p. 139 | The argument is not affected if the signals are common knowledge | Built into `IsExPostEquilibrium` |
| Lemma 9.2, p. 139 | Unique differentiable increasing solutions of (9.9) | `lemma_9_2`, `lemma_9_2_all`; false as printed: `lemma_9_2_printed_false`. Continued to all prices: `averageCrossing_hasBreakEvenPaths`, `breakEven_unique` |
| (9.10), pp. 139-140 | (9.10) is equivalent to the system of differential equations | `equation_9_10_iff`, `breakEven_hasDeriv` |
| p. 140 | The subauction after an exit, with the initial condition `φ_A(p_N) = x_A` | `lemma_9_2`, `equation_9_8` |
| Lemma 9.3, pp. 140-141 | Strategies whose inverses satisfy (9.6) are efficient | `lemma_9_3` (`FollowsBreakEven`; satisfied by `breakEvenStrategy_follows`) |

## 9.6 Miscellany (pp. 141-143)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 141 | Efficient if and only if the bidder with the highest value never drops out | `claim_9_6_efficient_iff` |
| p. 141 | Symmetric model: at every stage the bidder with the lowest value drops out | `claim_9_6_symmetric`, `symmetric_averageCrossing`; instance `symmetricValuations_symmetric` |
| p. 141 | The same with separable values | `claim_9_6_separable` |
| Example 9.2, p. 142 | Average crossing holds | `cyclicValuations_averageCrossing` |
| Example 9.2, p. 142 | `β_i^N(x_i) = (4/3) x_i` | `example_9_2_strategy` |
| Example 9.2, p. 142 | Bidder 1 drops out first although `v_2 < v_1 < v_3` | `example_9_2` (for `ε < 1 - √2/2`), `example_9_2_small` |
| Example 9.3, p. 142 | Average crossing fails; no solution of the break-even conditions | `example_9_3_no_break_even` |
| Example 9.3, p. 142 | The wait-and-see strategies form an efficient equilibrium | `example_9_3` (corrected); as printed: `example_9_3_printed`, `example_9_3_printed_false` |
| Example 9.4, p. 143 | The second-price auction has no efficient equilibrium, the English auction has one | `example_9_4`, `example_9_4_values` |
| p. 143 | The results do not depend on the distribution of signals | `isExPostEquilibrium_iff_noRegret` |
| Footnote 4, p. 143 | Valuations as conditional expectations | Not formalised: a remark on the interpretation |

## Problems (pp. 143-144)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 9.1 (a) | An efficient ex post equilibrium from the break-even conditions: `β_i(x_i) = x_i` | `problem_9_1_a_strategy`, `problem_9_1_a`, `problemValuations_singleCrossing` |
| Problem 9.1 (b) | It survives iterated elimination of weakly dominated strategies, and nothing else does | `problem_9_1_b`; the sets left after each step: `survivors_succ`; no finite number of steps is enough: `problem_9_1_b_rounds` |
| Problem 9.2 | Ordinality of the average crossing condition | `problem_9_2`, `problem_9_2_on`; false as printed: `problem_9_2_printed_false` |
| Chapter notes, p. 144 | Results of Maskin, Wilson, Krishna, Dubra et al. and Izmalkov | Not formalised: references to the literature without statements that could be checked |

## Appendix E (pp. 289-293)

| Source | Claim | Lean |
| --- | --- | --- |
| (E.1), (E.2), p. 289 | Dominant average condition | `DominantAverage`, `dominantAverage_instance` |
| p. 289 | Deleting a below-average entry raises the average; `A_i` satisfies the condition | `claim_E_delete_average`, `claim_E_delete` |
| Lemma E.1, p. 289 | `A x = e` has a unique solution `x ≫ 0` | `lemma_E_1` |
| (E.4), (E.5), p. 290 | `(n - 1) + c_i > 0` and `c_i < 1` | `equation_E_5` |
| (E.6), p. 290 | `∑ 1 / (1 - c_i) > 1` | `equation_E_6` |
| Step 4, pp. 291-292 | `det A ≠ 0`; the solution is unique | `lemma_E_1_det`, `lemma_E_1_unique` |
| (E.7)-(E.12), pp. 291-292 | Steps of an argument by contradiction | Not stated separately: replaced by `averaging` |
| p. 292 | Dominant weighted average condition; it is weaker | `DominantWeightedAverage`, `DominantAverage.weighted` |
| p. 293 | Lemma E.1 under the weaker condition | `lemma_E_1_weighted`, `lemma_E_1_weighted_det`, `lemma_E_1_weighted_unique` |
| p. 293 | Dominant diagonal and `a_ij ≤ 0` off the diagonal imply dominant weighted averages | `claim_E_dominant_diagonal` (within rows), `claim_E_dominant_diagonal_column` (within columns); false without a positive diagonal: `claim_E_dominant_diagonal_printed_false` |
