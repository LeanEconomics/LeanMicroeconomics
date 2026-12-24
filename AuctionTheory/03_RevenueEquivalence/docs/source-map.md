# Source map: The revenue equivalence principle (Chapter 3)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapter 3 (pp. 27-35). Lean names are relative to `Krishna.RevenueEquivalence`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 3.1 Main result (pp. 27-29)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 27, opening | First- and second-price auctions have the same expected revenue (Proposition 2.3), here as a case of revenue equivalence | `claim_3_first_second` |
| p. 27 | Standard auction: the highest bidder gets the object | `IsStandardRule`, `claim_3_a` |
| p. 27 | A lottery is not standard | `lotteryProb`, `lotteryProb_sum`, `claim_3_lottery` |
| p. 28 | The bid `β(z)` wins with probability `G(z)`; the payoff is `G(z) x - m(z)`, and `m(z)` does not depend on `x` | `half_winChance`, `claim_3_b`, `increasingEq_condition` |
| p. 28, Proposition 3.1 | Every symmetric increasing equilibrium of every standard auction with `m(0) = 0` gives the same expected revenue | `IsIncreasingEq`, `proposition_3_1`, `proposition_3_1_revenue`; finite mean and payments between `0` and the bid: `proposition_3_1_finite_mean` |
| Proposition 3.1, assumptions | `m(0) = 0` is automatic if nobody pays more than his bid; the reserve price and "increasing" matter | `PaysAtMostBid.payment_zero`, `proposition_3_1_reserve_false`, `proposition_3_1_weakly_false` |
| Proposition 3.1, instances | The equilibria of Chapter 2 satisfy the assumptions | `firstPrice_isIncreasingEq`, `secondPrice_isIncreasingEq` |
| p. 28, (3.1) | `m'(y) = g(y) y`; the differentiability is a conclusion | `equation_3_1` |
| p. 28, (3.2) | `m(x) = ∫₀ˣ y g(y) dy = G(x) E[Y₁ : Y₁ < x]` | `equation_3_2`, `increasingEq_payment`, `envelope_payment` |
| p. 29, Example 3.1 | Uniform values: `m(x) = (N-1)/N x^N`, `E[m(X)] = (N-1)/(N(N+1))`, revenue `(N-1)/(N+1)` | `example_3_1`, `example_3_1_secondPrice` |

## 3.2.1 Unusual auctions: the all-pay auction (pp. 29-30)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 29 | Rules of the all-pay auction | `allPay` |
| p. 29 | Lobbying as an all-pay auction | Interpretation, no mathematical statement |
| p. 30 | The expected payment equals the bid | `claim_3_c` |
| p. 30 | Revenue equivalence implies `β^AP(x) = ∫₀ˣ y g(y) dy` | `allPayBid`, `allPayBid_eq`, `allPay_necessary` |
| p. 30 | The payoff from `β(z)` is `G(z)(x - z) + ∫₀ᶻ G`, as in a first-price auction | `allPay_payoff_eq_firstPrice` |
| p. 30 | `β^AP` is a symmetric equilibrium, against all bids, at all values in `[0, ω]` | `allPay_isSymmetricEq`, `allPay_isIncreasingEq`, `allPay_unique` |

## 3.2.1 Unusual auctions: the third-price auction (pp. 30-32)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 30 | Rules of the third-price auction; the winner pays the second-highest rival bid | `thirdPrice`, `orderStat_three_eq` |
| p. 30 | No such mechanism is known to be used | Empirical remark, no mathematical statement |
| p. 30, (3.3) | `m^III(x) = ∫₀ˣ y g(y) dy` | `equation_3_3` |
| p. 31 | Density of `Y₂` conditional on `Y₁ < x` | `claim_3_d` |
| p. 31, (3.4) | `m^III(x)` as a conditional expectation and as an integral | `equation_3_4_cond`, `equation_3_4` |
| p. 31 | First differentiation: `∫₀ˣ β f₁^{(N-2)} = x F₁^{(N-2)}(x)`, without assuming that `β` is continuous | `thirdPrice_first_derivative` |
| p. 31 | Second differentiation: `β^III(x) = x + F(x)/((N-2) f(x))` | `thirdPrice_necessary`, `thirdPriceBid_eq` |
| p. 32 | `F/f` increasing is the same as `ln F` concave, and implies that `β^III` is increasing | `logConcave_iff`, `thirdPriceBid_strictMonoOn` |
| p. 32, Proposition 3.2, (3.5) | `β^III` is a symmetric equilibrium if `F` is log-concave | `proposition_3_2`; at the value `ω`: `proposition_3_2_closed`; uniqueness: `proposition_3_2_unique` |
| Proposition 3.2, the exact condition | An increasing equilibrium exists iff `x + F/((N-2) f)` is strictly increasing; log-concavity is sufficient, not necessary | `proposition_3_2_iff`, `proposition_3_2_of_strictMono`, `proposition_3_2_logConcave_role` |
| Proposition 3.2, instances | Uniform and exponential values | `example_thirdPrice_uniform`, `example_thirdPrice_exponential` |
| p. 32 | The equilibrium bid exceeds the value | `thirdPriceBid_gt` |
| p. 32 | Bidding below the value is dominated | `claim_3_e` |
| p. 32 | Bidding above the value is not dominated | `claim_3_f`, `thirdPriceBid_undominated`; value `0`: `claim_3_f_zero` |
| p. 32 | Gain and loss from a bid `b > x` | `claim_3_g_identity`, `overbidGain_eq`, `overbidLoss_eq` |
| p. 32 | The gain is of order `ε²`, the loss of order `ε³` | The gain is of order `ε`: `overbidGain_order`, `claim_3_g_printed_false`, `overbid_uniform`; the loss: `overbidLoss_order` |
| p. 32 | It is optimal to bid more than the value | `claim_3_g` |
| p. 32 | `β^I(x) < β^II(x) = x < β^III(x)` | `claim_3_ranking` |

## 3.2.2 Uncertain number of bidders (pp. 32-34)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 32-33 | Potential bidders, a random set of actual bidders, independent of the values | `Participation`, `entryPayoff`, `entryPayoff_eq`, `entryPayoff_of_certain` |
| p. 33 | The probabilities `p_n`; all participants hold the same beliefs if the process is symmetric | `Participation.belief`, `Participation.HasBeliefs`, `Participation.sum_belief`, `Participation.hasBeliefs_of_symmetric`; instance: `independentEntry_beliefs` |
| p. 33 | The bid `β(z)` wins with probability `G(z) = ∑ p_n F(z)ⁿ`; the payoff is `G(z) x - m(z)` | `mixG`, `entryWin_eq`, `claim_3_h_payoff` |
| p. 33 | Revenue equivalence holds with an uncertain number of bidders | `IsIncreasingEntryEq`, `claim_3_h`, `claim_3_h_revenue` |
| p. 33 | Bidding one's value remains dominant in a second-price auction | `claim_3_i_dominant`, `claim_3_i_isEq` |
| p. 33 | `m^II(x) = ∑ p_n G⁽ⁿ⁾(x) E[Y₁⁽ⁿ⁾ : Y₁⁽ⁿ⁾ < x]` | `claim_3_i_payment` |
| p. 33 | `m^I(x) = G(x) β(x)` | `entryFirst_payment` with `entryWin_eq` |
| p. 34 | `β` is the weighted average of the `β⁽ⁿ⁾` | `entryFirstBid`, `claim_3_j_average`, `claim_3_j_necessary` |
| p. 34 | It is an equilibrium, and the only increasing one | `claim_3_j_isEq`, `claim_3_j`; `p₀ = 1`: `claim_3_j_alone`; instance: `independentEntry_equilibria` |
| pp. 33-34 | The first- and the second-price auction yield the same revenue | `claim_3_i_j_revenue` |

## Problems (p. 34)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 3.1, rules | War of attrition with two bidders | `warOfAttrition`, `warOfAttrition_two` |
| Problem 3.1 a | `β(x) = ∫₀ˣ y f(y)/(1 - F(y)) dy` is the only increasing symmetric equilibrium | `attritionBid`, `problem_3_1_a`, `problem_3_1_a_isEq`, `problem_3_1_a_necessary`; at a finite `ω`: `problem_3_1_top` |
| Problem 3.1 b | Uniform values: `β(x) = -x - ln(1 - x)`, revenue `1/3` | `problem_3_1_b` |
| Problem 3.2, rules | Losers-pay auction | `losersPay`, `losersPay_interimPayment` |
| Problem 3.2 a | `β(x) = ∫₀ˣ y g(y) dy / (1 - F(x)^{N-1})` is the only increasing symmetric equilibrium | `losersPayBid`, `problem_3_2_a`, `problem_3_2_a_isEq`; at a finite `ω`: `problem_3_2_top` |
| Problem 3.2 b | `F(x) = 1 - exp(-a x)`: closed form for every `N ≥ 2`; `(exp(a x) - 1 - a x)/a` for `N = 2` | `problem_3_2_b`, `losersPayBid_exponential` |

## Chapter notes (pp. 34-35)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 34-35 | References to the literature | No mathematical statement |
