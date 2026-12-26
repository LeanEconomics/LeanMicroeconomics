# Source map: Qualifications and extensions (Chapter 4)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapter 4 (pp. 37-60). Lean names are relative to `Krishna.Extensions`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Introduction (pp. 37-38)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 37-38 | The assumptions behind revenue equivalence: independence, risk neutrality, no budget constraints, symmetry | Discussion, no mathematical statement |

## 4.1 Risk-averse bidders (pp. 38-42)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 38 | Without risk neutrality the revenue equivalence principle no longer holds | `proposition_4_1` |
| p. 38 | Quasi-linearity of the payoff is crucial for revenue equivalence | Discussion, no separate statement |
| p. 38 | Utility function `u` with `u(0) = 0`, `u' > 0`, `u'' < 0`; bidders maximize expected utility | `IsUtility`, `IsRiskAverse`, `isRiskAverse_of_deriv`, `utilityGame`, `utilityGame_id`; losses: `lossExtension`, `lossExtension_loss` |
| p. 38, Proposition 4.1 | With risk-averse bidders the first-price auction has the greater expected revenue | `proposition_4_1`; in `[0, ∞]`: `proposition_4_1_lintegral` |
| p. 38 | In a second-price auction it is still dominant to bid one's value | `claim_4_1_a`, `claim_4_1_a_real` |
| p. 38 | Increasing equilibrium `γ` with `γ(0) = 0` of the first-price auction | `IsUtilityEq`, `utilityEq_zero`; existence `utilityEq_exists`, uniqueness `utilityEq_unique` |
| p. 38 | Nobody bids more than `γ(ω)` | `claim_4_1_b`, `claim_4_1_b_top` |
| p. 38, (4.1) | `z = x` maximizes `G(z) u(x - γ(z))` | `equation_4_1`; sufficiency: `isUtilityEq_of_condition` |
| p. 38 | First-order condition | `utilityEq_first_order` |
| p. 39, (4.2) | `γ' = u(x - γ) / u'(x - γ) × g / G`; the differentiability of `γ` is a conclusion | `equation_4_2`, `utilityEq_continuousOn` |
| p. 39, (4.3) | Risk neutrality: `β' = (x - β) g / G` | `equation_4_3` |
| p. 39 | `u(y) / u'(y) > y` for `y > 0` | `claim_4_1_c` |
| p. 39, (4.4) | `γ' > (x - γ) g / G` | `equation_4_4` |
| p. 39, (4.5) | `β(x) > γ(x)` implies `β'(x) < γ'(x)` | `equation_4_5` |
| p. 39, (4.6) | `β(0) = γ(0) = 0` | `equation_4_6` |
| p. 39 | `γ(x) > β(x)` for all `x > 0` | `claim_4_1_d`, `riskAverse_bid_gt` |
| p. 39 | Higher bids, hence higher expected revenue | `lintegral_revenue_lt`, `proposition_4_1` |
| pp. 39-40 | Why risk aversion raises bids: "insurance" against losing | Verbal argument, no separate statement |
| p. 40, Example 4.1 | `u(z) = z^α` has relative risk aversion `1 - α` | `crraUtility`, `isRiskAverse_crra`, `example_4_1_coefficient` |
| p. 40, Example 4.1 | `F_α = F^{1/α}` is a distribution function with the same support | `powDist`, `powDist_ω`, `powDist_F` |
| p. 40, Example 4.1 | The differential equation for `γ` | `example_4_1_equation` |
| p. 40, Example 4.1 | `γ(x) = 1/F_α(x) ∫₀ˣ y f_α(y) dy`, the risk-neutral equilibrium for values from `F_α` | `example_4_1`; `N` bidders: `example_4_1_general` |
| p. 40, Example 4.1 | `F_α ≤ F`, and higher bids and revenue | `powDist_F_le`, `powDist_reverse_hazard`, `example_4_1_revenue`; dominance alone does not suffice: `dominance_not_higher_bids` |
| p. 40, Example 4.2 | `u(z) = 1 - e^{-αz}` has absolute risk aversion `α` | `caraUtility`, `isRiskAverse_cara`, `example_4_2_coefficient` |
| p. 41, (4.7) | `u(x - ρ) = E[u(x - Y₁) : Y₁ < z]` has one solution `ρ(z)`, independent of `x` | `gamblePrice`, `equation_4_7` |
| p. 41, Example 4.2 | Bidding `x` is optimal in the second-price auction: `x ∈ argmax_z G(z) E[u(x - Y₁) : Y₁ < z]` | `secondPrice_utility_interim`, `example_4_2_argmax` |
| p. 41, Example 4.2 | The objective equals `G(z) u(x - ρ(z))` | `example_4_2_rewrite` |
| p. 41, Example 4.2 | `ρ` is the equilibrium of the first-price auction | `example_4_2` |
| p. 41, Example 4.2 | CARA bidders are indifferent between the two auctions | `example_4_2_utility` |
| p. 41, Example 4.2 | `ρ` as a "risk premium" | `example_4_2_premium` |

## 4.2 Budget constraints (pp. 42-43)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 42 | Independent types `(X_i, W_i)` with a density on `[0, 1]²`; dependence within a type is admitted (footnote 1) | `typeSquare`, `IsTypeLaw`, `isTypeLaw_of_density` |
| p. 42 | A bidder who cannot pay defaults, does not get the object, and pays a fine | `budgetPayoff`, `budgetGame` |

## 4.2.1 Second-price auctions (pp. 42-44)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 42, Proposition 4.2 | `B^II(x, w) = min{x, w}` is dominant; false at ties at the budget | `proposition_4_2` (corrected), `proposition_4_2_printed_false` |
| p. 42, Proposition 4.2 | With the types of this section, `B^II` is an equilibrium, optimal at every type | `proposition_4_2_equilibrium`, `secondBudgetBid` |
| pp. 42-43 | If `x ≤ w` it is weakly dominant to bid `x` | `claim_4_2_a` |
| p. 43 | If `x > w`, bidding `w` dominates bidding less | `proposition_4_2` |
| p. 43, (4.8) | Types `(x, w)` and `(min{x, w}, 1)` make the same bid and have the same expected payment | `equation_4_8`, `budgetPayment`, `budget_no_default` |
| p. 43, (4.9) | `L^II(x'')`, the types that bid less than `(x'', 1)` | `typesBelow`, `equation_4_9` |
| p. 43, (4.10) | `F^II(x'')`, the probability of outbidding one bidder | `outbidProb`, `equation_4_10` |
| p. 43 | `F^II` is the distribution function of `min{X, W}` | `claim_4_2_b` |
| p. 43 | `(x'', 1)` wins with probability `F^II(x'')^{N-1}` | `claim_4_2_c` |
| p. 43 | The expected utility from the bid `B^II(z, 1)` is `G^II(z) x'' - m^II(z, 1)` | `claim_4_2_d` |
| p. 43, (4.11) | `m^II(x'', 1) = ∫₀^{x''} y g^II(y) dy`; the existence of `g^II` is a conclusion | `equation_4_11` |
| p. 44, (4.12) | Expected revenue is `E[Y₂^{II(N)}]`; the printed formula lacks the factor `N` | `budgetRevenue`, `equation_4_12`, `equation_4_12_printed_false` |
| p. 44, Figure 4.1 | Types with the same bid | Illustration |

## 4.2.2 First-price auctions (pp. 44-45)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 44, (4.13) | An equilibrium of the form `B^I(x, w) = min{β(x), w}` | `firstBudgetBid`, `IsBudgetEq`, `BudgetOptimal`, `IsBudgetEq.budgetOptimal`, `isBudgetEq_of_budgetOptimal` |
| p. 44 | `β(x) < x`; true if low types have positive probability | `claim_4_2_f`, `claim_4_2_f_printed_false` |
| p. 44 | Sufficient conditions for existence of such an equilibrium exist | The book states none. For the laws in the examples: `isBudgetEq_linear`, `isBudgetEq_bindingLaw`, `isBudgetEq_slackLaw` |
| p. 44 | A value `x'` with `β(x') = min{β(x), w}`; `(x', 1)` and `(x, w)` make the same bid | `equation_4_13_equal_type`; in general: `equalValue`, `BudgetOptimal.payoff_equalValue` |
| p. 45, (4.14) | `L^I`, `F^I` | `typesBelow`, `outbidProb`, `equation_4_14`; expected utility: `BudgetOptimal.payoff_eq_integral` |
| p. 45, (4.15) | `E[R^I] = E[Y₂^{I(N)}]` | `equation_4_15` |

## 4.2.3 Revenue comparison (p. 45)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 45 | `L^I(x) ⊂ L^II(x)` and `F^I(x) ≤ F^II(x)` | `typesBelow_subset`, `claim_4_2_g` |
| p. 45 | `F^I(x) < F^II(x)` for all `x ∈ (0, 1)`; true with full support | `FullSupport`, `claim_4_2_h`, `claim_4_2_h_printed_false` |
| p. 45, Proposition 4.3 | The first-price auction has the greater expected revenue, if `Prob[W < X] > 0` | `proposition_4_3`, `proposition_4_3_iff`, `proposition_4_3_printed_false` |
| Proposition 4.3, instance | Independent values and budgets, full support, binding budgets, any `N ≥ 2` | `bindingLaw`, `proposition_4_3_example` |
| p. 45 | With values `Z = min{X, W}` and no budgets both auctions give the revenue `R` of the second-price auction with budgets | `claim_4_2_e` |
| p. 45 | Budgets are "softer" in first-price auctions | Verbal argument; the conclusion is `proposition_4_3` |

## Problems (p. 58)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 4.1 | Two bidders, uniform values, `u(z) = √z`: `γ(x) = 2x/3` | `problem_4_1` |
| Problem 4.2 | More concave utility functions lead to higher equilibrium bids | `problem_4_2`, `problem_4_2_revenue`; no change for linear `φ`: `problem_4_2_linear` |

## 4.3 Asymmetries among bidders (p. 46)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 46 | Bidding one's value stays weakly dominant in a second-price auction with asymmetric bidders | `claim_4_3_a`, `proposition_2_1` (Chapter 2) |
| p. 46 | The first-price auction with asymmetric bidders has an equilibrium | Not here: general existence is the subject of Appendix G. Existence is proved for uniform distributions (`equation_4_27_equilibrium`) |
| p. 46 | No closed form of the strategies is available in general | Not formalised: not a mathematical statement |
| p. 46 | The second-price auction is efficient, the first-price auction is not | `proposition_4_5_second`, `proposition_4_5_first` |
| p. 46 | Neither auction has the higher revenue in general | `example_4_3`, `example_4_4` |

## 4.3.1 Asymmetric first-price auctions with two bidders (pp. 46-51)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 46 | Equilibrium with values distributed according to `F_1` on `[0, ω_1]` and `F_2` on `[0, ω_2]` | `IsAsymmetricEq`, `isAsymmetricEq_iff`, `IsFirstPriceEq`, `isFirstPriceEq_iff` |
| p. 46 | The strategies are increasing and have inverses (assumed in the book, derived here) | `firstPriceEq_strictMonoOn`, `firstPriceEq_continuousOn`, `firstPriceEq_image`, `firstPriceEq_exists_inverse` |
| p. 46 | `β_1(0) = β_2(0) = 0` | `firstPriceEq_zero`, `firstPriceEq_inverse_tendsto_zero` |
| (4.16), p. 46 | Common highest bid `b̄` | `equation_4_16` |
| p. 46 | Expected profit `H_j(b)(x_i - b)` | `firstPriceEq_profit`, `firstPriceEq_bidDist_eq` |
| (4.17), p. 46 | First-order condition `h_j(b)(φ_i(b) - b) = H_j(b)` | `equation_4_17` |
| (4.18), p. 47 | Differential equations for the inverse strategies | `equation_4_18` |
| p. 47 | A solution of (4.18) with the boundary conditions is an equilibrium | `equation_4_18_sufficient` |
| (4.19), p. 47 | `F_1` dominates `F_2` in terms of the reverse hazard rate | `StrictlyReverseHazardDominates` |
| p. 47 | (4.19) implies stochastic dominance | `equation_4_19_dominance` |
| p. 47 | Example `F_1 = F_2^θ`, `θ > 1` | `equation_4_19_power` |
| Proposition 4.4, p. 47 | `β_1(x) < β_2(x)` for `x ∈ (0, ω_2)`, both for `ω_1 > ω_2` and for `ω_1 = ω_2` | `proposition_4_4`, `proposition_4_4_inverse` |
| Proposition 4.4, p. 47 | The hypotheses can hold together: an explicit equilibrium with power distributions | `power_isEq`, `power_dominance`, `power_common_support` |
| p. 48 | `H_1` dominates `H_2` in terms of the reverse hazard rate, and stochastically | `claim_4_3_b`, `claim_4_3_b_dominance` |
| pp. 48-49 | Intuition: stronger competing bids and a higher value both raise the bid | `claim_4_3_c`, `claim_4_3_c_strict` |
| (4.20), p. 49 | First-order conditions for uniform distributions | `equation_4_20` |
| p. 49 | Sum of the two conditions | `equation_4_20_sum` |
| (4.21), p. 49 | `(φ_1(b) - b)(φ_2(b) - b) = b²` | `equation_4_21` |
| (4.22), p. 49 | `b̄ = ω_1 ω_2 / (ω_1 + ω_2)` | `equation_4_22` |
| (4.23), p. 50 | Separated equations | `equation_4_23` |
| (4.24), p. 50 | Change of variables `ξ_i`, its equation and solution | `equation_4_24` |
| (4.25), (4.26), p. 50 | `φ_i(b) = 2b / (1 + k_i b²)`, `k_i = 1/ω_i² - 1/ω_j²` | `equation_4_25`, `uniformK` |
| (4.27), p. 50 | The strategies, and that they are an equilibrium | `equation_4_27`, `equation_4_27_equilibrium`, `uniformBid_symmetric` |
| Footnote 2, p. 50 | This is the only equilibrium | `equation_4_27_unique` |
| Figure 4.2, p. 51 | `ω_1 = 4/3`, `ω_2 = 4/5` | `figure_4_2` |

## 4.3.2 Revenue comparison (pp. 51-53)

| Source | Claim | Lean |
| --- | --- | --- |
| Example 4.3, p. 51 | Price distribution in the second-price auction, increasing in `α` | `example_4_3_second_cdf`, `example_4_3_cdf_monotone` |
| Example 4.3, p. 52 | `b̄ = 1/2`, `k_1 = -4α`, `k_2 = 4α`, inverse strategies | `example_4_3_constants` |
| Example 4.3, p. 52 | Price distribution in the first-price auction, decreasing in `α` | `example_4_3_first_cdf`, `example_4_3_cdf_monotone` |
| Example 4.3, p. 52 | Expected prices as functions of `α` | `example_4_3_second_revenue`, `example_4_3_first_revenue`, `example_4_3_monotone` |
| Example 4.3, p. 52 | The first-price auction has the higher expected revenue for all `α ∈ (0, 1)`; equality for `α = 0` | `example_4_3` |
| p. 52 | The same for all `ω_1 ≠ ω_2` | `claim_4_3_d`, `claim_4_3_d_symmetric` |
| Example 4.4, pp. 52-53 | The distributions, with an atom at 0 | `IsExample44`, `exists_isExample44`, `example_4_4_atom` |
| Example 4.4, p. 53 | `β_1(x) = x - 1`, `β_2(x) = x/2` are an equilibrium | `example_4_4_equilibrium`, `example_4_4_printed_false` |
| Example 4.4, p. 53 | Price distributions `L^I` and `L^II` | `example_4_4_cdf` |
| Example 4.4, p. 53 | Expected revenues 0.632 and 0.662 | `example_4_4_first_revenue`, `example_4_4_second_revenue`, `example_4_4` |

## 4.3.3 Efficiency comparison (p. 53)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 53 | Different distributions imply different strategies | `firstPriceEq_F_eq`, `firstPriceEq_symmetric` |
| Proposition 4.5, p. 53 | The second-price auction is efficient | `proposition_4_5_second` |
| Proposition 4.5, p. 53 | The first-price auction is inefficient with positive probability | `proposition_4_5_first`, `proposition_4_5_iff` |

## 4.4 Resale and efficiency (pp. 54-58)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 54-55 | The game: announced bids, then an offer by the winner | `ResaleProfile`, `IsSellerOfferEq`, `IsSellerOfferPBE`, `IsSellerOfferPBE.isEq` |
| p. 55 | The variant with an offer by the loser | `IsBuyerOfferEq`, `IsBuyerOfferPBE`, `IsBuyerOfferPBE.isEq` |
| pp. 54-55 | If the bids reveal the values, resale at the rival's value makes the outcome efficient | `sellerRevealing`, `buyerRevealing`, `sellerRevealing_efficient`, `buyerRevealing_efficient` (in the symmetric equilibrium) |
| (4.28), p. 55 | The strategies agree at both ends of the support | `equation_4_28`, `equation_4_28_buyer` |
| (4.29), p. 55 | Expected net payment of a bidder who behaves as if his value were `z` | `equation_4_29`, `equation_4_29_buyer` |
| (4.30), p. 56 | Expected net payment in an efficient equilibrium | `equation_4_30`, `equation_4_30_buyer` |
| (4.31), p. 56 | Necessary condition for efficiency | `equation_4_31`, `equation_4_31_buyer` |
| Footnote 4, p. 56 | Reference to the general revenue equivalence principle | Chapter 5 |
| p. 57 | `b̄ = E[X_2]` and `b̄ = E[X_1]` | `claim_4_4_a`, `sellerEq_bid_eq`, `buyerEq_bid_eq` |
| p. 57 | No efficient equilibrium with pooling, offers by the winner | `sellerEq_bid_lt_of_pool`, `sellerEq_no_pool` |
| p. 57 | The same for offers by the loser | `buyerEq_lt_bid_of_pool`, `buyerEq_no_pool` |
| Proposition 4.6, p. 58 | With asymmetric bidders resale does not lead to efficiency | `proposition_4_6`, `proposition_4_6_buyer`, `proposition_4_6_pbe`, `proposition_4_6_buyer_pbe` |
| Proposition 4.6, p. 58 | An efficient equilibrium exists iff `F_1 = F_2` | `proposition_4_6_iff`, `proposition_4_6_buyer_iff` |

## Problems (p. 58)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 4.3 (a) | `β_1(x) = x - 1`, `β_2(x) = 2x/3` are an equilibrium | `exists_isProblem43`, `problem_4_3_a`, `problem_4_3_a_printed_false` |
| Problem 4.3 (b) | The first-price auction has the higher expected revenue | `problem_4_3_b_first`, `problem_4_3_b_second`, `problem_4_3_b` |
| Problem 4.4 | Equilibrium with the reserve price 1 | `exists_isProblem44`, `problem_4_4` |
| Problem 4.5 (a) | Mixed equilibrium with discrete values | `exists_isProblem45`, `problem_4_5_a`, `problem_4_5_a_tie` |
| Problem 4.5 (b) | The second-price auction has the higher expected revenue | `problem_4_5_b_first`, `problem_4_5_b_second`, `problem_4_5_b` |
