# Source map: Mechanism design (Chapter 5)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapter 5 (pp. 61-83). Lean names are relative to `Krishna.MechanismDesign`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Introduction and §5.1: Mechanisms (pp. 61-62)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 61 | the ways to sell an object | not formalised (verbal) |
| p. 61 | the setting: independent private values, distributed over `[0, ω_i]`, asymmetric buyers allowed | `Env`, `Env.IsProfile`, `Env.prior`, `Env.ofDists`; expectations over one value at a time: `Env.integral_update` |
| p. 61 | the set `Δ` of allocations | `saleAlloc` |
| §5.1, p. 61 | a selling mechanism `(B, π, μ)` | `Mechanism` |
| p. 62 | first- and second-price auctions are mechanisms, with the stated allocation and payment rules; ties | `ofFormat`, `claim_5_formats`, `ofFormat_interimPayoff` |
| p. 62 | equilibrium of a mechanism | `Mechanism.IsEquilibrium`; for auctions it is that of Chapter 2: `isEquilibrium_ofFormat_iff` |

## §5.1.1 The revelation principle (pp. 62-63)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 62 | direct mechanisms `(Q, M)`, truthful equilibrium | `DirectMechanism`, `DirectMechanism.IsIC` |
| Proposition 5.1, p. 62 | revelation principle | `Mechanism.proposition_5_1` |
| Figure 5.1, pp. 62-63 | `Q = π ∘ β`, `M = μ ∘ β` | `Mechanism.direct`, `Mechanism.direct_interimPayoff`, `Mechanism.direct_isIR_iff` |
| p. 63 | examples: the direct mechanisms of the first- and second-price auctions | `firstPrice_direct_isIC`, `secondPriceDirect`, `secondPriceDirect_dominant` |

## §5.1.2 Incentive compatibility (pp. 63-66)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.1), p. 63 | `q_i(z_i)` | `DirectMechanism.q`; as an integral over the others' values: `DirectMechanism.equation_5_1` |
| (5.2), p. 63 | `m_i(z_i)` | `DirectMechanism.m`; `DirectMechanism.equation_5_1` |
| (5.3), p. 63 | the expected payoff is `q_i(z_i) x_i - m_i(z_i)`; `q_i` and `m_i` depend on the report only | `DirectMechanism.equation_5_3` |
| (5.4), p. 63 | incentive compatibility; equilibrium payoff function `U_i` | `DirectMechanism.IsIC`, `DirectMechanism.payoff`, `DirectMechanism.equation_5_4` |
| p. 64 | `U_i` is a maximum of affine functions | `DirectMechanism.IsIC.isGreatest_payoff` |
| p. 64 | `U_i` is convex | `DirectMechanism.IsIC.convexOn_payoff` |
| (5.5), p. 64 | incentive compatibility means that `q_i(x_i)` is the slope of a supporting line | `DirectMechanism.equation_5_5` |
| p. 64 | `U_i` is absolutely continuous | `payoff_absolutelyContinuous`, `DirectMechanism.IsIC.payoff_lipschitz` |
| p. 64 | `U_i` is differentiable almost everywhere | `DirectMechanism.IsIC.differentiableAt_payoff` (except at countably many points) |
| Figure 5.2, p. 64 | supporting line and a kink of `U_i` | illustration; `DirectMechanism.equation_5_5` |
| (5.6), p. 65 | `U_i' = q_i` where `U_i` is differentiable | `DirectMechanism.equation_5_6` |
| p. 65 | `q_i` is nondecreasing | `DirectMechanism.IsIC.monotoneOn_q` |
| (5.7), p. 65 | `U_i(x_i) = U_i(0) + ∫ q_i` | `DirectMechanism.equation_5_7` |
| p. 65, Figure 5.3 | payoff equivalence | `DirectMechanism.payoff_equivalence` |
| p. 65 | incentive compatible iff `q_i` is nondecreasing | false as printed: `isIC_iff_monotone_printed_false`; corrected: `DirectMechanism.isIC_iff` |
| Proposition 5.2 and (5.8), p. 66 | revenue equivalence | `DirectMechanism.proposition_5_2`, `DirectMechanism.equation_5_8`; intervals `[α_i, ω_i]`: `DirectMechanism.equation_5_8_general` |
| p. 66 | with an increasing symmetric equilibrium the highest value gets the object, so the allocation rule is the same; Proposition 3.1 follows | `claim_5_same_allocation`, `claim_5_revenue_equivalence`; first- and second-price auctions: `claim_5_first_second` |
| p. 66 | with asymmetric buyers the first- and second-price auctions allocate differently | not formalised here: a result of Chapter 4 that the text recalls |

## §5.1.3 Individual rationality (p. 66)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 66 | individual rationality, `U_i(x_i) ≥ 0` | `DirectMechanism.IsIR` |
| p. 66 | equivalent to `U_i(0) ≥ 0` and to `m_i(0) ≤ 0` | `DirectMechanism.claim_5_ir_iff`, `DirectMechanism.claim_5_ir_iff_m` |

## §5.2 Optimal mechanisms, §5.2.1 Setup (pp. 67-68)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 67 | optimal mechanism | `IsOptimal`, `Admissible` |
| p. 67 | no loss of generality in direct mechanisms | `proposition_5_3_mechanisms` |
| p. 67 | expected revenue `∑ E[m_i(X_i)]` | `DirectMechanism.revenue`; as an integral over profiles: `DirectMechanism.revenue_eq_integral_sum` |
| p. 67 | interchange of the order of integration | `integral_primitive_law` |
| p. 67 | formula for `E[m_i(X_i)]` | `claim_5_expectedPayment` |
| (5.9), p. 68 | the seller's objective | `equation_5_9` |
| p. 68 | the constraints IC and IR | `DirectMechanism.isIC_iff`, `DirectMechanism.claim_5_ir_iff_m` |

## §5.2.2 Solution (pp. 68-71)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.10), p. 68 | virtual valuation | `virtualValue` |
| (5.11), p. 68 | `E[ψ_i(X_i)] = 0` | `equation_5_11`; fails without a finite mean: `equation_5_11_printed_false` |
| p. 68 | regular design problem | `Regular`; examples: `uniformDist_regular` |
| p. 68 | `ψ_i = x_i - 1/λ_i`; an increasing hazard rate is sufficient | `virtualValue_eq_hazardRate`, `regular_of_hazardRate` |
| (5.12), p. 68 | the objective in terms of `ψ_i` | `equation_5_12` |
| (5.13), pp. 68-69 | weight on the maximal nonnegative `ψ_i` maximises the sum at every point | `equation_5_13_le`, `IsOptimalAllocation.sum_eq` |
| (5.14), p. 69 | the allocation rule | `IsOptimalAllocation` |
| (5.15), p. 69 | the payment rule | `envelopeMechanism` |
| p. 69 | `Q_i` and `q_i` are nondecreasing | `IsOptimalAllocation.isMonotoneRule` |
| p. 69 | `M_i(0, x_{-i}) = 0`, `m_i(0) = 0` | `envelopeMechanism_m_zero` |
| p. 69 | (5.14) and (5.15) are incentive compatible and individually rational | `envelopeMechanism_isIC`, `envelopeMechanism_isIR`, `envelopeMechanism_admissible`; ex post: `envelopeMechanism_exPost` |
| p. 69 | (5.14) and (5.15) are optimal | `isOptimal_of_allocation`; bound for every mechanism: `revenue_le`; all optimal mechanisms: `isOptimal_iff` |
| (5.16), p. 69 | the maximal expected revenue | `maxVirtual`, `revenue_eq_of_allocation` |
| p. 69 | the smallest winning value `y_i(x_{-i})` | `threshold`, `winSet` |
| p. 69 | (5.14) in terms of `y_i` | `equation_5_14_threshold` |
| p. 69 | the integral of `Q_i` | `claim_5_integral` |
| p. 70 | only the winner pays, and he pays `y_i(x_{-i})` | `claim_5_payment` |
| Figure 5.4, p. 70 | reserve prices `r_i* = ψ_i⁻¹(0)` | `reservePrice`, `reservePrice_spec`, `reservePrice_unique`, `virtualValue_nonneg_iff` |
| Proposition 5.3, p. 70 | the optimal mechanism | `proposition_5_3`, `proposition_5_3_mechanisms`, `proposition_5_3_exists`; the display as printed is incomplete: `proposition_5_3_printed_false` |
| p. 70 | symmetric case: `y_i(x_{-i}) = max {ψ⁻¹(0), max x_j}` | `claim_5_symmetric_threshold` |
| Proposition 5.4, p. 71 | second-price auction with the reserve price `ψ⁻¹(0)` | `proposition_5_4`, `proposition_5_4_auction` |
| p. 71 | `ψ⁻¹(0)` is the reserve price of (2.12) | `equation_2_12_iff`, `optimalReserve_iff_reservePrice` |

## §5.2.3 Discussion and interpretation (pp. 71-74)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 71 | first inefficiency: the seller keeps the object with positive probability | `claim_5_retention`; `always_sell_not_optimal` |
| p. 71 | second inefficiency: the highest value need not win | `claim_5_misallocation` |
| p. 71, Figure 5.5 | virtual valuation as marginal revenue | `claim_5_marginal_revenue` |
| pp. 71-72 | the monopoly price solves `ψ(r*) = 0` | `reservePrice_spec`, `equation_5_17` |
| p. 72 | no sale iff no value exceeds its reserve price | `claim_5_no_sale` |
| p. 72 | the winner pays the smallest value with which he would still win | `claim_5_payment` |
| p. 72 | with ordered hazard rates `F_1` dominates `F_2` and `ψ_1 ≤ ψ_2` | `claim_5_disadvantaged` |
| p. 72 | the disadvantaged buyer wins more often than by actual values | `claim_5_discrimination` |
| p. 72 | buyers with positive values have a positive surplus | false as printed: `positive_surplus_printed_false`; corrected: `claim_5_surplus` |
| pp. 72-73 | informational rent | `claim_5_informational_rent` |

## Auctions versus negotiations (pp. 73-74)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 73 | with one buyer a take-it-or-leave-it offer of `r*` is optimal | `offerMechanism`, `offerMechanism_dominant`, `offerMechanism_revenue`, `equation_5_17` |
| (5.17), p. 73 | its expected revenue, a bound for any negotiation | `equation_5_17` |
| (5.18), p. 73 | second-price auction with two buyers, no reserve price | `equation_5_18_two`; any number of buyers: `equation_5_18` |
| p. 73 | on the event `X₁ ≥ r*` | `claim_5_conditional_accept` |
| pp. 73-74 | on the event `X₁ < r*` | `claim_5_conditional_reject`, `max_lt_integral_max` |
| p. 74 | (5.18) exceeds (5.17) | `claim_5_auction_vs_negotiation` |

## §5.2.4 Auctions versus mechanisms (p. 74)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 74 | the optimal mechanism is neither universal nor anonymous; Wilson doctrine | not formalised (verbal); buyers with different distributions are treated differently: `claim_5_misallocation`, `claim_5_discrimination` |

## §5.3 Efficient mechanisms (p. 75)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 75 | values in intervals `[α_i, ω_i]`, possibly negative | `Env` |
| (5.19), p. 75 | efficient allocation rule | `IsEfficientRule` |
| p. 75 | without ties the object goes to the highest value | `claim_5_efficient_unique`, `winProb_isEfficientRule` |
| (5.20), p. 75 | social welfare `W` | `welfare` |
| (5.21), p. 75 | `W_{-i}` | `welfareOthers`, `welfare_eq_add` |

## §5.3.1 The VCG mechanism (pp. 75-76)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.22), p. 75 | the VCG payments | `vcg`, `equation_5_22` |
| p. 76 | in the auction context the VCG mechanism is the second-price auction | `claim_5_vcg_secondPrice`, `claim_5_vcg_secondPriceDirect` |
| p. 76 | `M_i^V(x) = W_{-i}(0, x_{-i}) - W_{-i}(x)` | `claim_5_vcg_others` |
| p. 76 | the payment is positive iff `x_i ≥ max x_j` | false as printed: `vcg_positive_printed_false`; corrected: `claim_5_vcg_secondPrice` |
| p. 76 | payoff from the report `z_i` | `vcgAt_payoff_report` |
| p. 76 | truth-telling is weakly dominant; payoff `W(x) - W(α_i, x_{-i})` | `vcgAt_dominant` |
| p. 76 | incentive compatible | `vcgAt_isIC` |
| p. 76 | `U_i^V(x_i) = E[W(x_i, X_{-i}) - W(α_i, X_{-i})]` | `vcgAt_payoff` |
| p. 76 | `U_i^V` is convex and increasing, `U_i^V(α_i) = 0` | `vcg_convex_monotone` |
| p. 76 | individually rational | `claim_5_vcg` |
| Proposition 5.5, p. 76 | the VCG mechanism maximises the expected payment of each agent | `proposition_5_5`, `proposition_5_5_exAnte` |

## §5.3.2 Budget balance (pp. 77-79)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 77 | a mechanism that balances the budget | `IsBalancedMechanism` |
| (5.23), p. 77 | the AGV mechanism | `agv` |
| p. 77 | it balances the budget | `agv_balanced` |
| p. 77 | payoff from the report `z_i` | `agv_interimPayoff` |
| p. 77 | it is incentive compatible | `agv_isIC` |
| p. 77 | it may not be individually rational | `claim_5_agv_not_ir` |
| Proposition 5.6, p. 77 | balanced budget iff the VCG mechanism has an expected surplus | `proposition_5_6`; general base types: `proposition_5_6_general` |
| p. 78 | `U_i^A` and `U_i^V` are `E[W(x_i, X_{-i})]` minus a constant | `agv_isIC`, `vcgAt_payoff`, `efficient_payoff_eq` |
| (5.24), pp. 78-79 | `∑ c_i^V ≥ ∑ c_i^A` and the constants `d_i` | `efficient_revenue`; the construction is in the proof of `proposition_5_6_general` |
| not in the text | for the sale of an object the budget can be balanced | `claim_5_auction_balanced` |

## §5.3.3 An application to bilateral trade (pp. 79-80)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 79 | the setting | `TradeEnv`; as an environment of §5.3 with the value `-C` for the seller: `TradeEnv.toEnv` |
| p. 79 | mechanisms, efficiency | `TradeMechanism`, `TradeMechanism.IsEfficient`, `TradeMechanism.IsIC`, `TradeMechanism.IsIR`, `TradeMechanism.IsBalanced` |
| Proposition 5.7, p. 79 | no efficient, incentive compatible, individually rational and balanced mechanism | `proposition_5_7`; false for `v̄ = c̲`: `proposition_5_7_printed_false` |
| p. 79 | the VCG mechanism for trade | `tradeVCG`; it is (5.22): `tradeVCG_eq_vcg` |
| p. 80 | truth-telling is weakly dominant | `tradeVCG_dominant` |
| p. 80 | it is efficient and individually rational | `tradeVCG_properties` |
| p. 80 | zero payoff for `v̲` and `c̄`, positive payoffs for all others | false as printed: `buyer_payoff_printed_false`; corrected: `claim_5_trade_payoffs` |
| p. 80 | when there is trade it runs a deficit | corrected: `claim_5_trade_deficit` |
| p. 80 | the deficit is `V - C` | false as printed: `trade_deficit_printed_false`; corrected: `claim_5_trade_deficit` |
| p. 80 | the constants `K ≤ 0` and `L ≥ 0`; every other mechanism has at least the deficit of the VCG mechanism | `claim_5_trade_other` |
| p. 80 | every such mechanism runs a deficit | `trade_deficit` |

## Problems (pp. 80-82)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 5.1, p. 80 | no mechanism extracts the whole surplus | `problem_5_1` |
| Problem 5.2, p. 80 | the two uniform distributions | `dist52` |
| Problem 5.2.a, p. 81 | revenue of the second-price auction with a reserve price `r` | `problem_5_2_revenue` |
| Problem 5.2.a, p. 81 | the optimal `r` and the expected revenue | `problem_5_2_a` |
| Problem 5.2.b, p. 81 | the optimal auction | `optimalAuction52`, `problem_5_2_b` |
| Problem 5.3.a, p. 81 | symmetric equilibrium `x/3` | `partnershipAuction`, `problem_5_3_a` |
| Problem 5.3.b, p. 81 | efficient and individually rational | `problem_5_3_b_efficient`, `problem_5_3_b_ir`; not ex post: `problem_5_3_b_exPost` |
| Problem 5.3.c, p. 81 | VCG payments | `problem_5_3_c`, `problem_5_3_c_not_ir`; with the shares as the outside option: `problem_5_3_c_shares` |
| Problem 5.4.a, p. 81 | first-price auction of the license: strategies and revenue | `problem_5_4_a`, `problem_5_4_a_unique` |
| Problem 5.4.b, p. 81 | VCG payments; the expected payments are those of the first-price auction | `problem_5_4_b`, `problem_5_4_b_payoff` |
| Problem 5.4.c, p. 81 | the AGV mechanism; it is individually rational, so a balanced mechanism exists | `problem_5_4_c` |
| Problem 5.5.a, b, p. 82 | optimal prices `5/8` and `1/2`, expected revenue `25/64` | `sequentialOffers`, `sequentialOffers_isEquilibrium`, `sequentialOffers_dominant`, `problem_5_5_revenue`, `problem_5_5_ab` |
| Problem 5.5.c, p. 82 | comparison with a standard auction; revenue equivalence does not apply | `problem_5_5_c`, `standard_auction_uniform` |

## Chapter notes (pp. 82-83)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 82 | origins of the results | not formalised (historical) |
| p. 82 | Bulow and Klemperer (1996): an auction with one more bidder beats optimal negotiation after an auction | not formalised: a result of another paper that is only quoted. The case of one buyer, which the chapter proves, is `claim_5_auction_vs_negotiation` |
| p. 83 | definition of absolute continuity | Mathlib's `AbsolutelyContinuousOnInterval` |
| p. 83 | a convex function is absolutely continuous | false as printed: `convex_absolutelyContinuous_printed_false`; what the chapter needs: `payoff_absolutelyContinuous` |
