# Source map

Jean Tirole, *The Theory of Industrial Organization*, Chapter 1, "Monopoly", pp. 65-94 (with the
Review Exercises tagged `[1]`, pp. 461-462). Printed pages; Lean names relative to
`TIO.Monopoly`. Covered: monopoly pricing (inverse elasticity rule, comparative statics in
marginal cost, dead-weight loss, commodity taxation, second-order conditions), the multiproduct
monopolist (dependent demands, dependent costs, goodwill, peak-load pricing, learning by doing
in discrete and continuous time), rent seeking, recycling (Alcoa), leasing versus selling, the
two-period Coase problem, commitment devices, planned obsolescence, the infinite-horizon linear
equilibrium (Sobel-Takahashi) and the commitment solution, and the Appendix's heuristic proof of
the Coase conjecture (made rigorous in its printed no-gap setting for profits from real time
`ε` on, shown insufficient for the first price in the no-gap case, and proved in full in the
gap case), Exercise 1.7's marginal condition derived from optimality, no haggling for general
distributions, and two-period non-anonymous leasing (footnote 38). All pages were read from the scan images; none of
pp. 65-94 is missing. Items marked **listed only** are verbal, graphical or bibliographic;
**OPEN** items are stated with what is missing; departures are in
[corrections](corrections.md).

## 1.1.1 The single-product monopolist (pp. 66-69)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 65; Introduction to the chapter | Overview | listed only |
| §1.1.1.1, p. 66 | Monopolist's problem `max_p pD(p) − C(D(p))` | `priceProfit`, `IsMonopolyPrice`, `hasDerivAt_priceProfit` |
| p. 66 | First-order condition `pᵐ − C' = −D/D'` | `eq_1_1_foc` |
| (1.1), p. 66 | Inverse elasticity rule `(pᵐ − C')/pᵐ = 1/ε` | `eq_1_1`, `elasticity` |
| p. 66 | `MR(qᵐ) = C'(qᵐ)` | `claim_1_1_1_1_a` (bridge to MWG `eq_12_B_4`) |
| p. 66 | Constant elasticity `q = kp^{-ε}`: Lerner index constant | `elasticity_constElast`, `hasDerivAt_constElast`, `claim_1_1_1_1_b` |
| p. 66 | Elasticity 2, constant unit cost: price twice unit cost | `claim_1_1_1_1_c` |
| p. 66 | Monopoly operates where elasticity exceeds 1 | `claim_1_1_1_1_d` (correction 7) |
| p. 66 | Elasticity below 1: revenue increasing in price | `claim_1_1_1_1_e` |
| (1.2)-(1.3), pp. 66-67 | Revealed preference between two cost functions | `eq_1_2_and_1_3` |
| (1.4), p. 67 | Sum of (1.2) and (1.3) | `eq_1_4` |
| (1.5), p. 67 | Integral form | `eq_1_5` (correction 1) |
| p. 67 | `q₁ᵐ ≥ q₂ᵐ`: monopoly price nondecreasing in marginal cost | `costDiff_strictMonoOn`, `claim_1_1_1_1_f`, `claim_1_1_1_1_g` |
| fn 1-2, p. 66 | "See the introduction" | listed only |
| fn 3, p. 67 | Comparison of the price correspondences | `footnote_1_3` |
| §1.1.1.2, p. 67 | Total surplus = consumer surplus + profit | `grossUtility`, `totalSurplus`, `consumerSurplus`, `claim_1_1_1_2_a` |
| p. 67; Figure 1.1 | Dead-weight loss is the triangle `EFG`, `∫(P − C') > 0` | `claim_1_1_1_2_b`; figure listed only |
| p. 67 | Welfare loss not monotone in the elasticity | `exercise_1_1_iii_nonmonotone` |
| fn 4, p. 67; Remark and fn 5, p. 68 | Income distribution; empirical estimates (Harberger, Cowling-Mueller) | listed only |
| §1.1.1.3, p. 68 | Profit under a unit tax; first-order condition, both forms | `taxedProfit`, `claim_1_1_1_3_a` |
| p. 68 | Restoring the optimum: `t = D(pᶜ)/D'(pᶜ) < 0`, `t/pᶜ = −1/ε` | necessity `claim_1_1_1_3_b`, `claim_1_1_1_3_b_instance`; sufficiency under the second-order condition `concave_max_of_hasDerivAt_zero`, `strictConcave_max_of_hasDerivAt_zero`, `taxedProfit_deriv_zero`, `claim_1_1_1_3_b_suff`, characterisation `claim_1_1_1_3_b_iff`, uniqueness `claim_1_1_1_3_b_unique`, instance `claim_1_1_1_3_b_suff_instance` (correction 14) |
| p. 69; fn 6 | Envelope: `dΠ/dt = (p − C')D' = −D` | `footnote_1_6` |
| p. 69; fn 7-8 | Implementation, regulation | listed only |
| §1.1.1.4, p. 69 | `R''(p) = 2D'(p) + pD''(p)` | `claim_1_1_1_4_a` |
| p. 69 | Concave demand: `R'' < 0` | `claim_1_1_1_4_b` |
| fn 9, p. 69 | Discontinuous reaction to taxes (Guesnerie-Laffont) | listed only |
| Exercise 1.1 (i), p. 67 | `Wᶜ = c^{1-ε}/(ε − 1)` by marginal-cost pricing | `ceCS`, `ceWelfare`, `ceCS_eq`, `one_add_mul_sub_le_rpow_of_neg`, `exercise_1_1_i` |
| Exercise 1.1 (ii) | Monopoly price `cε/(ε − 1)`; `WL = Wᶜ[1 − K(ε)] > 0` | `cePm`, `cePm_isMonopolyPrice`, `ceK`, `ceWL`, `ceK_lt_one`, `exercise_1_1_ii` |
| Exercise 1.1 (iii) | `WL/Wᶜ` increasing in `ε` | `ceLogK`, `ceK_eq_exp`, `log_ratio_gt`, `hasDerivAt_ceLogK`, `exercise_1_1_iii_ratio` |
| Exercise 1.1 (iii) | `WL` nonmonotonic in `ε` | `exercise_1_1_iii_nonmonotone` (correction 2) |
| Exercise 1.1 (iii) | `Πᵐ/Wᶜ = ε^{-ε}/(ε − 1)^{-ε}` increasing | `ceProfit`, `exercise_1_1_iii_profit` |
| Exercise 1.1 (iii) | "Discuss the result" | listed only |
| Exercise 1.2, p. 67 | Unit demands: no welfare loss | `unitDemand`, `unitWelfare`, `exercise_1_2` |
| Exercise 1.3 (i), p. 68 | `dpᵐ/dc̃` for `q^{-1/ε}`, `α − βq^δ`, `a − b ln q` | `quantityProfit`, `exercise_1_3_i_a`, `exercise_1_3_i_b`, `exercise_1_3_i_c` |
| Exercise 1.3 (ii); Answers p. 88 | Sumner's method: discussion; `p = (c + t)/(1 − 1/ε(q))` | discussion listed only; the formula is (1.1) (`eq_1_1`) |
| Exercise 1.4, p. 69 | Constant elasticity, convex cost: profit quasi-concave if `ε > 1` | `exercise_1_4` |
| Answers to 1.4, p. 89 | `ε < 1`: profit unbounded, no optimum | `answer_1_4` |

## 1.1.2 The multiproduct monopolist (pp. 69-72)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 70 | Multiproduct profit; independent demands and separable costs decompose | `multiProfit`, `hasDerivAt_revenue_update`; decomposition is (1.1) per good |
| (1.6), p. 70 | First-order conditions | `eq_1_6` |
| fn 10, p. 70 | Ramsey pricing history | listed only |
| §1.1.2.1, p. 70 | Separable costs: Lerner formula with cross elasticities | `eq_1_6_separable`, `crossElasticity`, `claim_1_1_2_1_a`, `lerner_sub_inverse_elasticity` |
| p. 70 | Substitutes: Lerner index exceeds `1/εᵢᵢ` | `claim_1_1_2_1_b`, `claim_1_1_2_1_b_instance` (correction 3) |
| p. 70 | Complements: `1/εᵢᵢ` exceeds Lerner index; possible pricing below cost (chapter 3) | `claim_1_1_2_1_c` (correction 3); below-cost pricing deferred by Tirole to chapter 3, listed only |
| Exercise 1.5, p. 71 | Perfect complements: single composite market | `exercise_1_5` |
| p. 71 (goodwill application) | Second-period Lerner index = inverse elasticity | `goodwillProfit`, `claim_1_1_2_1_d` |
| p. 71 | First-period price below the static monopoly price | `claim_1_1_2_1_e` (correction 8) |
| fn 11, p. 71 | Reduced-form goodwill; commitment to `p₂` | listed only |
| §1.1.2.2, p. 71 | Independent demands, dependent costs | introduction listed only |
| Exercise 1.6 (i), p. 71 | Small off-peak demand: `MR₁ = c`, `MR₂ = c + γ` | `peakProfit`, `exercise_1_6_i`, `exercise_1_6_i_mr`, `exercise_1_6_i_lambda` |
| Exercise 1.6 (ii) | Binding capacity; constant elasticity solution | `concave_le_tangent`, `peakQProfit`, `exercise_1_6_ii`, `exercise_1_6_ii_instance`, `exercise_1_6_ii_ce` (correction 9) |
| fn 12, p. 71 | Boiteux | listed only |
| p. 72 (learning by doing) | Second period: MR = MC | `lbdProfit`, `claim_1_1_2_2_a` |
| p. 72 | First period: MR below MC | `claim_1_1_2_2_b` |
| p. 72 | First-period price below the myopic price | `claim_1_1_2_2_c` (correction 8) |
| fn 13-15, p. 72 | Arrow; dynamic increasing returns; competitive equilibrium may fail to exist; source | listed only (the nonexistence remark of fn 14 is cited, not argued) |
| Exercise 1.7 (i), p. 72 | `MR = A(t)` | `futureCost`, `learning_U_bounds`, `integrableOn_discount`, `integrableOn_U_discount`, `learning_ibp`, `exercise_1_7_i`; derived from optimality by a direct variational argument: `experience`, `learningObjective`, `costPrimitive`, `discountedTail`, `experience_hasDerivAt`, `experience_continuous`, `experience_ge`, `experience_zero`, `experience_add`, `primitive_abs_le`, `expw_integrable`, `exp_neg_hasDerivAt`, `exp_neg_tendsto`, `costPrimitive_hasDerivAt`, `costPrimitive_continuous`, `costPrimitive_sub_le`, `learning_revenue_deriv`, `learning_cost_deriv`, `learning_integrand_integrable`, `learning_cost_ibp`, `learning_objective_split`, `learning_tail_integrable`, `learning_tail_hasDerivAt`, `learning_tail_ibp`, `futureCost_eq_tail`, `learning_gateaux`, `exercise_1_7_i_necessity`, `exercise_1_7_i_derivation`, `exercise_1_7_i_necessity_instance` (correction 15) |
| Exercise 1.7 (ii) | Output increases over time | `futureCost_strictAnti`, `exercise_1_7_ii`, `exercise_1_7_ii_instance` (correction 10) |

## 1.1.3-1.1.5, 1.2-1.4 (pp. 72-78)

| Source | Claim | Lean |
| --- | --- | --- |
| §1.1.3, pp. 72-73 | Durable good creates its own competition | verbal, listed only |
| p. 73 | Seven consumers: once-and-for-all price 4, profit 16 | `sevenCount`, `sevenCountNat`, `sevenCount_eq_ceil`, `sevenCountNat_bound`, `claim_1_1_3_a` |
| p. 73 | Last period: residual `{1, 2, 3}`, price 2 | `claim_1_1_3_b` |
| p. 73; fn 17 | Acceptance of 4 iff `v ≥ (4 − 2δ)/(1 − δ)`; such `v` exist iff `δ ≤ 3/5`; valuation 4 waits | `footnote_1_17`, `claim_1_1_3_c` (correction 11) |
| fn 16, p. 73 | Last period of sales | listed only |
| pp. 73-74 | No haggling under commitment; Coase conjecture | Exercise 1.9 (`exercise_1_9_iii`), Appendix (`coase_conjecture`) |
| §1.1.4, p. 74; fn 18 | Learning the demand curve (Aghion-Bolton-Jullien, Lazear, Rothschild, McLennan) | listed only (cited results) |
| §1.1.5, pp. 74-75; fn 19-20 | Inventories (Blinder, Reagan) | listed only (cited results) |
| §1.2, pp. 75-76; fn 21 | Cost distortions, X-inefficiency, yardstick competition | listed only |
| §1.3, p. 76 | Fall in consumer surplus exceeds rise in profit by the dead-weight loss | `claim_1_3_a` |
| §1.3, p. 76 | Rent = profit trapezoid; Posner's dead-weight loss `CEGFAC` | via `claim_1_1_1_2_a`-`claim_1_3_a`; figure listed only |
| p. 77 | Ten firms spending 1 for a 10% chance of 10: dissipation | `claim_1_3_b`, `claim_1_3_c` |
| p. 77 | Franchise bidding: symmetric bidders bid the rent; asymmetric keep surplus | `claim_1_3_d` |
| p. 77; fn 22-26 | Rent-seeking discussion, union example | listed only |
| §1.4, p. 78; fn 27-29 | Concluding remarks | listed only |

## 1.5 Supplementary section: durable goods (pp. 79-87)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 79; fn 30-31 | Alcoa | listed only |
| §1.5.1, p. 79 | `x(p)` increasing | `claim_1_5_1_a` |
| p. 79, Remark | Recycling profits and expectations | listed only |
| p. 80 | Profit stream `πₜ = [P(qₜ) − c](qₜ − xₜqₜ₋₁)` | `recyclingProfit`, `recyclingTerm`, `recyclingValue`, `IsOptimalRecyclingPath`, `recycling_deviation`, `recycling_one_date`, `stationaryPath`, `isOptimalRecyclingPath_instance` |
| (1.7), p. 80 | Stationary first-order condition (exercise for the reader) | `eq_1_7` |
| p. 80 | `p > c` | `claim_1_5_1_b` |
| p. 80 | Lerner index below `1/ε` | `claim_1_5_1_c` |
| p. 80 | "Close to competitive only if `x` close to 1"; three bullets; fn 32 | informal, listed only |
| §1.5.2, pp. 80-81; fn 33-34 | Introduction; leasing feasibility | listed only |
| §1.5.2.1, p. 81 | Leasing: `p₁ = p₂ = 1/2`, `Πˡ = (1 + δ)/4` | `leaseProfit`, `claim_1_5_2_1_a` |
| p. 81 | Selling, period 2: `q₂ = (1 − q₁)/2`, profit `(1 − q₁)²/4` | `claim_1_5_2_1_b` |
| pp. 81-82 | `p₁ = (1 − q₁)(1 + δ/2)`; demand below the commitment demand; `p₁ > p₂` | `claim_1_5_2_1_c` |
| p. 82 | `q₁ = 2/(4 + δ)`, `p₁ = (2 + δ)²/(2(4 + δ)) < (1 + δ)/2`, `Πˢ < Πˡ` | `sellProfit`, `claim_1_5_2_1_d` |
| fn 35, p. 82 | Entry deterrence (Bucovetsky-Chilton, Bulow) | listed only (cited) |
| §1.5.2.2, p. 82 | Residual demand `1/2 − p`, price `1/4` | `claim_1_5_2_2_a` |
| p. 82 | Consumer `1/2 + ε` waits | `claim_1_5_2_2_b` (correction 11) |
| pp. 82-83 | Coase conjecture (Bulow, Stokey, Gul-Sonnenschein-Wilson) | `coase_conjecture` (gap case); no gap: not implied by the appendix's assumptions (`claim_1_app_nogap_counterexample`, correction 17); GSW's no-gap theorem (with off-path buyer optimality) **OPEN** (cited) |
| fn 36, p. 83 | Gap and no-gap cases; Ausubel-Deneckere | gap case proved (`coase_conjecture`); no gap: `claim_1_app_prices_vanish`, counterexample `claim_1_app_nogap_counterexample`; GSW's no-gap theorem and Ausubel-Deneckere cited, **OPEN** |
| Exercise 1.8 (i), p. 83 | Payoff under linear rules | `exercise_1_8_i` |
| Exercise 1.8 (ii) | `1 − 2λμ + δλ²μ² = 0` | `coaseStep`, `exercise_1_8_ii_suff`, `exercise_1_8_ii_nec` |
| Exercise 1.8 (iii) | `λ − 1 = δλ(1 − μ)` | `exercise_1_8_iii` |
| Exercise 1.8 (iv) | Solution and limit | `exercise_1_8_iv`, `exercise_1_8_iv_limit` (correction 4) |
| fn 37, p. 83 | Sobel-Takahashi | listed only |
| §1.5.2.3, p. 83 | Leasing escapes the Coase problem | `claim_1_5_2_1_a`; discussion listed only |
| p. 84; fn 38 | Non-anonymous leasing `Πˡ < Πˢ` | two periods, §1.5.2.1's model: `naLesseeValue`, `naLesseeRent`, `naFirstRent`, `naLeaseProfit`, `naLeaseSurplus`, `naWaitSurplus`, `naLease_lessee_opt`, `naLease_newcomer_opt`, `naLease_cutoff`, `naLeaseProfit_eq_sell`, `footnote_1_38` (`Πˡ = Πˢ` in two periods, correction 18); the strict inequality (longer horizons) and fn 38's "another result" (two valuations, long relationships) **OPEN** (cited, Hart and Tirole 1987: needs a T-period ratchet-effect model with mixed strategies) |
| p. 84; fn 39 | Long-term leases renegotiated by mutual consent reproduce the sale outcome (Hart-Tirole; Dewatripont) | **OPEN** (cited; Tirole gives no model of renegotiable long-term contracts to formalise) |
| p. 84 | Commitment to `p₁ = (1 + δ)/2`, `p₂ ≥ 1/2` gives `Πˡ` | `buyFirst`, `claim_1_5_2_3_a` |
| p. 84 | Commitment does at least as well | `claim_1_5_2_3_b` (instance; the general principle is verbal) |
| p. 84, Remark | Per-period price constant | `claim_1_5_2_1_a`, `exercise_1_9_iii` |
| Exercise 1.9 (i), p. 85 | Nonincreasing prices suffice | `exercise_1_9_i` |
| Exercise 1.9 (ii) | Objective and first-order conditions | `commitCutoff`, `commitPartial`, `exercise_1_9_ii`, `exercise_1_9_ii_first` |
| Exercise 1.9 (iii) | Optimal: constant `pᵐ = 1/(2(1 − δ))`; uniqueness | `commitPartial_eq`, `exercise_1_9_iii`, `exercise_1_9_ii_unique` (correction 12) |
| Answers to 1.9, p. 90 | No haggling for any distribution; Stokey 1979 | `commitPartialD`, `commitPartialD_eq`, `exercise_1_9_no_haggling`, `exercise_1_9_no_haggling_instance` (any bounded demand with a static monopoly price; correction 16); the mechanism-design proof listed only (Tirole does not give it) |
| p. 85; fn 40-41 | Escrow, reputation, destroying the factory, increasing costs (Kahn) | listed only |
| p. 85 | Money-back guarantee: effective payment `pᵐ + δp₂` | `claim_1_5_2_3_c` |
| p. 85 | Incentive to charge `p₂ = pᵐ` | `claim_1_5_2_3_d` |
| pp. 85-86; fn 42-44 | Price protection, fixed costs | listed only |
| p. 86; fn 45 | Quality signalling by delay; buyer surplus `≤ −1` | `footnote_1_45`; Vincent and Evans cited, listed only |
| p. 86; fn 46 | New customers, price cycles (Conlisk-Gerstner-Sobel); depreciation | listed only (cited) |
| §1.5.2.4, pp. 86-87; fn 47 | Planned obsolescence: commitment gives cost-minimising durability | `exercise_1_10_i` |
| Exercise 1.10 (i), p. 87 | `c₁'(x) = δc₂` | `obsCommitProfit`, `exercise_1_10_i` |
| Exercise 1.10 (ii) | `c₁'(x) = δ(c₂ + p₂'xq₁) < δc₂` | `exercise_1_10_envelope`, `exercise_1_10_ii`, `exercise_1_10_ii_lower` |
| Exercise 1.10 (ii) | "Interpret" | listed only |
| p. 87 | Investment bias (Bulow) | listed only |

## Appendix: a heuristic proof of the Coase conjecture (pp. 91-92)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 91 | Truncated posteriors, stationary buyer strategy `β(p) > p`, `V` nondecreasing | `IsCoaseEquilibrium` (correction 5) |
| (A1), p. 91 | Two consecutive periods with small sales | `sum_sub_two`, `eq_A1` |
| (A2) | Seller prefers `pₜ, pₜ₊₁` to `pₜ₊₁` at once | `eq_A2` |
| (A3) | Rearrangement | `eq_A2_iff_A3` |
| (A4)-(A6) | Indifference of `bₜ₊₁` | `IsCoaseEquilibrium.indiff`, `eq_A5`, `eq_A6` |
| (A7)-(A8) | Substitution and rearrangement | `eq_A7`, `eq_A7_iff_A8` |
| (A9), p. 92 | `(bₜ₊₁ − pₜ₊₁)(Fₜ − Fₜ₊₂) ≥ δV(bₜ₊₂)` | `eq_A9` |
| p. 92 | Profits from real time `ε` on are arbitrarily small | `claim_1_app_a`, `discount_bounds`, `claim_1_app_b` |
| p. 92 | Prices tend to marginal cost (the "routine" end of the proof) | gap case: `IsGapCase`, `gap_W_ge`, `coase_price_anti`, `coase_price_iter`, `gap_price_bound`, `claim_1_app_d`, `coase_conjecture`, `claim_1_app_c`; no gap: prices vanish along each equilibrium `claim_1_app_prices_vanish`; the first price need not tend to 0 under the appendix's assumptions: `ngF`, `ngBeta`, `ngPrice`, `ngCut`, `ngW`, `ngF_low`, `ngF_mid`, `ngF_high`, `ngF_le_half`, `ngPrice_of_lt`, `ngPrice_of_ge`, `coaseEq_nogap_slow`, `claim_1_app_nogap_counterexample` (corrections 5, 17); GSW's no-gap theorem **OPEN**; no-gap linear instance `claim_1_app_e` |
| Instances | Equilibria satisfying the hypotheses | `clamp01` (and `clamp01_*` lemmas), `coaseEq_linear`, `gapBeta`, `coaseEq_gap`, `coaseEq_gap_price` |
| fn 48, p. 92 | Pure strategies assumed; GSW | listed only (cited) |
| References, pp. 92-94 | Bibliography | listed only |

## Review Exercises tagged [1] (pp. 461-462)

Tags checked on the page images: Exercises 3, 4 and 5 carry `[1]`; Exercise 6 carries
`[1, 2, 3]`. No other exercise has `1` as its first tag.

| Source | Claim | Lean |
| --- | --- | --- |
| Review Exercise 3 (i), p. 461 | Elasticity increasing in `b` | `review_exercise_3_i` |
| Review Exercise 3 (ii) | Welfare loss and relative welfare loss | `linWelfare`, `linCS_eq`, `review_exercise_3_ii` |
| Review Exercise 4 (i), pp. 461-462 | `∂²D/∂p∂d ≥ 0` sufficient for `pᵐ` nondecreasing in `d` (concave case, then general) | `review_exercise_4_i`, `review_exercise_4_i_instance` (correction 13) |
| Review Exercise 4 (ii) | Discussion; counterexample with `pᵐ` independent of `d` | `review_exercise_4_ii`; discussion listed only |
| Review Exercise 5, p. 462 | Optimal pricing, Lerner indices, output growth | `reviewFiveProfit`, `review_exercise_5` (correction 6) |
| Review Exercise 6, p. 462 | Sales: discussion of explanations | listed only (discussion question) |
