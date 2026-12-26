# Source map: Moral hazard: the basic trade-offs (Chapter 4)

Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001, Chapter 4 (pp. 147-182). Lean names are relative to `Incentives.MoralHazard`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 4.1 Introduction (pp. 147-150)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 147-150 | Informal preview of the chapter | Not formalised here: the claims appear below where they are stated |

## 4.2 The Model (pp. 150-154)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 150 | Utility `u(t) - ψ(e)`, `u` increasing and concave, `h = u⁻¹` increasing and convex | `Utility`, `Utility.u_strictMono`, `Utility.u_concave`, `Utility.ofConcave`, `Utility.RiskAverse`, `Utility.hasDerivAt_h`; instances `riskNeutral`, `logUtility`, `caraUtility` |
| p. 151 | Technology `π₀ < π₁`, disutility `ψ` | `Binary`, `Binary.instanceA` |
| p. 151 | Effort improves production by first-order stochastic dominance; every increasing valuation prefers effort | `Binary.claim_4_fosd` |
| (4.1)-(4.2) | The principal's expected utility | `Binary.profit`, `Binary.profit_eq` |
| (4.3)-(4.4) | Incentive and participation constraints | `Binary.IC`, `Binary.PC`, `Binary.induces_true_iff` |
| Definition 4.1 | Incentive-feasible contracts | `Binary.IncentiveFeasible` |
| Figure 4.1 | Timing | Not formalised: a figure; the timing is built into `Binary.IsSecondBest` |
| (4.5)-(4.6) | First-order conditions of the first best, `λ = 1/u'(t*) > 0`, full insurance | `Binary.equation_4_5_4_6` |
| p. 153 | `t* = h(ψ)` is the first-best contract and cost, unique under strict risk aversion | `Binary.claim_4_first_best_contract`, `Binary.accepts_unique` |
| (4.7)-(4.8) | Profits with and without effort | `Binary.first_best_effort` |
| (4.9), Figure 4.2 | First-best effort is 1 iff `Δπ ΔS ≥ h(ψ)` | `Binary.equation_4_9`, `Binary.first_best_effort` |

## 4.3 Risk Neutrality and First-Best Implementation (pp. 154-156)

| Source | Claim | Lean |
| --- | --- | --- |
| (4.10)-(4.13) | The contract that makes both constraints bind; net utilities; expected payment `ψ`; expected gain from effort | `equation_4_12_4_13`, `Binary.binding`, `Binary.binding_unique` |
| p. 155, Remark 2 | All optimal contracts with a risk-neutral agent (the first best is not unique) | `rn_cost_min_iff`, `rn_feasible_iff` |
| Proposition 4.1 | The first-best effort is implemented at the first-best profit | `proposition_4_1` |
| p. 155, Remark 1 | Analogy with Section 2.12 | Not formalised: a comparison with another chapter |
| (4.14), Remark 2 | Selling the firm at `T* = π₁ S̄ + (1 - π₁) S̲ - ψ` is optimal | `remark_4_2_residual_claimant`, `Binary.salePrice` |

## 4.4 Limited Liability Rent Extraction and Efficiency (pp. 156-159)

| Source | Claim | Lean |
| --- | --- | --- |
| (4.15)-(4.18) | The program with limited liability | `limitedLiability`, `ll_feasible_iff` |
| p. 157 | (4.18) implies (4.17), strictly | `claim_4_17_redundant` |
| Proposition 4.2, (4.19)-(4.21) | The optimal contract and the limited-liability rent | `proposition_4_2`; all optima for large `ℓ`: `proposition_4_2_all` |
| Proposition 4.2 | Printed claims that fail: binding incentive constraint for large `ℓ`, positive rent at the threshold | `proposition_4_2_binding_printed_false`, `proposition_4_2_rent_printed_false` |
| p. 158 | The conflict disappears as `ℓ` grows | `ll_cost_min`, `Binary.llCost` |
| (4.22)-(4.23) | Profit and effort decision for `ℓ = 0`; cost `ψ` plus rent | `equation_4_22_4_23` |
| Figure 4.3, Proposition 4.3 | Rent-efficiency trade-off; effort is induced less often than in the first best | `proposition_4_3` |

## 4.5 Insurance and Efficiency (pp. 159-163)

| Source | Claim | Lean |
| --- | --- | --- |
| (4.24)-(4.25), p. 159 | Change of variables to utility levels | `Binary.LevelFeasible`, `Binary.claim_4_change_of_variables` |
| p. 159 | Kuhn-Tucker conditions are necessary and sufficient | `claim_4_kuhn_tucker` |
| (4.26)-(4.31) | First-order conditions; `μ > 0`, `λ > 0` | `Binary.equation_4_26_4_31`; misprint: `Binary.equation_4_27_printed_false` |
| p. 160 | Full insurance violates the incentive constraint | `Binary.claim_4_full_insurance` |
| Proposition 4.4, (4.32)-(4.33) | Unique optimal contract; both constraints bind; `t̲ < h(ψ) < t̄` | `Binary.proposition_4_4`, `proposition_4_4_instance` |
| Proposition 4.4 | Range of `u`: feasibility, slack participation with a lowest utility level, no optimum with an open lower end | `Binary.feasible_iff_of_deep`, `Binary.proposition_4_4_bounded_utility`, `Binary.no_optimum_of_open_levels` |
| (4.34) | Risk premium by Jensen | `Binary.equation_4_34` |
| (4.35) | The second-best cost | `Binary.secondBestCost`, `Binary.secondBestCost_eq`, `secondBestCost_log` |
| (4.36) | Second-best effort | `Binary.equation_4_36` |
| Proposition 4.5, Figure 4.4 | Insurance-efficiency trade-off; less effort than in the first best | `Binary.proposition_4_5` |
| Proposition 4.5 | "Less often than with risk neutrality" | `Binary.proposition_4_5_risk_neutral`, `proposition_4_5_printed_false` |
| p. 162 | `h(u) = u + r u² / 2` and its utility | `quadUtility`, `quadUtility_riskAverse`, `quadUtility_marginal` |
| Footnote 6 | `r` is absolute risk aversion at zero | `footnote_4_6` |
| (4.37) | Second-best cost in the quadratic case | `equation_4_37`; outside the range: `equation_4_37_outside_range` |
| (4.38)-(4.39) | First-best cost and agency cost | `equation_4_38`, `equation_4_39` |
| pp. 162-163 | Comparative statics of the agency cost; the measure `η`; variance of output | `claim_4_agency_cost_monotone`, `claim_4_eta_printed_false`, `claim_4_variance` |

## 4.6 More Than Two Levels of Performance (pp. 163-166)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 163 | Probabilities `π_{ik}` on `n` outcomes | `InfoStructure`, `InfoStructure.IncentiveFeasible`, `InfoStructure.IsCostMin`; two outcomes: `Binary.toInfo`, `Binary.isCostMin_iff_info` |
| Footnote 8 | Moving support gives the first best | `InfoStructure.footnote_4_8` |
| (4.40)-(4.42) | The program; participation is implied | `InfoStructure.lln_feasible_iff`, `InfoStructure.lln_participation` |
| (4.43) | First-order conditions with multipliers | `InfoStructure.equation_4_43` |
| p. 164 | Bang-bang payment at the greatest likelihood ratio; rent | `InfoStructure.lln_bang_bang`, `InfoStructure.lln_isCostMin_iff` |
| Definition 4.2 | MLRP | `InfoStructure.MLRP` |
| Footnote 9 | For two outcomes MLRP is `π₁ ≥ π₀` | `InfoStructure.footnote_4_9` |
| Proposition 4.6 | Payments increase with output under MLRP | `InfoStructure.proposition_4_6`; ties: `InfoStructure.proposition_4_6_printed_false` |
| Footnote 11 | Hiding output | Not formalised: an informal motivation of monotone payments |
| Example, p. 165 | MLRP fails; optimal payments | `InfoStructure.example_4_6_not_mlrp`, `InfoStructure.example_4_6_optimal`, `InfoStructure.example_4_6_risk_averse`; `InfoStructure.example_4_6_printed_false` |
| (4.44)-(4.45) | The program with risk aversion: existence and uniqueness | `InfoStructure.exists_isCostMin`, `InfoStructure.isCostMin_unique`, `InfoStructure.feasible_iff_of_univ` |
| p. 166 | Both constraints bind | `InfoStructure.ic_binds`, `InfoStructure.pc_binds` |
| (4.46)-(4.48) | First-order conditions, `μ = E[1/u'] > 0`, `λψ = cov > 0` | `InfoStructure.equation_4_46_4_48`; sufficiency: `InfoStructure.kt_sufficient`, `InfoStructure.kt_iff` |
| p. 166 | Payments are nondecreasing iff MLRP | `InfoStructure.claim_4_payment_order`, `InfoStructure.claim_4_monotone_iff_mlrp`, `InfoStructure.section_4_6_2` |

## 4.7 Informative Signals to Improve Contracting (pp. 167-171)

| Source | Claim | Lean |
| --- | --- | --- |
| Tables, pp. 167-168 | Output with a binary signal | `binarySignal`, `InfoStructure.withSignal` |
| Footnote 12 | Returns may depend on the signal | Covered: the optimal contract does not depend on returns (`Binary.isOptimalInducing_iff`, `InfoStructure.effort_choice_iff`) |
| (4.49)-(4.52) | First-order conditions; equal payments iff `ν₀ = ν₁` | `equation_4_49_4_52` |
| (4.53) | A signal unrelated to effort only adds risk; random transfers are useless | `InfoStructure.equation_4_53`, `InfoStructure.uninformative_no_value` |
| Proposition 4.7 | A signal is used iff it is informative | `InfoStructure.proposition_4_7`; any signal: `InfoStructure.proposition_4_7_iff`, `InfoStructure.lr_indep_iff_sufficient` |
| Proposition 4.7 | Limits: noisy copies of output, risk neutrality | `proposition_4_7_marginal_reading_false`, `InfoStructure.proposition_4_7_needs_risk_aversion` |
| p. 169 | The principal strictly prefers to observe an informative signal | `InfoStructure.proposition_4_7_value` |
| Definition 4.3, footnote 13 | Blackwell sufficiency | `InfoStructure.Blackwell` |
| p. 170 | Blackwell's condition is equivalent to a preference by every decision maker | `InfoStructure.claim_4_blackwell_decision` (two states, the case of the text) |
| p. 170 | `C^SB(π)` | `InfoStructure.implementationCost`, `InfoStructure.IsCostMin.cost_eq` |
| Footnote 14 | No effort is induced by a constant wage | `InfoStructure.footnote_4_14` |
| Definition 4.4 | Weakly more efficient | `InfoStructure.WeaklyMoreEfficient` |
| Proposition 4.8, (4.54)-(4.56) | Blackwell sufficiency lowers the cost of effort | `InfoStructure.proposition_4_8`, `InfoStructure.proposition_4_8_optimal`, `InfoStructure.equation_4_54` |
| p. 171 | The reverse is not true | `claim_4_8_converse_false` |
| p. 171 | Kim's criterion | `InfoStructure.kim_ranking`, `InfoStructure.kim_tfae`; as printed: `kim_direction_printed_false`, `kim_formula_printed_false` |
| p. 171 | Jewitt (2000) generalises Kim | Not formalised: a reference without a statement |

## 4.8 Moral Hazard and the Theory of the Firm (p. 171)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 171 | The section is an empty heading in this draft | Nothing to formalise |

## 4.9 Contract Theory at Work (pp. 171-179)

| Source | Claim | Lean |
| --- | --- | --- |
| 4.9.1, (4.57)-(4.59) | The efficiency wage; when effort is induced | `claim_4_efficiency_wage`, `claim_4_efficiency_wage_printed_false` |
| 4.9.2, (4.60)-(4.61) | Second-best sharecropping payoffs | `equation_4_60_4_61` |
| (4.62)-(4.64) | The optimal linear share | `equation_4_62_4_64`, `claim_4_share_comparative_statics` |
| (4.65)-(4.66) | Payoffs with the linear share, and the comparison | `equation_4_65_4_66` |
| p. 174 | The fixed fee | `claim_4_sharecropping_fixed_fee` |
| 4.9.3 | Wholesale contracts: transfers and retail prices | `claim_4_wholesale`, `claim_4_wholesale_foc`, `claim_4_wholesale_price_exists`, `claim_4_wholesale_instance` |
| 4.9.4, (4.67)-(4.68) | The lender's program is that of Section 4.5 | `IsOptimalLoan`, `claim_4_financial_change_of_variables` |
| (4.69)-(4.70) | The lender's profit; projects financed under moral hazard | `equation_4_69_4_70` |
| (4.71) | Projects financed under complete information | `equation_4_71_corrected`, `equation_4_71_printed_false` |
| p. 175 | Credit rationing | `claim_4_credit_rationing` |
| p. 175 | The optimal loan violates limited liability | `claim_4_loan_violates_limited_liability` |
| pp. 175-176 | The debt contract | `claim_4_debt_contract` |
| (4.72) | Comparison of the payment spreads | `equation_4_72_reversed`, `equation_4_72_printed_false` |
| (4.73)-(4.75) | Private benefits | `equation_4_73_4_75` |
| 4.9.5, (4.76)-(4.79) | The monopolistic insurer | `equation_4_76_4_79` |
| Footnote 16 | Effort without insurance | `footnote_4_16`, `noInsurance` |
| (4.80) | The agency cost rises with `ŵ` | `equation_4_80`, `equation_4_80_printed_false` |
| p. 178 | `p_u < 3 r_u` implies that `h'` is convex | `claim_4_prudence` |
| Footnote 17 | The CARA case | `footnote_4_17` |
| (4.81)-(4.82) | The competitive program | `CompetitiveFeasible`, `IsCompetitive` |
| (4.83)-(4.86) | Multipliers; sufficiency | `equation_4_83_4_86`, `competitive_kt_sufficient` |
| (4.87) | The equilibrium contract; existence and uniqueness of `U^M` | `equation_4_87`, `competitive_exists` |
| p. 179 | Complete information: `U*` | `claim_4_first_best_insurance`, `claim_4_social_value`, `claim_4_social_value_printed_false` |
| p. 179 | `U^M < U*`; the market may break down | `claim_4_competitive_loss`, `claim_4_market_breakdown`, `claim_4_no_breakdown` |

## 4.10 Commitment under Moral Hazard (p. 180)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 180 | After effort is sunk the principal gains from insuring the agent fully; if this is foreseen the agent does not work | `Binary.claim_4_10_reinsurance` |
| p. 180 | Equilibrium of the renegotiation game | Not formalised: deferred by the book to Volume III, no model is stated |

## Appendices 4.1-4.3 (pp. 181-182)

| Source | Claim | Lean |
| --- | --- | --- |
| Appendix 4.1 | Proof of Proposition 4.2 | `proposition_4_2`; misprints: `appendix_4_1_printed_false` |
| Appendix 4.2, (4.88)-(4.89) | The program with a continuum of performances | `Densities`, `Densities.ofInterval`, `Densities.IsCostMin`, `Densities.continuum_change_of_variables` |
| (4.90)-(4.92) | First-order conditions; `μ > 0`; `λ > 0`; covariance | `Densities.appendix_4_2`, `Densities.continuum_foc` |
| p. 182 | Payments increase under MLRP | `Densities.claim_4_continuum_monotone` |
| Appendix 4.2 | Sufficiency, uniqueness and a solved example (added) | `Densities.continuum_sufficient`, `Densities.continuum_unique`, `Densities.appendix_4_2_instance` |
| Appendix 4.3 | Proof of Proposition 4.6 | `InfoStructure.lln_isCostMin_iff`, `InfoStructure.proposition_4_6` |
