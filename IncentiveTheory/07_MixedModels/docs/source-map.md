# Source map: Mixed models (Chapter 7)

Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001, Chapter 7 (pp. 255-288). Lean names are relative to `Incentives.MixedModels`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 7.1 Introduction (pp. 255-258)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 255 | Motivation | Not formalised: verbal |
| p. 256, Lesson 1 | Adverse selection before moral hazard: a limited liability rent acts like a fixed cost; more shut-down; low-risk agents bear more risk | See `QualityModel.proposition_7_1`, `QualityModel.proposition_7_1_printed_false`, `InsuranceModel.claim_7_more_risk` |
| p. 256, footnote 2 | More incentive constraints can only lower the principal's payoff | Not formalised separately: a remark; the comparisons are in `QualityModel.proposition_7_1`, `MixedModel.firstBest_bound`, `MixedModel.claim_7_mechanism_bound` |
| p. 257, Lesson 2 | Moral hazard before adverse selection: the volume of trade can increase | See `MixedModel.proposition_7_5`, `MixedModel.proposition_7_5_printed_false` |
| p. 257, Lesson 3 | Non-verifiability adds nothing to moral hazard | See `MixedModel.claim_7_nonverifiability` |

## 7.2.1 Random Surplus and Screening (pp. 258-263)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 258-259 | The model: random benefit, binary effort, two costs, risk-neutral agent with limited liability | `QualityModel`, `QualityContract`, `QualityMenu`, `QualityModel.meanS_surplus`; example `QualityModel.rootExample` |
| Figure 7.1 | Timing | Not formalised: a figure; interim contracting is built into `QualityModel.Feasible` |
| (7.1), (7.3) | Adverse selection constraints with the best effort after a lie | `QualityModel.Feasible`, `quality_no_joint_deviation`, `QualityModel.feasible_iff` |
| (7.2), (7.4) | Moral hazard constraints | `quality_obedient_iff` |
| (7.5)-(7.10) | Participation and limited liability | `QualityModel.Feasible`, `quality_rent_lower` |
| p. 260, footnote 5 | Effort is always induced | Not a claim: it is built into `QualityModel.Feasible` |
| p. 261 | The same payment differential for both types | `quality_rent_eq`, `QualityModel.claim_7_same_differential_printed_false` |
| (7.11), (7.12) | The constraints in rents | `QualityModel.feasible_iff`, `QualityModel.rents_feasible` |
| p. 261, "we let the reader check" | Only (7.11) and (7.10) matter; both bind | `QualityModel.optimal_iff_rents`, `QualityModel.optimal_quality_iff`, `QualityModel.equation_7_13_7_14` |
| (7.13), (7.14) | The rents are the sums of the pure rents | `QualityModel.equation_7_13_7_14`, `llRent`, `llRent_eq` |
| (7.15), (7.16) | First-order conditions; no distortion at the top, downward distortion at the bottom | `QualityModel.equation_7_15_7_16`; existence `QualityModel.sbQuality_optimal` |
| p. 262, footnote 6 | Inada makes the output of the inefficient type positive | `QualityModel.footnote_7_6` |
| p. 262, display | Condition against shut-down | `QualityModel.serve_iff`, `QualityModel.serve_iff_small`, `QualityModel.value_exclusion_le`, `QualityModel.pure_serve_iff`; the printed condition: `QualityModel.claim_7_shutdown_printed_false` |
| Proposition 7.1 | Moral hazard hardens adverse selection, greater distortions | Precise form `QualityModel.proposition_7_1`; printed claim `QualityModel.proposition_7_1_printed_false` |
| p. 263 | Laffont (1995), environmental regulation | Not formalised: a cited paper without a statement |

## 7.2.2 The Extended Revelation Principle (pp. 263-265)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.17), (7.18) | Best messages and efforts in a mechanism | `BestMessageEffort`, `typedPayoff` |
| Proposition 7.2, (7.19), (7.20) | Truthful and obedient direct mechanisms are enough | `proposition_7_2`; general form `extended_revelation_principle`, `truthfulObedient_iff` |
| p. 263, footnote 7 | It holds for every selection of best choices | `extended_revelation_principle` |
| p. 264 | Myerson (1982), obedience | `TruthfulObedient`; the reference itself is not formalised |
| (7.21), (7.22) | The indirect utility and its incentive constraints | `indirect`, `equation_7_21_7_22` |
| p. 265 | The indirect utility can violate the Spence-Mirrlees property | `claim_7_single_crossing_fails` |

## 7.2.3 Insurance Contracts with Adverse Selection and Moral Hazard (pp. 265-274)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 265-266 | The model | `InsuranceModel`, `InsuranceContract`, `InsuranceMenu`; examples `rootInsuranceA`, `rootInsuranceB`, `logInsurance` |
| (7.23), (7.24) | Expected utilities of the two risks | `InsuranceModel.vHigh`, `InsuranceModel.vLow` |
| (7.25), (7.26) | Participation, reservation utilities | `InsuranceModel.reserveHigh`, `InsuranceModel.reserveLow`, `InsuranceModel.claim_7_reservation` |
| (7.27) | Effort is worthwhile without insurance | Field `stake` of `InsuranceModel`; `InsuranceModel.kLow_le_stake`, `InsuranceModel.claim_7_reservation` |
| (7.28), (7.29) | Moral hazard constraints | `InsuranceModel.high_effort_iff`, `InsuranceModel.low_effort_iff` |
| (7.30), (7.31) | Adverse selection constraints with the best effort after a lie | `InsuranceModel.LevelFeasible`, `InsuranceModel.Feasible` |
| (7.32) | Effort is easier to induce from the high risk | Field `gap` of `InsuranceModel`; `InsuranceModel.kHigh_lt_kLow` |
| (7.33)-(7.37) | The constraints in utility levels | `InsuranceModel.equation_7_33_7_37`, `InsuranceModel.optimal_iff_levels` |
| p. 268, first display | The profit in utility levels | `InsuranceModel.profit_eq` (signs corrected) |
| p. 268, "checked only ex post" | The omitted constraints hold | `InsuranceModel.insurance_feasible`, `InsuranceModel.insurance_feasible_iff`; they can fail: `claim_7_joint_deviation` |
| p. 269 | Full insurance when the risk is known and effort verifiable | `InsuranceModel.cheapest_const` |
| p. 269, Figure 7.2 | Pure adverse selection: full insurance for the high risk, partial for the low risk | `InsuranceModel.as_optimal_iff`, `InsuranceModel.as_existsUnique`, `InsuranceModel.equation_7_47` |
| pp. 269, 271 | Second-order loss from full insurance, first-order loss from the moral hazard contract | `InsuranceModel.claim_7_first_order_loss` |
| pp. 269-270 | Slopes of the indifference curves with and without effort, and across risks | `InsuranceModel.claim_7_indifference_slopes` |
| p. 270 | Single crossing when `π(θ, 0) > π(θ̄, 1)` | `InsuranceModel.claim_7_single_crossing`; it can fail otherwise: `claim_7_single_crossing_fails` |
| pp. 270-271, Figure 7.3 | Pure moral hazard: the levels `A^MH` and `B^MH`, partial insurance | `InsuranceModel.claim_7_pure_moral_hazard`, `InsuranceModel.levelsA_eq`, `InsuranceModel.levelsB_eq` |
| (7.38) | The high risk mimics when offered the pure moral hazard contracts | `InsuranceModel.equation_7_38` |
| p. 271, Figure 7.4 | The high risk is indifferent, the low risk strictly prefers his contract | `InsuranceModel.claim_7_strict_preference` |
| p. 272 | "The participation constraint is slack" | `InsuranceModel.participation_slack_iff`, `participation_slack_printed_false` |
| (7.39)-(7.42) | The menu as a function of the risk of the low-risk agent | `InsuranceModel.equation_7_39_7_42`, `InsuranceModel.menuAt_mean`, `InsuranceModel.insurance_lower` |
| p. 273, problem (P') | One variable; the optimum of the full problem | `InsuranceModel.insurance_optimal_iff`, `InsuranceModel.reduced_optimal_iff`, `InsuranceModel.insurance_existsUnique` |
| (7.43), (7.44) | First-order condition | `InsuranceModel.equation_7_44`, `InsuranceModel.equation_7_43_slack_iff` |
| (7.45), "we let the reader check" | A sufficient condition for (7.43) to be slack | `InsuranceModel.equation_7_45` |
| (7.46) | Jensen's inequality for `h'` | `InsuranceModel.equation_7_46` |
| p. 273, footnote 9 | `h'` is convex when prudence is below three times risk aversion; constant relative risk aversion | `footnote_7_9`, `footnote_7_9_crra`, `footnote_7_9_printed_false` |
| (7.47) | Pure adverse selection: first-order condition, positive risk | `InsuranceModel.equation_7_47` |
| p. 274 | The objective is concave under pure adverse selection "at least when Δθ is small" | `InsuranceModel.riskCostAS_strictConvex` (always); `InsuranceModel.riskCost_strictConvex` for the mixed model |
| p. 274 | The low risk bears more risk than under pure adverse selection | `InsuranceModel.claim_7_more_risk`, `claim_7_more_risk_printed_false`, `logInsurance_spec` |
| p. 274 | "The agency costs strongly reinforce each other" | Not formalised: verbal |

## 7.2.4 Models with False Moral Hazard (pp. 274-280)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 274-275 | The observable determines the effort; the model is one of pure adverse selection | `claim_7_false_moral_hazard`, `claim_7_false_moral_hazard_examples` |
| p. 275 | Example 1, procurement; `ψ' > 0`, `ψ'' > 0`, `ψ''' ≥ 0` | `EffortCost`, `ProcurementModel`; examples `expEffort`, `quadraticEffort`, `expProcurement`, `quadraticProcurement` |
| p. 275 | `Φ` is increasing and convex | `ProcurementModel.claim_7_Phi` |
| (7.48)-(7.51) | Incentive and participation constraints | `ProcurementModel.equation_7_48_7_51`, `ProcurementModel.Feasible`; (7.49) as printed: `ProcurementModel.equation_7_49_printed_false` |
| p. 275, footnote 11 | Stochastic mechanisms do not help | `ProcurementModel.procurement_random`, `ProcurementModel.random_contracts_bound` |
| p. 276 | Single crossing of the indifference curves | `ProcurementModel.claim_7_procurement_single_crossing` |
| p. 276 | (7.48) and (7.51) bind; the optimum | `ProcurementModel.procurement_optimal_iff`, `ProcurementModel.procurement_existsUnique` |
| (7.52), (7.53) | First-order conditions, `ē^SB < e*` | `ProcurementModel.equation_7_52_7_53`, `ProcurementModel.equation_7_53`, `ProcurementModel.effort_existsUnique`, `ProcurementModel.claim_7_effort_below` |
| p. 276 | Complete information: the same effort for all types | `ProcurementModel.claim_7_procurement_firstBest` |
| p. 277 | Slopes of the transfer schedule: a fixed-price contract for the efficient type, cost sharing for the other | `ProcurementModel.claim_7_tariff_slopes` |
| p. 277, footnote 12 | The schedule is not differentiable at `C̄^SB` | `ProcurementModel.footnote_7_12` |
| p. 278, Figure 7.5 | The nonlinear schedule | `ProcurementModel.claim_7_tariff`, `ProcurementModel.claim_7_tariff_printed_false` |
| pp. 276-278 | Laffont and Tirole, the dichotomy and regulation literature | Not formalised: references without a statement |
| p. 278 | Example 2, income taxation | `TaxModel`, `TaxMenu`; example `expTax` |
| (7.54), (7.55), (7.56) | Incentive constraints and budget | `TaxModel.equation_7_54_7_56`; (7.55) as printed: `TaxModel.equation_7_55_printed_false` |
| p. 279 | `Φ` is increasing and convex | `TaxModel.claim_7_tax_Phi` |
| p. 279, "we let the reader check" | The constraint of the productive type is the relevant one | `TaxModel.taxation_optimal_iff`, `TaxModel.claim_7_taxation_optimum` |
| p. 279 | Existence and uniqueness of the optimum | `TaxModel.taxation_existsUnique`, `TaxModel.effort_existsUnique` |
| (7.57)-(7.61) | Multipliers and first-order conditions, both multipliers positive | `TaxModel.equation_7_57_7_61` |
| (7.62) | Effort of the less productive agent below the first best | `TaxModel.equation_7_62` |
| p. 280 | Complete information: equal utilities, first-best efforts | `TaxModel.claim_7_taxation_firstBest` |
| p. 280 | The income tax: implementation, zero marginal rate at the top, positive at the bottom | `TaxModel.taxSchedule_implements`, `TaxModel.claim_7_income_tax_foc`, `TaxModel.claim_7_marginal_tax`, `TaxModel.claim_7_marginal_tax_kink` |
| p. 280 | Diamond (1998), Mirrlees (1971) | Not formalised: references |

## 7.3.1 The Model (pp. 280-282)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 281 | The model | `MixedModel`, `MixedModel.base`; examples `sqrtMixed`, `sqrtMixedZero`, `MixedModel.sqrtMixed_values` |
| Figure 7.6 | Timing | Not formalised: a figure; the plan "effort, then report" is `MixedModel.planValue` |
| p. 281 | The Revelation Principle applies after `θ` is learned | `MixedModel.mixed_revelation`, `MixedModel.strategy_iff` |

## 7.3.2 The Case of Risk Neutrality (pp. 282-283)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.63) | Effort is socially optimal | `MixedModel.EffortEfficient`, `MixedModel.equation_7_63`, `MixedModel.surplus_gap` |
| p. 282 | The first best is an upper bound | `MixedModel.firstBest_bound` |
| Proposition 7.3 | The residual-claimant contract is truthful, induces effort and gives the first best | `MixedModel.proposition_7_3` |
| p. 283 | The principal is fully insured; the contract works for a risk-averse principal | `MixedModel.proposition_7_3`, `MixedModel.claim_7_risk_averse_principal` |

## 7.3.3 Limited Liability and Output Inefficiency (pp. 283-285)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 283 | With risk aversion the first best is no longer reached | `MixedModel.claim_7_risk_averse_no_firstBest` |
| p. 283 | With limited liability the first best is no longer reached | `MixedModel.limited_firstBest`, `MixedModel.claim_7_limited_liability_printed_false` |
| (7.64)-(7.69) | The constraints | `MixedModel.LimitedFeasible`, `MixedModel.strategy_iff`, `MixedModel.equation_7_69_slack` |
| p. 284, problem (P) | The optimum among all feasible contracts, existence, uniqueness | `MixedModel.limited_optimal_iff`, `MixedModel.limited_existsUnique` |
| p. 284 | "Always worth inducing effort" | `MixedModel.limited_effort_choice`, `MixedModel.noEffort_optimal` |
| (7.70) | The second-best output of pure adverse selection | `MixedModel.equation_7_70` |
| Proposition 7.4, (7.71) | The regimes of the optimal contract | `MixedModel.proposition_7_4`, `MixedModel.proposition_7_4_fourth_regime`, `MixedModel.proposition_7_4_regimes_occur`, `MixedModel.claim_7_fourth_regime_no_effort`; endpoint: `MixedModel.proposition_7_4_printed_false` |
| p. 285, Remark | Similarity with type-dependent reservation values | Not formalised: a verbal comparison; the rent `max(Δθ q̄, ψ/Δν)` is in `MixedModel.limitedContract` |
| Proposition 7.5 | Less distortion and higher rents than pure adverse selection | Precise form `MixedModel.proposition_7_5`, `MixedModel.proposition_7_5_benchmark`; printed claim `MixedModel.proposition_7_5_printed_false` |

## 7.4 Moral Hazard Followed by Non-verifiability (pp. 285-288)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 285 | Pure moral hazard is an upper bound for every mechanism | `MixedModel.claim_7_mechanism_bound` |
| pp. 285-286 | The first best is lost when effort is not observable | `MixedModel.claim_7_hazard_payoff`, `MixedModel.claim_7_risk_averse_no_firstBest` |
| (7.72), (7.73) | Moral hazard and participation constraints; both bind | `MixedModel.EffortFeasible`, `MixedModel.pureMoralHazard_optimal_iff`, `MixedModel.equation_7_74_7_75` |
| (7.74), (7.75) | The rents; first-best outputs | `MixedModel.equation_7_74_7_75`, `MixedModel.equation_7_75_printed_false` |
| p. 287 | Without a contract: zero rents, no effort, a dominated outcome | `MixedModel.claim_7_ex_post_offer`, `MixedModel.claim_7_no_contract`, `MixedModel.claim_7_no_contract_printed_false` |
| p. 287 | An incentive compatible contract implies inefficiency | `MixedModel.claim_7_hazard_truthful` gives the exact condition for the moral hazard contract to be truthful; the general statement is Section 2.12.2 |
| Figure 7.8 | The game | `RevelationGame`, `RevelationGame.IsNash`, `RevelationGame.IsMixedNash` |
| (7.76)-(7.81) | Conditions for unique Nash implementation | `RevelationGame.Truthful`, `RevelationGame.equation_7_76_7_81` |
| p. 288, Figure 7.7, "we let the reader check" | The sets `E` and `F` are not empty | `MixedModel.claim_7_sets_nonempty` |
| pp. 286, 288 | The upper bound is attained | `MixedModel.claim_7_nonverifiability`; example `MixedModel.nonverifiability_instance` |
