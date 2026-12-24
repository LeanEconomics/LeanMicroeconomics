# Source map: Incentive and participation constraints with moral hazard (Chapter 5)

Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001, Chapter 5 (pp. 183-230). Lean names are relative to `Incentives.MoralHazardConstraints`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 5.1 Introduction (pp. 183-187)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 183-187 | Informal preview of the chapter | Not formalised here: the claims appear below where they are stated |

## 5.2.1 A Discrete Model (pp. 187-190)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 187 | Technology `π_{ik}`, disutilities `ψ_k`, contracts, second-best cost `C_k^SB`, change of variables | `EffortTable`, `EffortTable.IsCostMin`, `EffortTable.IsLevelMin`, `EffortTable.isCostMin_iff`, `EffortTable.isLevelMin_iff`; the two-effort model of Chapter 4: `tableOf`, `tableOf_isLevelMin_iff` |
| (5.1)-(5.2) | Incentive and participation constraints | `EffortTable.equation_5_1`, `EffortTable.LevelFeasible` |
| p. 187 | `(P_k)` has a solution, and only one | `EffortTable.exists_isLevelMin`, `EffortTable.isLevelMin_unique`, `EffortTable.exists_isCostMin` |
| p. 188 | `C_k^SB ≥ C_k^FB = h(ψ_k)`; strict if an incentive constraint binds | `EffortTable.cost_ge_firstBest`, `EffortTable.firstBest_cost`, `EffortTable.cost_gt_firstBest`, `claim_5_strict_printed_false` |
| (5.3) | Necessary and sufficient first-order conditions | `EffortTable.equation_5_3`, `EffortTable.kt_sufficient` |
| (5.4) | The case in which only the local downward constraint binds | `EffortTable.equation_5_4` |
| p. 188 | Validity of the local approach (Grossman and Hart) | `EffortTable.claim_5_local_approach`, `claim_5_local_approach_instance` |
| p. 188, footnote 5 | `e^SB = arg max_k (∑ π_{ik} S_i - C_k^SB)`; there may be several maximizers | `EffortTable.secondBest_iff`, `EffortTable.exists_isSecondBest`, `EffortTable.firstBest_iff` |
| (5.5) | The intermediate effort is optimal under complete information | `ThreeEfforts.equation_5_5` |
| (5.6)-(5.7) | When `e₁` can be implemented | `ThreeEfforts.equation_5_6_5_7` |
| (5.8)-(5.9) | Constraints for `e₂` | `ThreeEfforts.equation_5_8_5_9`, `ThreeEfforts.slope_lt` |
| (5.10) | The second-best cost of `e₂` | `ThreeEfforts.equation_5_10` |
| (5.11), Proposition 5.1 | The second-best effort can exceed the first-best one | `ThreeEfforts.proposition_5_1`, `proposition_5_1_instance` |
| p. 190 | Returns exist that satisfy (5.5) and (5.11) | `ThreeEfforts.claim_5_returns_exist_iff`, `claim_5_returns_printed_false` |

## 5.2.2 Two Outcomes with a Continuum of Effort Levels (pp. 190-191)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 190 | Disutility of effort with Inada conditions | `EffortCost`, instance `circleCost` |
| (5.12)-(5.14) | Limited liability and incentive constraints | `EffortCost.Feasible` |
| (5.15) | The first-order condition of the agent | `EffortCost.equation_5_15` |
| Programs (P), (P') | Limited liability binds after the low output; reduced program | `EffortCost.cost_of_effort` |
| (5.16) | The second-best effort, existence and uniqueness | `EffortCost.second_best` |
| (5.17) | The first-best effort, existence and uniqueness | `EffortCost.first_best` |
| p. 191 | `e^SB < e*`; the rent `e^SB ψ'(e^SB) - ψ(e^SB)` is positive | `EffortCost.equation_5_16_5_17` |
| p. 191, Remark | Analogy with adverse selection | Not formalised: a comparison with Chapter 2 |

## 5.2.3 The First-Order Approach (pp. 191-196)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 191-192 | Densities on a compact interval, disutility with Inada conditions | `EffortModel`, instance `linearModel` |
| (5.18)-(5.19), (P) | Global incentive constraints, participation, the principal's problem | `EffortModel.Global`, `EffortModel.IsSecondBest` |
| p. 192 | (P) may have no solution (Mirrlees) | `claim_5_no_optimum` |
| p. 192, footnote 6 | Equicontinuity and bounded variation as remedies | Not formalised: a survey remark |
| (5.20), (P^R) | The local constraint and the relaxed problem | `EffortModel.Local`, `EffortModel.IsRelaxedBest`, `EffortModel.levels_iff` |
| (5.21)-(5.22) | Pointwise first-order condition, derived for the solution of (P^R) | `EffortModel.equation_5_22`, `EffortModel.equation_5_22_levels` |
| (5.23) | The monotone likelihood ratio property | `EffortModel.MLRP`, `EffortModel.mlrp_of_deriv` |
| (5.24) | `F_e ≤ 0` under MLRP | `EffortModel.equation_5_24` |
| p. 193, Remark | First-order stochastic dominance | `EffortModel.claim_5_fosd` |
| (5.25)-(5.27) | `μ = E[1/u'] > 0`, participation binds, `λ > 0` | `EffortModel.equation_5_22` |
| Proposition 5.2 | The solution of (P^R) increases in output | `EffortModel.proposition_5_2` |
| p. 194 | Uniqueness of the solution of (P^R) for a given effort | `EffortModel.relaxed_unique` |
| (5.28) | Integration by parts of `U(e)` | `EffortModel.equation_5_28` |
| p. 195, CCDF, Remark 1 | Concavity of the agent's problem | `EffortModel.CCDF`, `EffortModel.agent_concave` |
| p. 195, Remark 2 | `q = e + ε`: CCDF is monotonicity of the density of `ε` | `claim_5_noise_ccdf`, `claim_5_noise_impossible` |
| p. 195, Remark 3 | Why the assumptions are needed | Not formalised: an interpretation |
| Proposition 5.3 | (P) and (P^R) have the same solutions | `EffortModel.proposition_5_3`, `EffortModel.relaxation`, `linearModel_solution`, `proposition_5_3_instance` |
| (5.29) | The principal's first-order condition for effort | `EffortModel.equation_5_29`, `EffortModel.equation_5_29_printed_iff`, `equation_5_29_printed_false` |
| pp. 195-196 | Limits and history of the approach | Not formalised: a survey of the literature |

## 5.3.1 Technology (pp. 196-197)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 197 | Two symmetric tasks with independent outcomes; substitutes and complements | `SymTasks`, `SymTasks.table`, `SymTasks.mean_ret` |
| p. 197, footnote 10 | General returns `S(q̃¹, q̃²)` | Not formalised: an extension that is only mentioned |

## 5.3.2 Limited Liability and Substitutability of Tasks (pp. 197-201)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.30), Figure 5.1, Figure 5.3 | First-best choice of efforts | `SymTasks.equation_5_30`, `SymTasks.first_best_choice` |
| p. 198 | Only two successes are rewarded | `SymTasks.costTwo_isCostMin` |
| (5.31)-(5.33) | Local and global incentive constraints | `SymTasks.equation_5_31_5_33` |
| p. 199 | `C₂^SB` and `C₁^SB`, among all contracts | `SymTasks.costTwo_isCostMin`, `SymTasks.costOne_isCostMin`, `SymTasks.costZero_isCostMin` |
| (5.34)-(5.35), Figure 5.2 | Second-best choice of efforts | `SymTasks.ll_second_best`, `SymTasks.figure_5_2`, `figure_5_2_printed_false` |
| (5.36) | `C₁^SB > C₁^FB` | `SymTasks.equation_5_36` |
| (5.37) and Remark | Incremental cost when the local constraint binds | `SymTasks.equation_5_37`, `SymTasks.costTwo_eq`, `SymTasks.proposition_5_4` |
| (5.38) | Incremental cost when the global constraint binds | `SymTasks.equation_5_38` |
| Proposition 5.4 | Diseconomies of scope increase or decrease | `SymTasks.proposition_5_4` |
| p. 201, Figure 5.4 | Complements | `SymTasks.claim_5_complements_ll` |

## 5.3.3 The Optimal Contract for a Risk Averse Agent (pp. 202-208)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.39)-(5.44) | Local, global and participation constraints | `SymTasks.feasible_sym_iff`, `TwoTasks.feasible_iff` |
| Proposition 5.5 | Binding constraints in the three regimes | `SymTasks.proposition_5_5`, `SymTasks.opt_isCostMin`, `SymTasks.proposition_5_5_instance` |
| p. 203, Remark | Similarity with Section 3.3 | Not formalised: a comparison with Chapter 3 |
| (5.45)-(5.50), Figure 5.5 | Unrelated tasks: first-best and second-best rules, participation diseconomies of scope | `SymTasks.equation_5_45_5_50`, `SymTasks.quad_second_best` |
| (5.51)-(5.55) | Substitutes: rules and costs | `SymTasks.equation_5_51_5_56` |
| (5.56) | Incentive diseconomies of scope iff `ψ₂ > 2 ψ₁` | `SymTasks.equation_5_56_iff` |
| Proposition 5.6, Figure 5.6 | Both efforts are optimal less often than in the first best | `SymTasks.proposition_5_6` |
| p. 208, Remark | Incentive economies of scope for complements | `SymTasks.claim_5_economies` |

## 5.3.4 Asymmetric Tasks (pp. 208-210)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 209 | Model with four outcomes | `TwoTasks`, `TwoTasks.table`, `TwoTasks.mean_eq` |
| (5.57)-(5.60) | Constraints | `TwoTasks.feasible_iff` |
| Proposition 5.7 | For substitutes the local constraints and participation bind, the global constraint is slack | `TwoTasks.proposition_5_7` |
| (5.61) | The cost `C₂^SB` | `TwoTasks.proposition_5_7`, `TwoTasks.costBoth` |

## 5.3.5 Applications of the Multi-Task Framework (pp. 211-219)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 211 | An aggregate performance measure does as well only if `Δπ¹ = Δπ²` | `TwoTasks.claim_5_aggregate` |
| p. 211 | The agent shifts effort to the task that is easier to incentivize; the retailer | Not formalised: informal, no model of the choice of tasks with aggregate contracts is given |
| (5.62)-(5.63) | Costs of effort on one task | `TwoTasks.equation_5_62`, `TwoTasks.equation_5_63` |
| p. 212, Figure 5.7 | Areas of dominance; `C₂^SB > C¹ + C²` | `TwoTasks.figure_5_7`, `TwoTasks.costBoth_gt`, `TwoTasks.figure_5_7_instance` |
| p. 213 | A noisier second task enlarges the area with effort on task 1 only | `TwoTasks.claim_5_noisier` |
| (5.64)-(5.65) | Tenancy with a verifiable investment | `Tenancy.Verifiable`, `Tenancy.equation_5_64_5_65` |
| (5.66)-(5.68) | Unverifiable investment; complementarity of effort and investment | `Tenancy.Unverifiable`, `Tenancy` |
| (5.69) | Only the double deviation matters | `Tenancy.equation_5_69` |
| p. 215 | When control of the investment lowers the agency cost | `Tenancy.claim_5_interlinking`, `Tenancy.claim_5_interlinking_instance` |
| pp. 215-216 | Braverman and Stiglitz, Bardhan | Not formalised: a survey of the literature |
| p. 216 | Asset ownership with a maintenance effort | `Ownership`, `Ownership.example1`, `Ownership.example1_levels` |
| (5.70) | The principal owns the asset | `Ownership.equation_5_70` |
| (5.71)-(5.73) | The agent owns the asset | `Ownership.equation_5_71_5_73`, `Ownership.claim_5_maintenance` |
| (5.74)-(5.75) | Costs and payoffs under the agent's ownership | `Ownership.equation_5_74`, `Ownership.equation_5_75` |
| p. 218 | `C₂^SB - C₁^FB ≥ C₁^SB` | `Ownership.claim_5_costlier` |
| (5.76)-(5.77) | The power of incentives; higher under the agent's ownership | `Ownership.equation_5_76_5_77`, `Ownership.claim_5_high_powered` |
| p. 218 | The agent should own the asset when `V` is large | `Ownership.claim_5_agent_owns` |
| pp. 218-219 | Empirical evidence, measurement costs | Not formalised: a survey of the literature |

## 5.4.1 Non-Binding Participation Constraint (pp. 219-222)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 219 | Utility `u(t, e)`, `g = u₁ ∘ h₀` concave | `NonSep`, `NonSep.g`, instances `logNonSep`, `sepNonSep` |
| (5.78)-(5.81) | Constraints and change of variables | `NonSep.levelFeasible_iff` |
| p. 220 | The feasible set is convex | `NonSep.LevelFeasible.mix` |
| p. 220, Figure 5.8 | Separable utility: participation binds | `claim_5_separable`, `claim_5_separable_instance` |
| p. 221, Figure 5.9 | The feasible set is strictly convex; slope of the incentive constraint | `NonSep.claim_5_strictly_convex`, `NonSep.claim_5_slope` |
| pp. 220-222 | The optimum exists, is unique, and its incentive constraint binds | `NonSep.claim_5_optimum`, `NonSep.IsOptimal.ic_binds` |
| pp. 221-222, point `B` | The participation constraint can be slack | `claim_5_rent` |
| p. 222, Remark | Slack participation with limited liability | Chapter 4, `Incentives.MoralHazard.proposition_4_2` |

## 5.4.2 A Specific Model with no Wealth Effect (pp. 222-224)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.82)-(5.83) | Constraints with a monetary cost of effort | `CaraFeasible` |
| (5.84) | Certainty equivalent and risk premium; the premium increases with the risk | `equation_5_84`, `equation_5_84_printed_false`, `riskPremium_strictMonoOn` |
| (5.85)-(5.86) | Constraints in certainty equivalents | `equation_5_85_5_86` |
| (5.87)-(5.88) | The power of incentives `Δt^SB`, unique positive solution | `equation_5_87_5_88`, `cara_ic_iff`, `caraPower_pos`, `caraInducible_instance` |
| p. 223, Remark 1 | The feasible set: power of incentives and average transfer are separate | `caraFeasible_iff` |
| (5.89)-(5.90) | The optimal contract, existence and uniqueness | `equation_5_89_5_90` |
| (5.91) | Payoffs and choice of effort | `claim_5_cara_effort` |
| p. 224, Remark 2 | Translation by the outside option `w` | `claim_5_translation` |
| p. 224, Remark 3 | Small `r`: the risk premium, the power of incentives, mean-variance preferences | `claim_5_small_risk`, `claim_5_small_risk_power`, `claim_5_mean_variance`, `claim_5_mean_variance_printed_false` |

## 5.5 Redistribution and Moral Hazard (pp. 224-226)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.92)-(5.93) | Budget and incentive constraints | `SchemeFeasible`, `IsBestScheme` |
| (5.94)-(5.95) | Verifiable effort: full insurance at the average output | `equation_5_94`, `fullInsurance_best` |
| p. 225 | No effort: full insurance, utility `u(π₀ q̄ + (1 - π₀) q̲)` | `fullInsurance_best` |
| (5.96)-(5.97) | Multipliers | `equation_5_96_5_97`, `scheme_marginals` |
| (5.98)-(5.99) | Both constraints bind; existence and uniqueness | `equation_5_98_5_99` |
| (5.100)-(5.102) | Effort is optimal less often than in the first best | `claim_5_less_effort`, `claim_5_less_effort_instance` |
| p. 226 | The link with the insurance contracts of Section 4.10.5 | `scheme_iff` |

## Appendix 5.1 (pp. 227-229)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.103)-(5.107) | Lagrangean and first-order conditions, participation binds | `TwoTasks.contract_isLevelMin`, `SymTasks.proposition_5_5` |
| (5.108)-(5.113) | Only the local constraints bind | `SymTasks.equation_5_111_5_113` |
| (5.114) | The global constraint is slack iff `ψ₂ > 2 ψ₁` | `SymTasks.proposition_5_5` |
| (5.115)-(5.120) | Only the global constraint binds | `SymTasks.equation_5_118_5_120` |
| (5.121) | The local constraints are slack iff `ψ₂ < ρ ψ₁` | `SymTasks.proposition_5_5`, `SymTasks.ratio_eq` |
| Case 3 | Both constraints bind | `SymTasks.opt_cases`, `SymTasks.optLevels`, `SymTasks.proposition_5_5` |

## Appendix 5.2 (p. 229)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.122)-(5.123) | The cost as a function of mean and variance | `TwoTasks.contract_cost` |
| (5.53), (5.124) | `C₂^SB` for substitutes | `SymTasks.equation_5_124_5_126` |
| (5.125)-(5.126) | `C₂^SB` for strong complements, and for weak complements | `SymTasks.equation_5_124_5_126` |

## Appendix 5.3 (p. 230)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.127)-(5.132) | First-order conditions and multipliers | `TwoTasks.contract_isLevelMin` |
| (5.133)-(5.136) | Utility levels | `TwoTasks.proposition_5_7` |
| (5.137) | The global constraint is slack iff `ψ₂ > 2 ψ₁` | `TwoTasks.proposition_5_7` |

## The cost of a promised utility

These results are not in the chapter. They state the properties of the second-best cost that
Chapter 8 uses.

| Source | Claim | Lean |
| --- | --- | --- |
| Two efforts, two outcomes | `C^SB(R)` is the least cost, strictly increasing, convex (strictly under risk aversion), continuous, with derivative `E[1/u'(t)]` | `SecondBest.cost_isLeast`, `SecondBest.cost_strictMonoOn`, `SecondBest.cost_convexOn`, `SecondBest.cost_strictConvexOn`, `SecondBest.cost_continuousOn`, `SecondBest.cost_hasDerivAt`, `SecondBest.cost_log_instance` |
| Finitely many outcomes, any set of efforts | The same for the least cost of an effort | `EffortTable.promise_domain`, `EffortTable.promise_selection`, `EffortTable.promise_monotoneOn`, `EffortTable.promise_convexOn`, `EffortTable.promise_strict`, `EffortTable.promise_hasDerivAt`, `EffortTable.promise_univ`, `promise_univ_instance` |
