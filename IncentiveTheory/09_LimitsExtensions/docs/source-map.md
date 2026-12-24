# Source map: Limits and extensions (Chapter 9)

Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001, Chapter 9 (pp. 321-363). Lean names are relative to `Incentives.LimitsExtensions`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 9.1 Introduction (pp. 321-324)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 321-324 | Assumptions of Chapters 2-8 and plan of the chapter | not formalised: verbal overview |

## 9.2 Informed Principal (pp. 324-334)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 325 | The model: `S_qq < 0`, `S_qθ < 0`, common values, ex ante contracting | `InformedModel`, `RentPair`, `InformedModel.Feasible`, `InformedModel.Optimal` |
| p. 325 | Restriction to direct mechanisms of the principal | `InformedModel.informed_revelation` |
| (9.1), (9.2) | Principal's incentive constraints | `InformedModel.PrincipalIC`, `InformedModel.equation_9_1_5` |
| p. 325 | `Φ` is increasing | `InformedModel.Φ_strictMonoOn` |
| (9.3) | `q̲ ≥ q̄` | `InformedModel.equation_9_3` |
| (9.4), (9.5) | Agent's ex ante participation constraint | `InformedModel.AgentPC`, `InformedModel.equation_9_1_5` |
| (9.6), p. 326 | First best, monotone outputs | `InformedModel.firstBest`, `InformedModel.claim_9_firstBest_order` |
| (9.7), Figure 9.1 | The first best violates (9.2) | `InformedModel.FirstBestFails`, `InformedModel.proposition_9_1_no_conflict` |
| (9.8)-(9.13) | First-order conditions and multipliers | `InformedModel.multiplier`, `InformedModel.equation_9_8_13` |
| Proposition 9.1 | Binding constraints, no distortion at the high cost, over-consumption at the low cost, risk | `InformedModel.proposition_9_1`, `InformedModel.proposition_9_1_exists`, `InformedModel.proposition_9_1_unique`, `InformedModel.proposition_9_1_printed_false` |
| (9.14) | Condition for `λ > 0`, to be checked ex post in the book | `InformedModel.proposition_9_1` |
| p. 327 | The constraint (9.1), which the first-order conditions leave out | `InformedModel.optimal_iff_relaxed` |
| pp. 329-330, Figures 9.2a, 9.2b | Graphical explanation | not formalised separately: the content is `InformedModel.proposition_9_1` |
| (9.15), (9.16) | Risk-neutral agent: the first best is implemented | `InformedModel.equation_9_15_16` |
| (9.17), (9.18) | Infinite risk aversion below zero wealth | `InformedModel.SafeFeasible` |
| (9.19) | The incentive constraint with both participation constraints binding | `InformedModel.equation_9_19` |
| Footnote 4 | `S(q, θH) - θL q` decreases beyond `q̲*` | `InformedModel.footnote_9_4` |
| (9.20) | The distorted output | `InformedModel.equation_9_20`, `InformedModel.claim_9_infinite_risk_aversion` |
| p. 332, Figure 9.3 | The optimal contract with infinite risk aversion | `InformedModel.claim_9_infinite_risk_aversion` |
| Remark 1, p. 333 | Signalling game: separating equilibria | `InformedModel.SeparatingEq`, `InformedModel.claim_9_separating`, `InformedModel.claim_9_least_cost` |
| Remark 1, p. 333 | Pooling equilibria | `InformedModel.PoolingEq`, `InformedModel.claim_9_pooling_iff`, `InformedModel.poolingEq_instance` |
| Remark 1, p. 333 | The intuitive criterion selects the least-cost separating equilibrium | `InformedModel.FailsIntuitive`, `InformedModel.claim_9_intuitive_criterion` |
| Remark 2, p. 333 | Private values: no inefficiency | `claim_9_private_values` |
| pp. 333-334 | Literature on informed principals | not formalised: survey |
| instance | `S(q, θL) = 2A√q`, `S(q, θH) = 2B√q` | `InformedModel.sqrtInformed`, `InformedModel.sqrtInformed_values` |

## 9.3 Limits to Enforcement (pp. 334-337)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 334 | Self-enforcing contracts are those of Chapter 2 | `EnforcementModel.claim_9_self_enforcing` |
| (9.21) | Loss `L^SB` without enforcement | `EnforcementModel.equation_9_21` |
| p. 335 | The enforcement technology and the model | `EnforcementCost`, `EnforcementModel`, `quadraticEnforcement`, `sqrtEnforcement` |
| (9.22), (9.23) | The enforcement constraint | `EnforcementModel.equation_9_22_23` |
| Footnote 8 | The efficient agent does not renege | `EnforcementModel.footnote_9_8` |
| (9.24) | Endogenous penalties | `EnforcementModel.claim_9_endogenous_penalty` |
| (9.25)-(9.27), (P) | The program | `EnforcementModel.Feasible`, `EnforcementModel.Optimal` |
| Footnote 9 | The omitted incentive constraint | `EnforcementModel.Feasible`, `EnforcementModel.enforced_feasible` |
| p. 336 | Maximal penalty; existence of an optimum | `EnforcementModel.optimal_properties`, `EnforcementModel.exists_optimal` |
| p. 336, Remark | Analogy with audits (Section 3.7) | not formalised: verbal |
| (9.28)-(9.30) | The regime in which (9.27) is slack | `EnforcementModel.equation_9_28_30`, `EnforcementModel.claim_9_regime_sufficient`, `EnforcementModel.claim_9_regime_costly` |
| (9.29) | Existence, uniqueness and comparative statics of `p^EP` | `EnforcementModel.claim_9_probability`, `equation_9_29_printed_false` |
| other regimes | The best contract for each `p` when (9.28) fails | `EnforcementModel.enforced_bound`, `EnforcementModel.bestOutput_mem` |
| (9.31) | Loss with enforcement-proof contracts | `EnforcementModel.equation_9_31`, `EnforcementModel.equation_9_31_printed_false` |
| p. 337 | `p = 0` is dominated | `EnforcementModel.claim_9_positive_enforcement` |
| Proposition 9.2, first sentence | Enforcement-proof contracts are without loss of generality | `EnforcementModel.proposition_9_2`, `proposition_9_2_printed_false` |
| Proposition 9.2, second sentence | The threat of enforcement is enough | `EnforcementModel.proposition_9_2_threat` |
| p. 337 | Literature on enforcement | not formalised: survey |

## 9.4 Dynamics and Limited Commitment (pp. 338-342)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 338-339 | Full commitment, scope for renegotiation, effect on first-period incentives | `LongContract`, `LongContract.claim_9_full_commitment` |
| Footnote 12 | Renegotiation-proofness principle: the game, the principle, equal suprema | `OptionContract`, `StageEq`, `OptionContract.IsEquilibrium`, `OptionContract.RenegotiationProof`, `stage_beliefProof`, `OptionContract.footnote_9_12`, `OptionContract.claim_9_no_loss` |
| Footnote 12 | Contracts without renegotiation are renegotiation-proof, and conversely | `OptionContract.proof_of_noRenegotiation`, `OptionContract.proof_equilibrium` |
| pp. 338-339 | In the game, the full-commitment contract is renegotiated and truthful reports break down | `LongContract.claim_9_commitment_not_proof`, `LongContract.claim_9_commitment_not_truthful`, `LongContract.claim_9_commitment_renegotiated`, `LongContract.commitment_renegotiated_example` |
| pp. 339-342 | The three classes of contracts as equilibria of the game | `LongContract.separating_iff_equilibrium`, `LongContract.pooling_iff_equilibrium`, `PartialContract.feasible_equilibrium` |
| p. 339, footnote 13 | Separating contracts have efficient second-period outputs | `LongContract.Separating`, `LongContract.separating_iff_outputs` |
| (9.32), (9.33) | Intertemporal constraints | `LongContract.Commitment`, `LongContract.value_le` |
| (9.34) | `V(q̲, q̄)` | `LongContract.staticValue`, `LongContract.equation_9_34` |
| (9.35) | Optimal separating contract | `LongContract.equation_9_35` |
| p. 340 | Pooling contracts | `LongContract.Pooling`, `LongContract.BeliefProof` |
| (9.36) | Incentive constraint with pooling | `LongContract.equation_9_36` |
| (9.37) | Optimal pooling contract | `LongContract.equation_9_37`, `LongContract.sbMenu_beliefProof` |
| (9.38) | Comparison of the static values | `LongContract.equation_9_38` |
| Proposition 9.3, (9.39) | The critical discount factor | `LongContract.proposition_9_3`, `LongContract.criticalDiscount` |
| Footnote 14 | `δ₀ > 1` | `LongContract.proposition_9_3_threshold_gt_one` |
| Remark 1, p. 341 | Speed of revelation and the discount factor | `BasicModelPartial.claim_9_revelation_speed` |
| Remark 2, p. 342 | Randomisation by the efficient type; updating | `PartialContract`, `poolBelief`, `BasicModelPartial.claim_9_partial_value`, `BasicModelPartial.claim_9_partial_beats_pooling`, `BasicModelPartial.claim_9_partial_interior`, `BasicModelPartial.claim_9_partial_printed_false` |
| p. 342 | Perfect Bayesian equilibrium of the renegotiation game | `OptionContract.IsEquilibrium`; the best contract over all contracts of the game is not characterised: the book leaves it to Volume III |
| p. 342 | Literature on renegotiation | not formalised: survey |

## 9.5 The Hold-Up Problem (pp. 343-346)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 343, Figure 9.4 | The game | `MixedModel.HoldUpEq` |
| (9.40) | The principal's best response | `MixedModel.holdUp_response`, `MixedModel.equation_9_40` |
| p. 343 | The rent decreases with the belief | `MixedModel.claim_9_rent_decreasing` |
| p. 344 | The agent's best response | `MixedModel.claim_9_effort_response` |
| Proposition 9.4 | The equilibrium | `MixedModel.proposition_9_4`, `MixedModel.holdUpEq_iff` |
| p. 344, footnote 16 | Under-investment relative to Section 7.3.3 | `MixedModel.claim_9_under_investment`, `MixedModel.claim_9_under_investment_instance`, `MixedModel.claim_9_under_investment_printed_false` |
| pp. 344-345, footnote 17 | Ex post Nash bargaining | `MixedModel.claim_9_bargained_shares` |
| (9.41) | The agent's private incentive to invest | `MixedModel.equation_9_41` |
| Proposition 9.5 | Under-investment | `MixedModel.proposition_9_5`, `MixedModel.underInvestment_instance` |
| Remark, p. 345 | The agent has all the bargaining power | `MixedModel.claim_9_residual_agent` |
| (9.42), pp. 345-346 | A status quo contract that is renegotiated | `MixedModel.equation_9_42`, `MixedModel.claim_9_status_quo` |
| p. 346 | The principal's own investment | `MixedModel.claim_9_principal_investment_printed_false` |
| p. 346 | Literature on hold-up | not formalised: survey |

## 9.6.1 Menu of Linear Contracts under Adverse Selection (pp. 346-350)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 346 | The model with the cost `θ c(q)` and the second best | `LinearMenuModel`, `LinearMenuModel.claim_9_second_best` |
| (9.43) | Second-best output | `LinearMenuModel.equation_9_43` |
| (9.44) | Rent | `LinearMenuModel.equation_9_44` |
| (9.45), (9.46), footnote 20 | The nonlinear schedule and its slope | `LinearMenuModel.schedule_facts`, `LinearMenuModel.claim_9_tariff` |
| Footnote 21 | A few linear contracts are almost enough | not formalised: cited result |
| (9.47) | `T''` | `equation_9_47` |
| (9.48) | Slope of the second-best output | `equation_9_48` |
| (9.49) | Sign of `T''` | `equation_9_49` |
| Figure 9.5, p. 348 | Convexity of the schedule | `LinearMenuModel.claim_9_schedule_convex` |
| (9.50) | The tangents | `LinearMenuModel.tangent`, `LinearMenuModel.tangent_below` |
| Proposition 9.6 | The menu of linear contracts implements the second best | `LinearMenuModel.proposition_9_6`, `LinearMenuModel.claim_9_tangent_menu`, `linearMenuExample_facts` |
| (9.51), (9.52) | First-order conditions of the agent | `equation_9_51_52` |
| (9.53) | Hessian | `equation_9_53`, `equation_9_53_printed_false`, `claim_9_hessian_condition` |
| Remark, p. 350 | Noise in the observation of output | `claim_9_noise` |
| p. 350 | Literature on linear contracts | not formalised: survey |

## 9.6.2 Linear Sharing Rules and Moral Hazard (pp. 350-355)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 350, Figure 9.6 | The model: effort in each period, payment at the end | `StaticEffort`, `StaticEffort.Feasible`, `StaticEffort.payoff`, `binaryEffort` |
| (9.54) | Expected utility over histories | `StaticEffort.equation_9_54`, `StaticEffort.expect_eq_sum` |
| (9.55) | Recursion of the value function | `StaticEffort.equation_9_55`, `StaticEffort.equation_9_55_printed_false` |
| (9.56)-(9.58) | Each node is a static problem | `StaticEffort.node`, `binaryEffort_static` |
| p. 352 | Translation of the static contract by the outside option | `StaticEffort.static_translation` |
| p. 352, (P) | The principal's program | `claim_9_program` |
| Proposition 9.7 | The optimal transfer counts successes | `proposition_9_7`, `proposition_9_7_instance` |
| p. 352-353 | More periods and more outcomes | `proposition_9_7_general`, `StaticEffort.repeated_optimal`, `StaticEffort.repeated_cost` |
| (9.59) | The rule is linear in aggregate output | `equation_9_59`, `claim_9_fixed_fee` |
| (9.60) | The Brownian model at the final date | `equation_9_60`, `equation_9_60_printed_false` |
| p. 353 | Optimality of linear contracts among all contracts in continuous time | not formalised: cited by the book from Holmström and Milgrom (1987) |
| (9.61) | Certainty equivalent of a linear contract | `equation_9_61` |
| p. 354 | Effort `e = b`, fixed fee | `claim_9_effort_choice`, `claim_9_zero_wealth` |
| (9.62) | The principal's payoff | `equation_9_62` |
| (9.63) | The optimal linear contract, comparative statics | `equation_9_63`, `claim_9_normal_statics` |
| pp. 354-355 | Literature on linearity | not formalised: survey |

## 9.7 Limits in the Action Space (pp. 355-359)

| Source | Claim | Lean |
| --- | --- | --- |
| (9.64) | One unit without signals: which types to serve | `equation_9_64` |
| p. 355 | Signalling costs and their assumptions | `SignalModel`, `SignalModel.claim_9_signal_cost`, `SignalModel.claim_9_assumptions_inconsistent` |
| (9.65)-(9.68) | Constraints | `SignalModel.Feasible`, `SignalModel.equation_9_66` |
| (9.69) | `s̄ ≥ s̲` | `SignalModel.equation_9_69` |
| p. 356, (P), (P'), (9.70) | The optimal contract with signals | `SignalModel.claim_9_signal_optimal`, `SignalModel.signal_existsUnique` |
| p. 356 | Countervailing incentives | `SignalModel.claim_9_countervailing` |
| (9.71) | The signal of the inefficient type | `SignalModel.equation_9_71`, `SignalModel.equation_9_71_printed_false`, `SignalModel.claim_9_inada_printed_false` |
| (9.72), (9.73) | When both types are served | `SignalModel.equation_9_72_73` |
| instance | `c(s, θH) = s²/2`, `c(s, θL) = s + s²/2` | `SignalModel.signalExample`, `SignalModel.signalExample_facts` |
| p. 357 | Literature on signals and falsification | not formalised: survey |
| pp. 357-358 | Output and cost both observed: the first best | `CostModel.claim_9_both_observed` |
| (9.74)-(9.77) | Constraints when the cost is observed | `CostModel.Feasible`, `CostModel.claim_9_equal_rents` |
| p. 358 | The first best without rents | `CostModel.claim_9_cost_observation` |
| (9.78)-(9.81) | First-order conditions | `CostFn.outputFor_deriv`, `CostModel.equation_9_78_81` |
| p. 358 | Comparison with contracts on output | `claim_9_cost_beats_output` |
| p. 359 | Literature on input and output regulation | not formalised: survey |

## 9.8 Limits to Rational Behavior (pp. 359-362)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 359 | General remarks on bounded rationality | not formalised: verbal |
| p. 359 | The distribution of errors | `ErrorLaw`, `uniformError` |
| (9.82) | The choice with an error | `equation_9_82`, `slack` |
| p. 359 | The inefficient agent makes no error | `claim_9_inefficient_no_error` |
| Footnote 25 | The efficient agent's participation constraint | `footnote_9_25` |
| (9.83), (P), (P') | The program and its reduced form | `TrembleFeasible`, `trembleValue`, `trembleValue_eq` |
| Proposition 9.8, (9.84) | The optimal contract | `proposition_9_8`, `proposition_9_8_exists`, `proposition_9_8_instance` |
| Proposition 9.8, (9.85) | The optimal slack | `equation_9_85`, `claim_9_trembling_interior`, `claim_9_trembling_corner`, `claim_9_uniform_slack` |
| p. 360 | The slack is positive | `claim_9_slack_sign`, `claim_9_mistakeLoss_pos`, `proposition_9_8_printed_false` |
| p. 360 | The distortion is smaller than without mistakes | `claim_9_trembling_distortion`, `claim_9_trembling_printed_false` |
| p. 360, Remark | Similarity with Section 3.5 | not formalised: verbal |
| (9.86)-(9.91) | An ordered menu with three types | `OrderedMenu`, `OrderedMenu.satisficingMenu` |
| p. 361, footnote 26 | A satisficing agent finds his best contract | `SearchPath`, `OrderedMenu.claim_9_single_peaked`, `OrderedMenu.claim_9_satisficing` |
| p. 361 | The computation with `C(q, θ) = θ q` | `claim_9_tatonnement_linear` |
| p. 361 | Without the Spence-Mirrlees condition the agent may get stuck | `claim_9_satisficing_stuck` |
| p. 361 | Bunching to avoid temporary inefficiencies; group decisions | not formalised: verbal, no model of the cost of search is given |
| 9.8.3, p. 362 | Costly communication and complexity | not formalised: verbal and survey |

## 9.9 Endogenous Information Structures (pp. 362-363)

| Source | Claim | Lean |
| --- | --- | --- |
| Figure 9.7 | The game | `LearningPlan`, `LearningContract`, `LearningFeasible` |
| (9.92) | When it is efficient to learn | `equation_9_92`, `claim_9_information_value` |
| p. 363 | The schedule `t(q) = S(q) - T` gives the efficient incentive to learn | `claim_9_residual_schedule` |
| p. 363 | The optimal fees | `claim_9_information_gathering`, `claim_9_information_optimal` |
| p. 363 | `S'(q̃) = E(θ)` | `qMean_spec`, `claim_9_uninformed_output` |
| p. 363 | Literature on information gathering | not formalised: survey |
