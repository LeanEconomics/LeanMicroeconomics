# Source map: Dynamics under full commitment (Chapter 8)

Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001, Chapter 8 (pp. 289-320). Lean names are relative to `Incentives.FullCommitment`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 8.1 Introduction (pp. 289-292)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 289-290 | Examples and motivation; commitment (footnote 2) | Not formalised: verbal. Commitment is the timing of all models below |
| p. 290 | Permanent shocks: the optimal long-term contract replicates the static one; the type is reported once | `DynModel.proposition_8_1`, `DynModel.proposition_8_1_attained`, `DynModel.claim_8_revelation` |
| Footnote 3 (pp. 290-291) | One initial effort with a permanent output: a static contract with the discounted sum of returns | `footnote_8_3` |
| p. 291 | Correlated shocks: past reports are signals and the optimum is no longer a replica | `DynModel.proposition_8_2`, `DynModel.claim_8_relax` |
| p. 291 | Correlated outputs under moral hazard: past performance is used in later compensation | `claim_8_correlated_outputs` |
| p. 292 | Independent shocks: smoothing of the cost of incentives | `equation_8_36`, `proposition_8_3` |
| Footnote 4 (p. 292) | Smoothing with adverse selection, ex ante contracting and risk aversion | Not formalised: a remark without a model |

## 8.2.1 Perfect Correlation of Types (pp. 293-295)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 293, Figure 8.1 | Model, tariffs that depend on the past, timing | `DynModel`, `Mechanism`, `Play`, `DynModel.utility`, `profit`, `perfect` |
| p. 293 | The revelation principle with commitment; only the aggregate transfer matters | `DynModel.claim_8_revelation`, `DynModel.equilibrium_of_truth`, `DynModel.claim_8_rent_timing` |
| (8.1)-(8.4) | Incentive and participation constraints in rents | `DynModel.equation_8_1_8_2`; (8.3)-(8.4) are `DynModel.Interim` |
| Proposition 8.1 | Twice the static optimum, against all mechanisms; existence | `DynModel.proposition_8_1`, `DynModel.proposition_8_1_attained`, `DynModel.value81_eq`; instance `DynModel.perfect_instance` |
| (8.5) | `S'(q̄) = θ̄ + ν/(1 - ν) Δθ` | `DynModel.equation_8_5` |
| p. 293 | The optimum as a pair of nonlinear tariffs | `DynModel.claim_8_repeated_tariff` |
| Remark 1 (p. 295) | The timing of the rents is not determined | `DynModel.claim_8_rent_timing` |
| Remark 2 (p. 295) | Participation in each period: same outputs; the distribution of the rents | `DynModel.claim_8_remark_2`, `DynModel.claim_8_remark_2_attained`; false as printed: `DynModel.claim_8_remark_2_printed_false` |
| p. 295 | The role of commitment | `DynModel.claim_8_commitment` |
| p. 295 | Literature | Not formalised: references |

## 8.2.2 Independent Types (pp. 296-297)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 296, Figure 8.2 | Outputs `q̄₁ = q̄SB`, `q̄₂ = q̄*`, expected rent `ν Δθ q̄₁` | `DynModel.claim_8_independent`, `DynModel.claim_8_independent_attained` |
| Remark (p. 296) | The same result when the agent may leave before period 2 | `DynModel.claim_8_independent_attained` |
| p. 297 | Infinite risk aversion with independent types | `DynModel.proposition_8_2`, `DynModel.claim_8_average_marginal_surplus` |

## 8.2.3 Correlated Types (pp. 297-301)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 297 | Direct mechanisms with sequential reports | `DynModel.claim_8_revelation` |
| (8.6) | Infinite risk aversion below zero wealth | `DynModel.EveryPeriod`, `DynModel.RiskAverseEquilibrium` |
| Footnote 5 (p. 297) | The same constraints with contracting after `θ₁` and no commitment to stay | `DynModel.EveryPeriod`: payoffs are nonnegative in every period and state |
| (8.7)-(8.9) | Period-2 constraints and profit | `DynModel.equation_8_9`; they need not bind: `DynModel.claim_8_period2_rents` |
| (8.10)-(8.13) | Period-1 constraints | `DynModel.equation_8_10_8_13` |
| p. 299 | (8.11) is not relevant | `DynModel.claim_8_11_slack`, `DynModel.claim_8_11_iff`, `DynModel.claim_8_11_necessary`; it can be relevant: `DynModel.claim_8_11_can_bind` |
| Proposition 8.2 | The optimal long-term contract | `DynModel.proposition_8_2`, `DynModel.proposition_8_2_attained`, `DynModel.proposition_8_2_condition`; instance `DynModel.proposition_8_2_instance` |
| (8.14)-(8.15) | Outputs of the inefficient type | `DynModel.equation_8_14_8_15` |
| (8.16) | The expected rent | `DynModel.equation_8_16`; false as printed: `DynModel.equation_8_16_printed_false` |
| p. 300 | The condition on the first-period rent, `U̲₁` | `DynModel.rent1_nonneg_iff`, `DynModel.proposition_8_2_condition` |
| Footnote 6 (p. 300) | The condition holds for small `δ` | `DynModel.footnote_8_6` |
| p. 300 | Independent draws; perfect correlation | `DynModel.claim_8_average_marginal_surplus`, `DynModel.claim_8_perfect_limit` |
| p. 300 | Changing the outputs of period 2 relaxes (8.10) | `DynModel.claim_8_relax` |
| pp. 300-301 | Literature | Not formalised: references |

## 8.3 A Digression on Non-Commitment (p. 301)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 301 | With correlated types the optimum may fail to be renegotiation-proof | `DynModel.claim_8_commitment` for perfect correlation; the rest is verbal and refers to Chapter 9 |

## 8.4.1-8.4.2 Moral Hazard: The Optimal Long-Term Contract (pp. 301-307)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 301-302, Figure 8.3 | Model: six transfers, efforts that depend on the first output | `Long`, `Plan`, `agentValue`, `IncentiveFeasible`, `IsOptimal` |
| p. 302 | "Effort is extremely valuable" | `claim_8_effort_valuable` |
| Remark (p. 302) | Comparison with the multi-task model | Not formalised: a comparison |
| (8.17)-(8.19) | Incentive and participation constraints, all deviations | `equation_8_17_8_18`, `levelFeasible_iff` |
| Problem (P) | Existence and uniqueness of the optimum | `existsUnique_optimal`, `isOptimal_iff_level` |
| (8.20)-(8.24) | The continuation contract and its value | `equation_8_21_8_24` |
| (P'), (8.25)-(8.26) | The recursive program is equivalent to (P); both constraints bind | `claim_8_recursive`, `claim_8_binding` |
| (8.27)-(8.35) | First-order conditions and multipliers | `equation_8_27_8_35` |
| (8.36) | The martingale property | `equation_8_36` |
| p. 306 | The comparison of promises deduced from (8.33) | False as printed: `claim_8_33_printed_false` |
| p. 306 | Memory; payments and continuations covary | `claim_8_memory`, `claim_8_covary` |
| Footnote 7 (p. 306) | `C₂'` is increasing | `footnote_8_7` |
| Proposition 8.3 | Memory and the martingale property | `proposition_8_3`, `proposition_8_3_univ` |
| (8.37)-(8.42) | The quadratic example | `equation_8_37_8_42` |
| p. 307 | Lower first-period incentives by the factor `1/(1 + δ)`; compensation shifts with the past | `equation_8_37_8_42`, `smoothed_spec` |
| p. 307 | Literature | Not formalised: references |

## 8.4.3 Renegotiation-Proofness (p. 307)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 307 | The optimal contract is sequentially optimal and renegotiation-proof | `claim_8_sequential` |

## 8.4.4 Reneging on the Contract (pp. 308-310)

| Source | Claim | Lean |
| --- | --- | --- |
| (8.43) | An agent who may leave: nonnegative promises | `equation_8_43` |
| p. 308 | The optimum with commitment violates (8.43); (8.43) binds after a low output | `claim_8_reneging_violated`, `claim_8_reneging_binds` |
| p. 308 | The continuation after a low output is the static contract | `renege_recursive`, `claim_8_reneging_binds` |
| (8.44)-(8.49) | Constraints, first-order conditions, martingale property after a success, `λ > 0` | `equation_8_46_8_49` |
| (8.50), p. 309 | The quadratic solution | `claim_8_renege_formulas` |
| Proposition 8.4 | Comparison with full commitment | `proposition_8_4`; instance `proposition_8_4_instance` |
| Footnote 8 (p. 310) | More general models | Not formalised: a remark without a model |

## 8.4.5 Saving (pp. 310-313)

| Source | Claim | Lean |
| --- | --- | --- |
| (8.51) | The agent wants to save under the optimal contract | `equation_8_51` |
| (8.52) | The optimal saving; it is deterministic | `equation_8_52` |
| (8.53)-(8.54) | Saving-proof contracts are without loss of generality | `equation_8_53_8_54` |
| (8.55) | The martingale property of `1/h'` | `equation_8_55` |
| p. 312 | Saving raises the cost of effort | `claim_8_saving_cost` |
| (8.56) | No joint deviation in saving and effort | `savingProof_iff` |
| p. 312 | `s₀* > 0` | `claim_8_double_deviation` |
| p. 312 | The incentive constraint of period 2 is slack | `claim_8_slack`; false as printed: `claim_8_slack_printed_false` |
| pp. 312-313 | Not sequentially optimal | `claim_8_saving_not_sequential` |
| p. 313 | The design of the optimal contract with saving | Not formalised: the book refers to the literature and states no result |

## 8.4.6 Infinitely Repeated Relationship (pp. 313-319)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 313 | The problem over all periods, with contracts and strategies that depend on the whole history | `LongRun`, `LongRun.Feasible`, `LongRun.IsOptimal` |
| Problem (P), (8.57)-(8.58) | The recursive program: necessary conditions, one-shot deviations, equivalence with the sequence problem | `LongRun.equation_8_57`, `LongRun.equation_8_58`, `LongRun.implements_of_oneShot`, `LongRun.minCost_bellman`, `LongRun.minCost_attains` |
| p. 313, footnote 10 | The Markov property | `LongRun.claim_8_markov_general`, `claim_8_markov` |
| Footnote 12 (p. 314) | The value function exists and is concave | `LongRun.exists_least`, `LongRun.claim_8_value_concave` |
| (8.59)-(8.65) | First-order conditions and multipliers | `LongRun.equation_8_59_8_66`, `LongRun.equation_8_59_8_66_general`; instances `equation_8_59_8_66_quadratic`, `LongRun.equation_8_59_8_66_instance` |
| p. 315 | The participation constraint binds | `LongRun.claim_8_participation_binds`, `equation_8_73` |
| p. 315 | Memory: `ū > u̲` and `Ū > U̲` | `LongRun.equation_8_59_8_66_general`, `equation_8_66_8_68` |
| p. 315 | The envelope theorem | `LongRun.envelope` |
| (8.66)-(8.68) | The martingale property and the quadratic case | `LongRun.equation_8_59_8_66`, `equation_8_66_8_68` |
| (8.69)-(8.72) | The optimal policy, unique | `optimalLevels`, `shock`, `optimalContract`, `equation_8_73` |
| (8.73) and `α`, `β`, `γ` | The value function | `equation_8_73`; false as printed: `equation_8_73_printed_false`, `equation_8_73_display_printed_false` |
| p. 315 | `h` quadratic "where increasing" and any promise in ℝ | Not compatible: `claim_8_range_printed_false` |
| (8.74) | The value per period | `equation_8_74`; the first best: `claim_8_first_best` |
| p. 316 | Uniform convergence | `proposition_8_5`; false over all promises: `claim_8_uniform_printed_false` |
| Proposition 8.5 | Convergence to the first best | `proposition_8_5`, `proposition_8_5_utility`, `proposition_8_5_quadratic`, `proposition_8_5_free_effort` |
| p. 317 | The risk of a period vanishes | `claim_8_vanishing_risk` |
| p. 317 | The expected promise is always zero | `claim_8_expected_promise` |
| Figure 8.4 (p. 318) | Promises up to period 3 | `figure_8_4` |
| p. 318 | `U(hᵢ) = Uᵢ(n)` | `claim_8_state_count` |
| p. 318 | The binomial probability | `claim_8_binomial`; false as printed: `claim_8_binomial_printed_false` |
| (8.75)-(8.76) | The transfers | `equation_8_75_8_76` |
| p. 319 | The central limit theorem for promises | `claim_8_clt` |
| p. 319 | Limit distributions of the transfers | False: `claim_8_transfers_printed_false` |
| p. 319 | Literature on repeated agency and repeated games | Not formalised: references |

## 8.5 Application: The Dynamics of Insurance Contracts (p. 319)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 319 | Section heading only | Nothing to formalise: the draft has no text |

## Appendix 8.1 (p. 320)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 320 | The best period without effort | `claim_8_no_effort_best`: the promise is `U - ψ`, not `U` |
| (8.77) and its simplification | When high effort is better than one period without effort | `equation_8_77`, `appendix_8_1`; false as printed: `equation_8_77_printed_false` |
| p. 320, footnote 11 (p. 314) | Effort optimal in the static relationship is optimal in every period | False: `appendix_8_1_printed_false`, `claim_8_effort_not_always`; what remains true: `claim_8_free_effort_bound`, `proposition_8_5_free_effort` |
