# Source map: Incentive and participation constraints with adverse selection (Chapter 3)

Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001, Chapter 3 (pp. 91-146). Lean names are relative to `Incentives.ParticipationConstraints`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 3.1 Introduction (pp. 91-94)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 91-94 | plan of the chapter: harder incentive constraints, harder participation constraints, constraints on transfers | not formalised (verbal; every claim announced is treated at its place below) |

## 3.2 More than two types (pp. 94-100)

| Source | Claim | Lean |
| --- | --- | --- |
| notation | names are relative to `Incentives.ParticipationConstraints` | `L`, `M`, `H` mark the types with a low, intermediate and high marginal cost; `θL`, `θM`, `θH` are the costs, `νL`, `νM`, `νH` the probabilities, `ThreeTypeModel.UL`, `ThreeTypeModel.UM`, `ThreeTypeModel.UH` the rents |
| p. 94 | the model: three equally spaced types | `ThreeTypeModel`, `TriMenu`; instances `ThreeTypeModel.sqrtThree` |
| (3.1)-(3.6), p. 94-95 | the six incentive constraints | `ThreeTypeModel.IC`; in rents `ThreeTypeModel.equation_3_1_6` |
| (3.7)-(3.10), p. 95 | derivation of (3.1) and (3.2) | `ThreeTypeModel.equation_3_1_6` |
| p. 95 | local and global constraints; local ones suffice | `ThreeTypeModel.claim_3_local_global` |
| (3.11), p. 95 | outputs are ordered | `ThreeTypeModel.equation_3_11` |
| (3.12), p. 96 | (3.1) and (3.3) imply (3.2) | `ThreeTypeModel.equation_3_12` |
| (3.13), (P), p. 96 | participation constraints, the principal's program | `ThreeTypeModel.Feasible`, `ThreeTypeModel.Optimal`; all nine constraints are kept |
| (P'), p. 96 | the reduced program | `ThreeTypeModel.claim_3_reduced_eq`, `ThreeTypeModel.claim_3_reducedProgram` |
| Proposition 3.1, p. 96-97 | the optimal contract with three types | `ThreeTypeModel.proposition_3_1_optimal_iff` (among all feasible menus), `ThreeTypeModel.proposition_3_1_existsUnique`, `ThreeTypeModel.proposition_3_1_binding`, `ThreeTypeModel.proposition_3_1_separating` with (3.14), (3.15), `ThreeTypeModel.proposition_3_1_bunching` with (3.16); the omitted case of equality is `ThreeTypeModel.proposition_3_1_boundary` |
| p. 97 | with separation the other incentive constraints hold strictly | `ThreeTypeModel.claim_3_neglected_strict` |
| p. 97 | the features hold for any number of types | `ManyTypeModel.claim_3_many_optimal_iff`, `ManyTypeModel.claim_3_many_exists`, `ManyTypeModel.claim_3_many_features`; instance `ManyTypeModel.sqrtMany` |
| p. 97 | bunching as non-responsiveness; none with two types | `ThreeTypeModel.proposition_3_1_bunching`; for two types see Proposition 2.1 of the previous project |
| Definition 3.1, (3.17), p. 97 | monotone hazard rate property | `ThreeTypeModel.MonotoneHazard`, `ThreeTypeModel.definition_3_1`; instance `ThreeTypeModel.sqrtThree_regimes` |
| p. 98 | virtual costs are ranked as true costs | `ThreeTypeModel.definition_3_1` |
| Remark, p. 98 | the property with n types | `ManyTypeModel.MonotoneHazard`, `ManyTypeModel.claim_3_many_hazard`, `ManyTypeModel.sqrtMany_hazard` |
| (3.18), p. 98 | Spence-Mirrlees condition | `AgentUtility`, `mrs`, `equation_3_18`, `equation_3_18_neg` |
| Figure 3.1, p. 98-99 | indifference curves of two types cross once | `AgentUtility.claim_3_single_crossing`, `AgentUtility.claim_3_single_crossing_neg` |
| p. 98 | local constraints imply global ones for any finite number of types | `Crosses`, `claim_3_finite_local_global` |
| p. 98 | the same for a continuum | `AgentUtility.claim_3_continuum_local_global` (Appendix 3.2) |
| p. 99 | `t - θ q` satisfies the condition | `linearUtility`, `linear_crosses` |
| Figure 3.2, p. 99-100 | with binding local upward constraints the others are slack | `ThreeTypeModel.claim_3_neglected_strict` |
| p. 100 | without the condition the analysis is intractable; literature | not formalised (verbal, surveyed papers) |

## 3.3 Multi-dimensional asymmetric information (pp. 100-107)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 101 | two goods, four types, correlation `ρ` | `TwoDimModel`, `BiMenu`, `TwoDimModel.corr`; instance `TwoDimModel.sqrtBi` |
| p. 101 | symmetry is without loss of generality | `TwoDimModel.proposition_3_2_optimal_iff` (optimality among asymmetric menus too) |
| (3.19)-(3.21), p. 101 | upward incentive constraints | `TwoDimModel.equation_3_19` |
| (3.22), p. 102 | participation constraint of the least efficient type | `TwoDimModel.Feasible`; binds by `TwoDimModel.proposition_3_2_common` |
| (3.23), (3.24), p. 102 | monotonicity of outputs | `TwoDimModel.equation_3_23`, `TwoDimModel.equation_3_24` |
| (3.25), (P'), p. 102 | the most efficient type's rent, the reduced program | `TwoDimModel.proposition_3_2_common` |
| (3.26), p. 102 | no distortion for low-cost goods | `TwoDimModel.proposition_3_2_common` |
| (3.27), p. 102 | high-cost good of a mixed type | `TwoDimModel.proposition_3_2_weak` |
| (3.28), p. 102 | output of the least efficient type | corrected: `TwoDimModel.equation_3_28`; `TwoDimModel.equation_3_28_printed_false` |
| (3.29), p. 103 | the threshold for weak correlation, two forms | corrected: `TwoDimModel.Weak`, `TwoDimModel.equation_3_29`; `TwoDimModel.equation_3_29_printed_false` |
| p. 103 | independent types satisfy the condition | `TwoDimModel.claim_3_independent_weak` (also for negative correlation) |
| p. 103, Figure 3.3 | neglected constraints hold; only local constraints bind | `TwoDimModel.proposition_3_2_optimal_iff`, `TwoDimModel.claim_3_weak_local` |
| p. 103, Figure 3.4 | perfect correlation | `TwoDimModel.claim_3_perfect_correlation` |
| p. 104, Figure 3.5 | binding constraints with strong correlation | `TwoDimModel.proposition_3_2_strong` |
| (3.30), (3.31), p. 105 | the contradiction when `q̄ > q̂₁` is assumed | corrected: `TwoDimModel.equation_3_31` |
| (3.32), p. 105 | bunching with strong correlation | corrected: `TwoDimModel.equation_3_32`; `TwoDimModel.equation_3_29_printed_false` |
| p. 105 | analogy with the three-type and two-type models | `TwoDimModel.claim_3_strong_two_type`; the first analogy holds for (3.27) only, see the corrections |
| Proposition 3.2, p. 106 | weak and strong correlation | `TwoDimModel.proposition_3_2_optimal_iff`, `TwoDimModel.proposition_3_2_common`, `TwoDimModel.proposition_3_2_weak`, `TwoDimModel.proposition_3_2_strong`, `TwoDimModel.claim_3_bi_positive` |
| p. 106 | negative correlation, asymmetric distributions, other dimensions | negative correlation: `TwoDimModel.claim_3_independent_weak`; the rest is not formalised (no statement) |
| Example 1, p. 106 | unknown fixed cost, shut-down as a screening device | `claim_3_fixed_cost`, `claim_3_fixed_cost_shutdown` (known marginal cost) |
| Example 1, p. 106 | marginal and fixed cost both unknown (Baron-Myerson, Rochet) | not formalised (no solution is stated) |
| Example 2, p. 106 | unknown cost and demand | `RetailMenu`, `claim_3_retail_change`, `claim_3_retail_optimal_iff`; instance `retailModel` |
| Example 2, p. 106 | strong correlation gives an almost fixed quantity | `claim_3_retail_inflexible` |
| Section 3.3.3, p. 107 | with a continuum of two-dimensional types shut-down is always optimal | `ScreenTwo`, `claim_3_exclusion`, `claim_3_exclusion_not_optimal`; instance `claim_3_exclusion_instance` |
| Footnote 4, p. 107 | the argument fails for a discrete model | `TwoDimModel.claim_3_bi_positive` (all outputs are positive under the Inada condition) |
| p. 107 | literature: Armstrong, Rochet, Choné, ironing and sweeping, two-part tariffs | not formalised (surveyed papers, outside the scope of the book) |

## 3.4 Type-dependent participation constraints (pp. 108-121)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.33), (3.34), p. 108 | participation constraints with outside utility `U0` | `OutsideModel`, `OutsideModel.outside_optimal_iff` |
| Case 1, p. 108 | irrelevant outside opportunity | `OutsideModel.claim_3_case_1` |
| Case 2, p. 108-109, Figure 3.6 | the efficient type's two constraints bind | `OutsideModel.claim_3_case_2` |
| Case 3, p. 109 | both participation constraints bind | `OutsideModel.claim_3_case_3` |
| Case 4, p. 109-110, Figure 3.7 | the inefficient type's incentive constraint binds too | `OutsideModel.claim_3_case_4`, `OutsideModel.claim_3_case_4_range` |
| Case 5, (3.35), p. 110, Figure 3.8 | countervailing incentives | `OutsideModel.claim_3_case_5`, `OutsideModel.qCI_spec` |
| Figure 3.9, p. 111 | outputs as functions of `U0` | the five cases with `OutsideModel.claim_3_outside_exists`, `OutsideModel.claim_3_outside_transfers`; instance `OutsideModel.claim_3_five_cases_instance` |
| p. 112 | the inefficient type gets a positive rent for `U0 > Δθ q*` | false in Case 4: `OutsideModel.claim_3_case_4_rent_printed_false`; correct: `OutsideModel.claim_3_rent_positive_iff` |
| addition | for large `U0` it is better not to employ the efficient type | `OutsideModel.claim_3_exclude_efficient` |
| p. 112 | literature on type-dependent utilities | not formalised (surveyed papers) |
| (3.36), (3.37), p. 112 | state dependent fixed costs | `equation_3_36` |
| p. 113 | with three types an intermediate type may attract both neighbours, which gives pooling | `ThreeTypeModel.claim_3_countervailing_three_iff`, `ThreeTypeModel.claim_3_countervailing_pooling`; instance `ThreeTypeModel.claim_3_countervailing_pooling_instance` |
| p. 113 | Lewis-Sappington and Maggi-Rodriguez-Clare: curvature of the fixed cost with a continuum | not formalised (surveyed papers; no model is stated) |
| (3.38), (3.39), p. 113 | bypass | `bypassModel`, `claim_3_bypass_range`, `claim_3_bypass_no_countervailing`; instance `claim_3_bypass_instance` |
| p. 113 | the regimes as the network's efficiency deteriorates | the five cases for `bypassModel`, and `OutsideModel.claim_3_exclude_efficient` for the last regime |
| (3.40)-(3.49), p. 114 | downsizing the public sector, full costs | corrected: `equation_3_44` |
| p. 114 | when `U0` equals the difference of full costs | `claim_3_downsizing_reservation` |
| p. 115 | downsizing under complete information | `claim_3_downsizing_firstBest` |
| p. 115, Figure 3.10 | downsizing decreases under asymmetric information | `claim_3_downsizing_iff`, `claim_3_downsizing_exists`, `claim_3_downsizing_smaller`; instance `claim_3_downsizing_instance` |
| p. 116 | international trade: the first best | `claim_3_trade_case_3` (attained there under asymmetric information) |
| (3.50), p. 116 | public enterprise without outside option | `equation_3_50` |
| (3.51), (3.52), p. 116 | private enterprise with an outside option: Case 3 | `claim_3_trade_case_3` |
| p. 116-117 | the insurance model | `InsuranceModel`, `InsuranceMenu`, `InsuranceModel.claim_3_insurance_mrs` |
| (3.53)-(3.56), p. 117 | constraints, reservation utilities | `InsuranceModel.Feasible`, `InsuranceModel.claim_3_insurance_reservation` |
| p. 117, Figure 3.11 | full insurance under complete information, not incentive compatible | `InsuranceModel.claim_3_insurance_firstBest` |
| (3.57), (3.58), p. 118-119 | the program in utilities; its solution solves the full program | `InsuranceModel.claim_3_insurance_optimal_iff` |
| (3.59)-(3.62), p. 119 | first-order conditions and multipliers | corrected: `InsuranceModel.equation_3_59` |
| (3.63), (3.64), p. 119 | full insurance for the high risk; binding constraints | `InsuranceModel.sbMenu_utilities`, `InsuranceModel.sbMenu_feasible` |
| (3.65), p. 119 | the utility spread | `InsuranceModel.equation_3_65` |
| (3.66), p. 120 | partial insurance for the low risk | `InsuranceModel.equation_3_66` |
| Remark, (3.67), p. 120 | approximation for small `Δθ` | corrected: `InsuranceModel.equation_3_67`; `InsuranceModel.equation_3_67_printed_false`, `InsuranceModel.equation_3_67_instance` |
| (3.68), p. 120 | when the high-risk participation constraint is slack | `InsuranceModel.equation_3_68`, `InsuranceModel.claim_3_insurance_regimes` |
| p. 120 | when (3.68) fails | `InsuranceModel.claim_3_insurance_corner` |
| Figure 3.12, p. 121 | the optimal contracts | `InsuranceModel.claim_3_insurance_optimal_iff`, `InsuranceModel.sbMenu_feasible` |

## 3.5 Random participation constraints (pp. 121-123)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.69), (3.70), p. 121-122 | random reservation utility | `Noise`, `randomPayoff`; instance `rampCdf_noise` |
| Footnote 6 | the principal does not screen the reservation utility | a modelling assumption, built into `randomPayoff` |
| (3.71), (3.72), (P), p. 122 | constraints and program | `RandomFeasible` |
| p. 122 | `ε̄` small enough | made precise: `SmallNoise`, `claim_3_small_noise` |
| Proposition 3.3, (3.73), (3.74), p. 122-123 | the optimal contract | `proposition_3_3_optimal_iff`, `proposition_3_3_exists`, `proposition_3_3`; (3.74) for an interior rent only, `proposition_3_3_printed_false`; instances `random_example`, `claim_3_interior_instance` |
| p. 123 | probability of an efficient type conditionally on trade | corrected: `claim_3_posterior` |
| p. 123 | the output is at most `q̄SB` | `proposition_3_3` |
| p. 123 | convergence to the second best | `claim_3_random_limit` |
| p. 123 | positive rent of the inefficient type | `claim_3_positive_rent`; false in general: `claim_3_positive_rent_printed_false` |
| p. 123 | participation with probability below one | corrected: `claim_3_participation_lt_one`; `claim_3_interior_rent`, `claim_3_uniform_corner` |
| Footnote 7 | the surplus is positive under the Inada condition | `claim_3_small_noise`: at `q̄SB` the virtual surplus is positive whenever `q̄SB > 0` |
| p. 123 | Rochet and Stole: a continuum of types, competing principals | not formalised (surveyed paper, Volume III) |

## 3.6 Limited liability (pp. 124-127) and Appendix 3.3 (pp. 144-146)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.75), (3.76), p. 124 | limited liability on transfers | `LiabilityTransfers` |
| (3.77), (3.78), p. 124 | limited liability on rents | `LiabilityRents` |
| (3.79), (3.80), (P), p. 124-125 | incentive and ex ante participation constraints | the same definitions; footnote 8 is covered because both incentive constraints are kept |
| Proposition 3.4, (3.81), p. 125, 144 | limited liability on rents | `proposition_3_4_optimal_iff`, `proposition_3_4_first`, `proposition_3_4_second`, `proposition_3_4_third` |
| p. 126 | the ex ante rent `-ℓ + νΔθ q̄SB` | `proposition_3_4_third` |
| Remark, p. 126 | similarity with a risk-averse agent | not formalised (an analogy; compare Proposition 2.4 of the previous project) |
| Proposition 3.5, (3.82), (3.83), p. 126, 145-146 | limited liability on transfers | corrected threshold: `proposition_3_5_first`, `proposition_3_5_second`, `proposition_3_5_third`; `proposition_3_5_rent`; `proposition_3_5_printed_false` |
| (3.84), p. 126 | a higher output relaxes (3.76) | `equation_3_84` |
| p. 127 | bunching with a fixed payment equal to the expected cost | `proposition_3_5_third` |
| (3.140), (3.141), p. 144 | the constraints in rents | `LiabilityTransfers`, `equation_3_84` |
| Figures 3.14, 3.15, p. 145-146 | implementable rents | `proposition_3_5_first`, `proposition_3_5_second` |

## 3.7 Audit mechanisms (pp. 127-135)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 127 | the cost of audits | `AuditCost`; instance `auditCost_circle` |
| p. 128 | Revelation Principle with audits | `claim_3_audit_revelation` |
| (3.85), (3.86), p. 128 | incentive constraints | `AuditMechanism`, `AuditFeasible` |
| (3.87), (3.88), p. 128 | exogenous punishments | `Punishments.exogenous` |
| (3.89), (3.90), p. 128 | endogenous punishments | `Punishments.endogenous` |
| (3.91), (3.92), (P), p. 128-129 | participation constraints and program | `AuditFeasible`, `auditPayoff` |
| p. 129 | maximal punishments; no audit of the efficient type; (3.93) | `audit_exogenous`, `proposition_3_6_endogenous_optimal_iff`, `proposition_3_6_endogenous` |
| Proposition 3.6, (3.94), (3.96), p. 129-130 | exogenous punishments | `proposition_3_6_exogenous` |
| Proposition 3.6, (3.95), (3.97), p. 130 | endogenous punishments | `proposition_3_6_endogenous`, `proposition_3_6_endogenous_optimal_iff`; instance `claim_3_audit_instance` |
| p. 130 | audit changes the output only with endogenous punishments | `proposition_3_6_exogenous`, `proposition_3_6_endogenous` |
| p. 130-131 | exogenous punishments when (3.91) binds | `proposition_3_6_exogenous_binding` |
| Remark, p. 131 | the value of commitment | `claim_3_audit_commitment` |
| Remark, p. 131 | mixed strategy equilibrium without commitment | not formalised (left to Volume III by the book; the game is not specified) |
| p. 131 | literature on audits | not formalised (surveyed papers) |
| (3.98)-(3.100), p. 131-132 | financial contracting with costly state verification | `DebtContract`, `DebtFeasible`, `claim_3_financial_optimal_iff` |
| p. 132 | Gale and Hellwig: debt contracts with a continuum of profits | not formalised (surveyed paper; the model is not stated) |
| (3.101)-(3.106), p. 133-134 | the threat of termination | `RefinanceModel`, `RefinanceContract`, `RefinanceModel.Feasible` |
| p. 133 | the second period: repayment at most the low profit | `RefinanceModel.claim_3_last_period` |
| (P'), p. 134 | binding constraints and reduced program | `RefinanceModel.claim_3_termination_bound`; corrected: `RefinanceModel.claim_3_termination_binding` |
| (3.107), p. 134 | refinancing after a high profit only | `RefinanceModel.claim_3_termination_optimal_iff`; the other case is `RefinanceModel.claim_3_termination_refinance` |
| p. 134 | the lender's profit `V^SB` | corrected: `RefinanceModel.claim_3_termination_values`; `RefinanceModel.claim_3_termination_value_printed_false` |
| p. 135 | comparison with `V^FB` and with `2(θ - F)` | `RefinanceModel.claim_3_termination_firstBest`, `RefinanceModel.claim_3_termination_values` |

## 3.8 Redistributive concerns (pp. 135-138)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.108), (3.109), p. 135, footnote 11 | budget constraint | `equation_3_109`, `BudgetFeasible` |
| (3.110), (3.111), p. 136 | complete information | `claim_3_redistribution_firstBest` |
| (3.112), (3.113), p. 136 | incentive constraints; the first best violates the first | `RedistributionFeasible`, `claim_3_redistribution_violated` |
| (3.114)-(3.118), p. 137 | first-order conditions and multipliers | `equation_3_114` |
| Proposition 3.7, (3.119), p. 137 | downward distortion and positive wedge | `proposition_3_7` (footnote 12 is covered: both incentive constraints are kept) |
| Remark, (3.120), p. 138 | approximation for small `Δθ` | `equation_3_120`; instance `equation_3_120_instance` |
| p. 138 | taxation with a continuum of types: no distortion at both ends, marginal tax rates | not formalised (surveyed papers; the book treats the topic in Chapter 7) |

## Appendix 3.1: Bunching with a continuum of types (pp. 139-141)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.121)-(3.123), (P), p. 139 | the program | the framework of Appendix 2.1, `RentExtraction.ScreenFeasible`; `Schedule` |
| (3.124)-(3.126), (P'), p. 139 | control problem and Hamiltonian | the objective is `virtualValue`; the multiplier is `ironMultiplier` |
| p. 139 | the optimal contract | `claim_3_ironing_optimal_iff`, `claim_3_ironing_exists`, `claim_3_ironing_unique` (measurable positive density, all feasible mechanisms) |
| (3.127), p. 139 | derivative of the multiplier | corrected sign: `equation_3_127` |
| p. 139 | `μ ≥ 0`, and `μ = 0` where output is not constant | `claim_3_multiplier`; necessary and sufficient: `claim_3_pontryagin_iff` |
| (3.128), p. 140 | second best where monotonicity does not bind | `equation_3_128`; with a monotone hazard rate `claim_3_ironing_no_bunching` |
| (3.129), p. 140 | the average condition on a bunching interval | `equation_3_129` |
| (3.130), p. 140 | the output of a bunching interval | `equation_3_130` |
| (3.131), p. 140 | after integration by parts | `equation_3_131` |
| p. 140 | the three equations for the interval and its output | `claim_3_bunching_ends`, `claim_3_bunching_boundary` |
| Figure 3.13, p. 141 | an example of bunching | `claim_3_bunching`, `claim_3_bunching_example` |
| p. 141 | Guesnerie and Laffont: more general solutions | not formalised (surveyed paper); any number of bunching intervals is covered by `claim_3_ironing_optimal_iff` |

## Appendix 3.2: The Spence-Mirrlees conditions (pp. 142-143)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.132), p. 142 | local incentive compatibility | `AgentUtility.equation_3_132` |
| (3.133), p. 142 | local second-order condition | `equation_3_133` |
| (3.134), (3.135), p. 142 | the same with the Spence-Mirrlees condition: `q̇ ≥ 0` | `equation_3_134` |
| (3.136)-(3.138), p. 142 | global incentive compatibility as an integral | `AgentUtility.equation_3_138` |
| (3.139), p. 143 | local implies global | `AgentUtility.claim_3_continuum_local_global`; instance `claim_3_continuum_instance` |
| Remark, p. 143 | the condition is needed at all pairs of types | `AgentUtility.claim_3_continuum_local_global` assumes it at every `(q, t, θ)` |
| p. 143 | models linear in the type | `claim_3_linear_spence_mirrlees` |
