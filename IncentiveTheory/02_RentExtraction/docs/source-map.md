# Source map: The rent extraction-efficiency trade-off (Chapter 2)

Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001, Chapter 2 (pp. 37-90). Lean names are relative to `Incentives.RentExtraction`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 2.1 Introduction (pp. 37-40)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 37-40 | the delegation problem, adverse selection, plan of the chapter | not formalised (verbal) |

## 2.2 The basic model (pp. 40-41)

| Source | Claim | Lean |
| --- | --- | --- |
| notation | names are relative to `Incentives.RentExtraction` | `θL` is the efficient and `θH` the inefficient type of the basic model; `qL`, `qH` are the first-best outputs, `qSB` is the inefficient type's second-best output |
| p. 40 | surplus `S` with `S' > 0`, `S'' < 0`, `S(0) = 0` | `SurplusFn`, `ConcaveFn`; instances `sqrtSurplus` (Inada), `satSurplus` |
| (2.1), (2.2) | two types with linear costs, probability `ν` | `BasicModel`, `BasicModel.Δθ`; instances `BasicModel.sqrtModel`, `BasicModel.satModel`. The fixed cost `F` appears in `BasicModel.claim_2_W_order` and `BasicModel.equation_2_32` |
| (2.3), p. 41 | allocations `(q, t)`, `q ≥ 0` | `Menu`, `Menu.Feasible` with outputs in `Set.Ici 0` |
| Figure 2.1 | timing | not formalised (a picture; interim contracting is the use of ex post participation constraints) |

## 2.3 The complete information optimal contract (pp. 41-44)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.4) | `S'(q*) = θL` | `BasicModel.equation_2_4`, `BasicModel.qL`, `BasicModel.qL_spec` |
| (2.5) | `S'(q̄*) = θH` | `BasicModel.equation_2_5`, `BasicModel.qH`, `BasicModel.qH_spec` |
| p. 42 | `W* ≥ W̄*` | `BasicModel.claim_2_W_order` |
| (2.6) | trade with the inefficient type is valuable | `BasicModel.equation_2_6` (automatic when `F = 0`) |
| p. 42 | `q* > q̄*` | `BasicModel.claim_2_firstBest_order`, `BasicModel.qH_lt_qL` |
| (2.7), (2.8), p. 43 | participation; the complete information contracts; delegation is costless | `BasicModel.claim_2_completeInformation` |
| Figures 2.2, 2.3 | indifference curves, single crossing | not formalised as pictures; single crossing is `Program.implementable_iff` and `CostModel.spenceMirrlees_of_partial` |
| Remark, p. 44 | `t*` can be larger or smaller than `t̄*` | `BasicModel.claim_2_transfer_order` |

## 2.4 Incentive feasible menus (pp. 44-47)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 44-45 | the complete information contracts are not incentive compatible | `BasicModel.firstBestMenu`, `BasicModel.claim_2_firstBest_not_IC` |
| Definition 2.1, (2.9), (2.10) | incentive compatible menu | `Menu.IncentiveCompatible`, `BasicModel.definition_2_1` |
| Remark, p. 45; footnote 8 | interpretation; weak against strict preference | not formalised (verbal) |
| Definition 2.2, (2.11), (2.12) | incentive feasible menu | `BasicModel.IncentiveFeasible`, `BasicModel.definition_2_2` |
| p. 46 | bunching contracts | `BasicModel.claim_2_pooling` |
| (2.13), (2.14) | contracts with shut-down | `BasicModel.equation_2_13_14` |
| (2.15) | implementability: `q ≥ q̄` is necessary and sufficient | `BasicModel.equation_2_15`; general form `Program.implementable_iff` |

## 2.5 Information rents (pp. 47-48)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.16), (2.17) | no rents under complete information | `BasicModel.equation_2_16_17` |
| (2.18) | mimicking gives `Ū + Δθ q̄` | `BasicModel.equation_2_18` |

## 2.6 The optimization program (pp. 48-49)

| Source | Claim | Lean |
| --- | --- | --- |
| problem (P), p. 48 | expected payoff, optimal menu | `BasicModel.payoff`, `BasicModel.Optimal`, `IsBest` |
| p. 48 | change of variables from transfers to rents | `Menu.toRent`, `Menu.ofRent`, `Menu.isOptimal_iff`, `BasicModel.optimal_iff_rent` |
| (2.19) | expected efficiency minus expected rent | `BasicModel.equation_2_19` |
| footnote 10 | a planner with equal weights cares about efficiency only | immediate from `BasicModel.equation_2_19`: the principal's payoff plus the expected rent is the expected efficiency |
| (2.20)-(2.23) | the constraints in rents and outputs | `BasicModel.equation_2_20_23` |

## 2.7 The rent extraction-efficiency trade-off (pp. 49-54)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 49 | (2.22) is implied by (2.20) and (2.23) | `BasicModel.claim_2_participation_implied` |
| (2.24), (2.25) | the binding constraints | `BasicModel.equation_2_24_25`, `BasicModel.claim_2_binding`; general form `Program.optimal_common_iff` |
| problem (P'), p. 50 | the reduced program | `BasicModel.claim_2_reducedProgram` |
| (2.26) | no distortion for the efficient type | `BasicModel.equation_2_26` |
| (2.27) | marginal efficiency cost equals marginal rent | `BasicModel.equation_2_27` |
| Proposition 2.1, (2.28), (2.29) | the optimal menu, among all incentive feasible menus | `BasicModel.proposition_2_1`, `BasicModel.proposition_2_1_optimal_iff`, `BasicModel.proposition_2_1_existsUnique`, `BasicModel.proposition_2_1_foc`, `BasicModel.sbMenu`, `BasicModel.equation_2_28`, `BasicModel.claim_2_downward`; general form `Program.optimal_iff`; bridge to the MWG screening problem `BasicModel.optimal_iff_mwg` |
| p. 51 | the omitted incentive constraint holds | `BasicModel.claim_2_binding`, `Program.argMax_implementable` |
| Figure 2.4, pp. 51-52 | the rent needed to implement the first-best outputs | `BasicModel.claim_2_implement_firstBest` |
| p. 52, Figure 2.5 | a small reduction of `q̄` costs a second-order and saves a first-order amount | `BasicModel.claim_2_marginal_tradeoff` |
| 2.7.3, p. 53 | shut-down when (2.28) has no positive solution | `BasicModel.claim_2_shutdown`, `BasicModel.qSB_pos_iff` |
| (2.30), (2.31) | the comparison of the two menus | `BasicModel.equation_2_30_31` |
| Remark, p. 54 | the Inada condition excludes shut-down | `BasicModel.claim_2_inada`; what (2.31) needs: `BasicModel.claim_2_31_never`, `SurplusFn.sub_deriv_mul_pos`, `SurplusFn.sub_deriv_mul_strictMonoOn` |
| (2.32) | reservation utility `U0`, fixed cost `F` | `BasicModel.equation_2_32` |
| footnote 11 | shut-down for `ν` close to one, even under Inada | `BasicModel.footnote_2_11`, `BasicModel.footnote_2_11_limits` |
| p. 54 | the set of producing types as a choice variable | `BasicModel.equation_2_32` (menus `ExMenu` may exclude types) |

## 2.8 The theory of the firm (pp. 54-55)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 54 | the optimal contract does not maximise the value of trade | `BasicModel.claim_2_not_profit_max` |
| p. 55 | the allocation is incentive Pareto optimal | `BasicModel.claim_2_incentive_pareto` |
| p. 54-55 | X-inefficiency, transaction costs, vertical integration | not formalised (verbal) |

## 2.9 Marginal cost pricing (pp. 55-56)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.33) | price equals virtual marginal cost | `BasicModel.equation_2_33` |

## 2.10 The Revelation Principle (pp. 56-58)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 2.3 | direct revelation mechanism | `DirectMechanism` |
| Definition 2.4, (2.34), (2.35) | truthful mechanism | `Truthful`, `equation_2_34_35` |
| Definition 2.5, (2.36), footnote 14 | general mechanism, best messages | `Mechanism`, `BestResponse` |
| Proposition 2.2, (2.37), (2.38), Figure 2.6 | the Revelation Principle | `proposition_2_2`, `revelation_principle`, `truthful_iff_bestResponse` |
| p. 56 | more complex contracts do not help the principal | `claim_2_mechanisms_no_gain` |
| p. 58 | history of the principle | not formalised (references) |

## 2.11 A more general utility function (pp. 58-64)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 58 | cost `C(q, θ)` | `CostModel`, `CostModel.SpenceMirrlees`, `CostModel.ConvexRent`, `CostModel.spenceMirrlees_of_partial`, `CostModel.convexRent_of_partial`; instance `CostModel.quadraticCostModel` |
| (2.39)-(2.42) | the constraints | `CostModel.equation_2_39_42` |
| (2.43)-(2.45) | the constraints in rents, `Φ` | `CostModel.equation_2_43`, `CostModel.Φ`, `CostModel.Φ_strictMonoOn`, `CostModel.proposition_2_3_optimal_iff` |
| Proposition 2.3, (2.46)-(2.48) | the optimal menu | `CostModel.proposition_2_3`, `CostModel.proposition_2_3_optimal_iff`, `CostModel.proposition_2_3_existsUnique`, `CostModel.proposition_2_3_foc` |
| (2.49), (2.50), footnote 15 | the neglected constraint | `CostModel.equation_2_50` |
| Remark, p. 61 | `C_qθ < 0`: upward distortion | `CostModel.remark_2_3_reverse`; instance `CostModel.reverseCostModel` |
| 2.11.2, p. 61 | common values, `S_qθ > 1`, non-responsiveness | `CommonModel`, `CommonModel.Steep`, `CommonModel.steep_of_partial`, `CommonModel.claim_2_firstBest_reversed`; instance `commonExample` |
| (2.51), p. 61 | screening or pooling | `CommonModel.equation_2_51`, `CommonModel.claim_2_nonresponsive_optimal`, `CommonModel.claim_2_small_ν` |
| p. 62 | the contracts `C` and `D` of Figure 2.7 | `CommonModel.claim_2_contract_C`, `CommonModel.claim_2_contract_D` |
| (2.52), (2.53), (2.55) | the best pooling contract | `CommonModel.equation_2_55` |
| (2.54), p. 63 | its first-order condition; `q^p < q̄*` | `CommonModel.equation_2_54`, `CommonModel.equation_2_54_lt` |
| p. 63, Figure 2.7 | position of `E` relative to `D` | `CommonModel.claim_2_pool_position` (corrected) |
| 2.11.3, p. 63 | several outputs | `claim_2_multi_optimal_iff`, `claim_2_multi_exists`, `claim_2_multi_unique` |
| (2.56)-(2.58) | first-order conditions | `equation_2_56`, `equation_2_57`, `equation_2_58` |
| p. 64 | components can be distorted upwards; (2.59) can hold without monotonicity | `claim_2_multi_example` |
| (2.59) | implementable pairs of output vectors | `equation_2_59` |
| p. 64 | Spence-Mirrlees for each good and monotonicity suffice | `claim_2_multi_monotone` |

## 2.12 Ex ante versus ex post participation constraints (pp. 64-69)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.60) | ex ante participation | `exAnte`, `BasicModel.ExAnteFeasible` |
| 2.12.1, p. 65 | the first best is attained | `BasicModel.claim_2_exAnte_optimal_iff`; general form `Program.optimal_exAnte_iff` |
| (2.61) | an optimal rent profile | `BasicModel.equation_2_61` |
| p. 65, footnote 18 | inefficiency under non-responsiveness | `CommonModel.claim_2_exAnte_nonresponsive` |
| (2.62), (2.63) | selling the firm; the price `T` | `BasicModel.equation_2_62_63` |
| 2.12.2, (2.64) | a risk-averse agent | `UtilityFn`, `BasicModel.exAnteU` |
| Proposition 2.4, (2.65) | the optimal menu | `BasicModel.proposition_2_4`, `BasicModel.proposition_2_4_optimal_iff`, `BasicModel.proposition_2_4_existsUnique` |
| footnote 21 | interim contracting: risk aversion is irrelevant | `BasicModel.footnote_2_21` |
| (2.66) | constant absolute risk aversion | `BasicModel.equation_2_66` (corrected), `BasicModel.equation_2_66_printed_false` |
| (2.67), (2.68) | the ex post rents | `BasicModel.equation_2_67_68` |
| p. 67 | output decreases with risk aversion; the limit `r → 0` | `BasicModel.claim_2_cara_decreasing`, `BasicModel.claim_2_cara_limit_zero` |
| p. 67 | the limit `r → ∞` and the infinitely risk-averse agent | `BasicModel.claim_2_cara_limit_top`, `BasicModel.claim_2_infinite_riskAversion`, `BasicModel.claim_2_riskAverse_above_qSB` |
| p. 68 | Salanié (1990), Laffont and Rochet (1998) | not formalised (references) |
| (2.69)-(2.72) | a risk-averse principal: the first-best rents | `BasicModel.equation_2_71_72` |
| (2.73), (2.74) | they are incentive compatible | `BasicModel.equation_2_73_74` |
| Proposition 2.5 | ex ante contracting implements the first best | `BasicModel.proposition_2_5`; general form `Program.optimal_riskAverse_iff` |
| p. 69 | the rents are those of (2.62), (2.63) | `BasicModel.claim_2_residual_claimant_rents` |
| (2.75), p. 69 | risk-averse principal, ex post participation | `BasicModel.equation_2_75`, `BasicModel.claim_2_interim_riskAverse_iff`, `BasicModel.claim_2_interim_riskAverse_existsUnique` |
| p. 69 | `V̄ < V`; the distortion is smaller than under risk neutrality | `BasicModel.claim_2_payoff_states`, `BasicModel.claim_2_interim_output_larger` |

## 2.13 Commitment (pp. 70-71)

| Source | Claim | Lean |
| --- | --- | --- |
| 2.13.1, p. 70 | renegotiation gains and their effect on incentives | `BasicModel.claim_2_renegotiation` |
| p. 70-71 | commitment through capacity; delegation of the output choice | not formalised (verbal) |
| 2.13.2, p. 71 | reneging by the principal | `BasicModel.claim_2_reneging` |

## 2.14 Stochastic mechanisms (pp. 71-74)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.76)-(2.79), p. 72 | the program; random mechanisms | `RandomFeasible`, `randomPayoff`, `IsLottery` |
| p. 72 | Jensen's argument | `claim_2_jensen`; `C_qqθ ≥ 0` gives `Φ` convex: `claim_2_convexRent` |
| p. 72 | the optimal mechanism is not stochastic | `claim_2_random_le`, `claim_2_random_optimal`, `claim_2_random_support`, `claim_2_convexRent_deterministic` |
| p. 72 | randomness of transfers is useless | `claim_2_random_transfers` |
| (2.80) | the reduced objective | `virtOf` |
| (2.81), Figure 2.8 | the feasible set is convex iff `Φ` is | `equation_2_81` |
| p. 73, (2.82) | ex ante randomisation | `claim_2_exante_randomization` |
| pp. 73-74, Figure 2.9 | ex post randomisation gives strictly more | false as printed: `claim_2_expost_randomization_printed_false`; it can help under common values: `claim_2_random_commonValues` |
| p. 74 | enforcement of random mechanisms; references | not formalised (verbal) |

## 2.15 Informative signals (pp. 75-78)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.83)-(2.86) | ex post verifiable signal | `SignalContract`, `BasicModel.SignalFeasible`, `claim_2_signal_determinant` |
| (2.87), footnote 25 | rents making the constraints bind, or incentive constraints strict | `BasicModel.equation_2_87` |
| p. 76 | the first best is attained; the uninformative case | `BasicModel.claim_2_signal_firstBest`, `BasicModel.claim_2_signal_uninformative`, `BasicModel.claim_2_signal_gain` |
| p. 76 | Farkas' lemma, many agents | not formalised (Volume II of the book) |
| (2.88), (2.89) | posteriors | `equation_2_88_89` |
| (2.90), (2.91) | outputs after each signal | `BasicModel.equation_2_90_91` |
| p. 77 | distortion after good and bad news | `BasicModel.claim_2_signal_distortion` |
| p. 77 | shut-down after `σ1` | `BasicModel.claim_2_signal_shutdown`; not under Inada: `BasicModel.claim_2_signal_no_shutdown` |
| p. 77 | the principal gains from information | `BasicModel.claim_2_signal_valuable` |
| (2.92) | the value `V(ν)` | `BasicModel.valueS` |
| (2.93) | the envelope theorem; `V` increases | `BasicModel.equation_2_93`, `BasicModel.claim_2_value_strictMono` |
| p. 77 | `q̄(ν)` decreases | `BasicModel.claim_2_qS_anti` |
| (2.94), (2.95) | derivative of the ex ante rent | `BasicModel.equation_2_94_95` |
| p. 78 | the rent for small and large `Δθ`, and at shut-down | `BasicModel.claim_2_rent_small`, `BasicModel.claim_2_rent_shutdown`, `claim_2_rent_sqrt`, `claim_2_rent_large_printed_false` |

## 2.16 Contract theory at work (pp. 78-84)

| Source | Claim | Lean |
| --- | --- | --- |
| 2.16.1, (2.96) | regulation (Baron-Myerson) | `BasicModel.equation_2_96`, `BasicModel.claim_2_regulation_weight` |
| 2.16.2, (2.97)-(2.100) | nonlinear pricing (Maskin-Riley) | `ValueModel`, `SaleMenu`, `ValueModel.Feasible`, `pricingModel`; instance `pricingExample` |
| p. 79 | the binding constraints | `ValueModel.claim_2_sale_binding`, `ValueModel.claim_2_sale_optimal_iff`, `ValueModel.claim_2_sale_existsUnique` |
| (2.101), (2.102) | the outputs | `equation_2_101_102`, `ValueModel.claim_2_sale_distortion`, `ValueModel.claim_2_sale_shutdown` |
| 2.16.3, (2.103)-(2.107) | quality (Mussa-Rosen) | `qualityModel`, `equation_2_107` |
| p. 81 | the spectrum of qualities is wider | `claim_2_quality_spectrum` |
| 2.16.4, (2.108)-(2.112) | financial contracts (Freixas-Laffont) | `equation_2_112` |
| 2.16.5, p. 82 | labour contracts, `V = v(t - ψ(l))` | `ValueModel.claim_2_labor_insured` |
| (2.113)-(2.116) | labour contracts with income effects: the first best | `LaborModel`, `LaborModel.claim_2_labor_firstBest`, `LaborModel.claim_2_labor_firstBest_exists` |
| (2.117), (2.118) | the first best violates (2.118) only | `LaborModel.claim_2_labor_firstBest_not_IC` |
| (2.119)-(2.121) | the second best | `LaborModel.claim_2_labor_secondBest`, `LaborModel.claim_2_labor_secondBest_exists` |
| p. 84 | `l̄ > l` and `V̄ > V` | `LaborModel.claim_2_labor_order` |
| (2.122) | the virtual shock exceeds the true one | `LaborModel.equation_2_122` |
| p. 84 | overemployment relative to `l̄*` | false as printed: `claim_2_overemployment_printed_false` |
| p. 84 | underemployment for more general preferences | not formalised (references; no model is given) |

## Appendix 2.1 The continuum of types (pp. 85-89)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.123)-(2.125), (2.132) | incentive constraints | `TypeIC`; the revelation principle for any type set is `revelation_principle` |
| (2.126) | output is nonincreasing | `equation_2_126` |
| p. 85 | differentiability almost everywhere, same points for `t` | `claim_2_ae_differentiable`, `claim_2_same_points` |
| (2.127), (2.128), (2.131) | local constraints are equivalent to global ones | `equation_2_128_131` |
| (2.129), (2.130) | second-order condition | `equation_2_130` |
| (2.133), (2.134) | the integral form | `equation_2_134` |
| (2.135), footnote 29 | `U' = -q` | `equation_2_135` |
| (2.136)-(2.138) | the principal's program | `ScreenFeasible`, `screenPayoff`, `equation_2_138` |
| (2.139), (2.140) | rents as integrals | `typeIC_iff` |
| (2.141), (2.142) | expected virtual surplus | `equation_2_142`, `integral_rent_eq` |
| (2.143) | the second-best output; optimality among all mechanisms; uniqueness | `equation_2_143`, `claim_2_continuum_optimal_iff`, `claim_2_continuum_unique`; instance `uniform_continuum` |
| p. 87 | the monotone hazard rate property excludes bunching | `MonotoneHazard`, `claim_2_no_bunching` |
| footnote 30 | which densities satisfy it | not formalised (reference to Bagnoli and Bergstrom) |
| footnote 31 | a pointwise solution that is not monotone is not the solution | `footnote_2_31`; the solution with bunching belongs to Appendix 3.1 |
| p. 88 | no distortion at the top, downward distortion elsewhere | `claim_2_continuum_distortion` |
| (2.144) | rents | `equation_2_144` |
| p. 88 | shut-down on an interval, the cut-off `θ*` | `claim_2_cutoff` (corrected), `claim_2_cutoff_inada`, `virtual_surplus_zero_iff` |
| (2.145)-(2.149) | the Pontryagin principle | `equation_2_145_149` |
| (2.150), (2.151), p. 89 | the nonlinear transfer `T(q)` | `equation_2_150_151`, `claim_2_tariff_choice`, `claim_2_tariff_deriv`, `claim_2_tariff_secondBest`; closed form `uniform_tariff` |
| footnote 32 | a flat of `q` is a kink of `T` | `footnote_2_32` |

## Appendix 2.2 Proof of Proposition 2.4 (p. 90)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.152) | the Lagrangian; the method is valid | `BasicModel.lagrangian`, `BasicModel.equation_2_152` |
| (2.153)-(2.156) | the multipliers | `BasicModel.equation_2_153_156` |
| (2.157) | no distortion for the efficient type | `BasicModel.proposition_2_4` |
| (2.158) | the inefficient type's output | `BasicModel.equation_2_158` (corrected), `BasicModel.equation_2_158_printed_false` |
