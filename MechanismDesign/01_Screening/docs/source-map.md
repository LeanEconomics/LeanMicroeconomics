# Source map: Screening (Chapter 2)

Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015), Chapter 2 (pp. 6-30). Lean names are relative to `Borgers.Screening`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 2.1 Introduction (p. 6)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 6 | Aims of the chapter | not formalised (verbal) |

## Section 2.2 Pricing a single indivisible good (pp. 6-18)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 6-7, endnote 1 | Utility `θ - t` from buying, `0` from not buying; additive separability and risk neutrality | `Lottery`, `Lottery.utility_eq`; the discussion of these assumptions is verbal |
| p. 7 | Type in `[lo, hi]`, `0 ≤ lo < hi`, distribution `F` with strictly positive density | `MWG.MechanismDesign.TypeDensity` (project on MWG, Chapter 23) with the hypothesis `0 ≤ D.lo` |
| pp. 7-8 | A price `p` is accepted with probability `1 - F(p)`; revenue `p(1 - F(p))` | `postedPrice`, `claim_2_2_posted_price_revenue` |
| p. 8 | The seller picks a price that maximises `p(1 - F(p))`; it exists | `claim_2_2_optimal_price_exists`, `exists_optimal_price` |
| pp. 8-9 | The seller commits to an extensive game and a strategy in it; terminal histories carry distributions over `{0, 1} × ℝ`; the buyer maximises expected utility | `SellingProcedure`, `SellingProcedure.IsBest`, `SellingProcedure.randomise`, `DynamicProcedure`, `DynamicProcedure.toProcedure` |
| p. 9 | Without individual rationality the seller can take arbitrarily large payments | `claim_2_2_no_participation` |
| Definition 2.1, p. 9 | Direct mechanism | `DirectMechanism`, `DirectMechanism.IsUnitAlloc` |
| p. 9 | A random payment can be replaced by its expected value | `Lottery.utility_eq` |
| Endnote 2 (p. 9) | `q` and `t` should be measurable | automatic for incentive compatible mechanisms: `DirectMechanism.IsIC.monotoneOn_q`, `DirectMechanism.IsIC.monotoneOn_t`, `integrable_of_monotoneOn_Icc` |
| Proposition 2.1, pp. 9-10 | Revelation principle | `proposition_2_1`; with randomising buyers `proposition_2_1_randomised` (and `SellingProcedure.IsBest.randomise_le`); for games with several stages `proposition_2_1_dynamic` |
| p. 10 | Payoff `u(θ) = θ q(θ) - t(θ)` | `DirectMechanism.payoff` |
| Definition 2.2, pp. 10-11 | Incentive compatibility | `DirectMechanism.IsIC`, `DirectMechanism.isIC_iff_isBest` |
| Definition 2.3, p. 11 | Individual rationality | `DirectMechanism.IsIR`; the interim/ex ante remark is verbal |
| Lemma 2.1, p. 11; (2.1)-(2.4); endnote 3 | IC implies `q` increasing (weakly) | `lemma_2_1`; for any type set `DirectMechanism.IsIC.monotoneOn_q` |
| Lemma 2.2, pp. 11-12; (2.5)-(2.9) | IC implies `u` increasing, convex, differentiable except at countably many points, `u' = q` | `lemma_2_2` (interior types); at the ends `lemma_2_2_lowest`, `lemma_2_2_highest`; `lemma_2_2_printed_false` |
| Lemma 2.3, pp. 12-13 | Payoff equivalence | `lemma_2_3` |
| p. 13 | Two indirect mechanisms with the same `q` and `u(lo)` give the same payoffs | `claim_2_2_same_payoffs`, `claim_2_2_payoff_equivalence_indirect` |
| Lemma 2.4, p. 13 | Revenue equivalence | `lemma_2_4` |
| p. 13 | Given `q` and `t(lo)` there is one and only one IC mechanism | `claim_2_2_unique_payments` |
| p. 13 | Two indirect mechanisms with the same `q` and `t(lo)` give the same payments and expected revenue | `claim_2_2_same_payments`, `claim_2_2_revenue_equivalence_indirect` |
| p. 13 | Relation to the revenue equivalence theorem of auction theory | not formalised (verbal; see Chapter 3) |
| Proposition 2.2, pp. 13-14; (2.10)-(2.14) | IC iff `q` increasing and the payment formula | `proposition_2_2`; any real-valued `q`: `DirectMechanism.isIC_iff`, `DirectMechanism.isIC_iff_payoff` |
| Proposition 2.3, p. 14 | IR iff `u(lo) ≥ 0` iff `t(lo) ≤ lo q(lo)` | `proposition_2_3`; for any type set with a lowest type `DirectMechanism.IsIC.isIR_iff` |
| Lemma 2.5, pp. 14-15 | At an optimum `t(lo) = lo q(lo)` | `lemma_2_5` |
| (2.15), p. 15 | Payments for a given increasing `q`; information rent | `claim_2_2_equation_2_15`, `revenue_eq_ruleRevenue`, `ruleRevenue` |
| (2.16), (2.17), pp. 15-16 | Vector space of bounded functions, `L¹`-norm, the set `M` | `IncreasingRules` (functions), `increasingClasses` (classes in `L¹`) |
| Lemma 2.6, p. 16 | `M` is compact and convex | `lemma_2_6`; `lemma_2_6_general` (any finite measure), `lemma_2_6_functions` (sequences of functions), `convex_increasingRules` |
| p. 16 (cited: Rudin) | Helly's selection theorem | `helly_unitInterval`, `helly_Icc` |
| p. 16 | The objective is linear in `q` | `claim_2_2_revenue_linear`, `ruleRevenue_eq`, `revenueFunctional`, `revenueFunctional_apply` |
| p. 16 | The objective is continuous in `q` | on `M`: `claim_2_2_revenue_continuous`; on the whole space for a bounded density: `claim_2_2_revenue_bounded_density`; false in general: `claim_2_2_revenue_continuous_printed_false` |
| Definition 2.4, p. 16 | Extreme point | `definition_2_4` (equivalent to `Set.extremePoints`) |
| p. 16 | Extreme points of a triangle and of a disc | `claim_2_2_triangle`, `claim_2_2_circle` |
| Proposition 2.4, p. 16 (cited: Ok) | Extreme point theorem | `proposition_2_4`, `proposition_2_4_general` |
| p. 17 | It suffices to maximise over extreme points | `claim_2_2_extreme_points_suffice` |
| Lemma 2.7, p. 17; endnotes 4-6 | Extreme points of `M` are the functions with values in `{0, 1}` almost everywhere | `lemma_2_7`, `lemma_2_7_general`; for functions `lemma_2_7_functions`, `lemma_2_7_printed_false` |
| p. 17 | The seller can restrict attention to nonstochastic mechanisms | `exists_nonstochastic_optimum` |
| p. 17 | A nonstochastic allocation is increasing iff it is a threshold `p` | `claim_2_2_nonstochastic`, `ruleRevenue_nonstochastic_le` |
| Proposition 2.5, pp. 17-18 | A posted price is optimal | `proposition_2_5`, `proposition_2_5_exists`, `proposition_2_5_boundary_type`; any law of types `proposition_2_5_general`; second proof `ruleRevenue_eq_mixture`, `ruleRevenue_le_elementary`; instance `proposition_2_5_uniform` |
| Proposition 2.5 with Proposition 2.1 | A posted price is optimal among all selling procedures | `proposition_2_5_all_mechanisms` |
| Proposition 2.5, uniqueness (not in the book) | A unique optimal price gives a unique optimal mechanism, up to the type `p`; otherwise not | `proposition_2_5_unique`, `proposition_2_5_unique_density`, `claim_2_2_mixture_optimal` |
| p. 18 | Remarks on the significance of the result | not formalised (verbal) |

## Section 2.5 Remarks on the literature (p. 29), Section 2.2 part

| Source | Claim | Lean |
| --- | --- | --- |
| p. 29 | Section 2.2 is based on Manelli and Vincent (2007) | not formalised (attribution) |

## Section 2.6 Problems (p. 30), (a)-(c)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem (a) | Posted price `1/2`, then a uniformly drawn price: optimal strategy and equivalent direct mechanism | `twoStage`, `problem_2_a_optimal`, `problem_2_a`, `problem_2_a_cutoff`, `twoStageDirect_payoff`, `problem_2_a_unit` |
| Problem (b) | Two types: revenue equivalence fails | `problem_2_b` |
| Problem (c) | Does Proposition 2.5 hold for discrete distributions? Yes, with indifferent types buying and `Prob(θ ≥ p)` in place of `1 - F(p)` | `problem_2_c`, `problem_2_c_finite`, `problem_2_c_printed_price_fails` |

## 2.3 Nonlinear pricing (pp. 18-26)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 18 | utility `θ ν(q) - t`, `ν(0) = 0`, `ν' > 0`, `ν'' < 0` on `[0, ∞)`, cost `c q` with `c > 0` | `NonlinearSmoothUtility` (as printed), `NonlinearUtility` (weaker, slope at zero may be infinite), `NonlinearSmoothUtility.toUtility`; instance `nonlinearSmoothUtility_instance` |
| p. 18 | a larger `θ` means a larger absolute and marginal willingness to pay | `claim_2_3_willingness_to_pay` |
| p. 19 | density `f > 0` on `[lo, hi]`, `hi ν'(0) > c`, `lim hi ν'(q) < c` | `NonlinearDensity`, `nonlinearCDF`, `NonlinearPrintedModel` (as printed), `NonlinearModel` (weaker), `NonlinearPrintedModel.toModel`; instances `nonlinearPrintedModel_instance`, `nonlinearModel_sqrt`, `nonlinearDensity_uniform` |
| p. 19 | the assumptions ensure trade with the largest type and finite quantities | `claim_2_3_no_distortion_top`, `claim_2_3_foc_exists` |
| p. 19 | the revelation principle holds in this model | `claim_2_3_revelation` |
| Definition 2.5, p. 19 | direct mechanism `q ≥ 0`, `t` | `NonlinearMechanism`; incentive compatibility `NonlinearIC`, individual rationality `NonlinearIR` |
| (2.18), p. 20 | incentive compatible iff `q` increasing and the transfer formula (proof omitted in the book) | `equation_2_18` |
| (2.19), p. 20 | individually rational iff `t(lo) ≤ lo ν(q(lo))` (proof omitted in the book) | `equation_2_19` |
| (2.20), (2.21), p. 20 | the lowest type gets utility zero; the resulting transfers | `equation_2_20` (with `equation_2_18`) |
| (2.22), (2.24), pp. 20-21 | expected profit is expected virtual surplus | `equation_2_24` (any type interval), `claim_2_3_virtual_surplus` (on `[lo, hi]`), `nonlinearProfit`; the profit always exists: `nonlinear_profit_integrable` |
| (2.23), pp. 20-21 | change of the order of integration | `nonlinear_swap`, `equation_2_23` |
| Figure 2.1 | the region of integration | not formalised (picture; the content is `nonlinear_swap`) |
| p. 21 | linearity in `q` fails, so the extreme point argument does not apply | not formalised (remark on method) |
| p. 22 | if `θ` is observed the seller earns the maximal surplus | `claim_2_3_observable` |
| p. 22 | the subtracted term ("information rent") is positive | `claim_2_3_information_rent`, `nonlinearVirtual_le` |
| (2.25), (2.26), p. 22 | first-order condition of the pointwise problem | `NonlinearFOC`, `claim_2_3_foc_iff_max`, `claim_2_3_foc_printed` |
| (2.27), (2.28), p. 22 | nonpositive virtual value: no solution, `q = 0` optimal | `claim_2_3_no_solution`, `claim_2_3_foc_iff_max` |
| (2.29)-(2.32), pp. 22-23 | `q = 0` if `ν'(0) ψ ≤ c`; otherwise a unique solution, which is the unique optimum | `claim_2_3_foc_printed`, `claim_2_3_foc_exists`, `claim_2_3_max_strict`, `proposition_2_6_schedule` |
| Assumption 2.1, p. 23 | the virtual value is increasing | `NonlinearRegular`; instance `nonlinearRegular_uniform` |
| p. 23 | Assumption 2.1 makes the pointwise optimal `q` increasing | `claim_2_3_monotone_in_weight`, first part of `proposition_2_6` |
| p. 23 | an increasing hazard rate implies Assumption 2.1 | `claim_2_3_hazard_rate` |
| p. 23 | many common distributions are regular | uniform `nonlinearRegular_uniform`, exponential `nonlinearVirtual_exp`; otherwise not formalised (no precise statement) |
| Proposition 2.6, p. 24 | optimal nonlinear pricing | `proposition_2_6` (printed assumptions; optimal among all incentive-compatible and individually rational mechanisms, unique almost everywhere), `proposition_2_6_general`, `proposition_2_6_exists`, `proposition_2_6_schedule`, `nonlinear_optimal` (any type interval) |
| (2.33), p. 24 | no distortion at the top | `claim_2_3_no_distortion_top` |
| pp. 24-25 | lower types get less than the first best, strictly if they buy | `claim_2_3_downward_distortion` |
| Example 2.1, p. 25 | `c = 1`, `ν(q) = √q`, uniform types | `example_2_1`, `example_2_1_conditions`, `nonlinearSqrtMechanism`, `nonlinearModel_sqrt`, `example_2_1_outside_assumptions`, `example_2_1_profit` (profit `1/24`, not in the book) |
| (2.34), p. 25 | virtual value `2θ - 1` | `equation_2_34` |
| (2.35), p. 25 | `q(θ) = 0` iff `θ ≤ 1/2` | `equation_2_35` |
| (2.36), (2.37), pp. 25-26 | `q(θ) = (θ - 1/2)²`, `t(θ) = θ²/2 - 1/8` | `nonlinearSqrtMechanism`, `nonlinearSqrt_high`, `nonlinearSqrt_integral`, `example_2_1_conditions` |
| (2.38), p. 26 | the type that buys `q` is `√q + 1/2` | `equation_2_38` |
| (2.39), p. 26 | the tariff `q/2 + √q/2` | `equation_2_39`, `nonlinearSqrtTariff` |
| p. 26 | the seller offers any quantity in `[0, 1/4]` at that tariff | `claim_2_3_tariff` |
| (2.40), p. 26 | the price per unit decreases in `q` | `equation_2_40` |
| Figure 2.2 | graph of the tariff | not formalised (picture) |

## 2.4 Bundling (pp. 27-29)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 27 | insurance and other extensions | not formalised (verbal) |
| (2.41), p. 27 | utility `I_A v_A + I_B v_B - t`; values uniform on `[0, 1]²`, hence independent | `bundlingPayoff`, `bundlingSquare`, `bundling_measure` |
| p. 27 | direct mechanisms for two goods, possibly random | `BundlingMechanism`, `BundlingMechanism.IC`, `BundlingMechanism.IR`, `BundlingMechanism.revenue`, `bundling_revenue_eq` |
| p. 28 | prices `pA`, `pB`, `pAB`; the goods can also be bought separately | `bundlingPrice`, `BundlingDemand`, `bundlingMenuRevenue`, `bundlingDemand_exists`, `bundlingMenuMechanism_ic`, `claim_2_4_ties` |
| p. 28 | `pAB` has an effect only if `pAB ≤ pA + pB` | `claim_2_4_no_effect` |
| (2.42), p. 28 | the optimal prices are `2/3`, `2/3`, `(4 - √2)/3` (stated without proof) | `equation_2_42` (maximum over all real price triples, and unique), `claim_2_4_optimal_revenue` (revenue `(12 + 2√2)/27`, not in the book) |
| p. 28 | restriction to three prices (the book does not claim that it is without loss) | `claim_2_4_optimal_all_mechanisms`, `claim_2_4_optimal_allocation`, `claim_2_4_optimal_unique`: it is without loss here |
| p. 28 | the bundle price is below the sum, about `0.862`; mixed bundling | `claim_2_4_discount`, `bundlingBundlePrice_bounds` |
| p. 28 | efficiency requires the transfer of every good with positive value | `claim_2_4_efficiency` |
| p. 28 | several distortions of efficiency | `claim_2_4_distortions` |
| Figure 2.3, pp. 28-29 | the buyer's demand at the optimal prices | `claim_2_4_figure` |
| p. 29 | a discount on the bundle is offered although the goods are unrelated | `claim_2_4_no_discount_worse` |

## 2.5 Remarks on the literature (p. 29), Sections 2.3 and 2.4

| Source | Claim | Lean |
| --- | --- | --- |
| p. 29 | sources; ironing when Assumption 2.1 fails; stochastic optimal mechanisms in general screening models | not formalised (survey without precise statements) |

## 2.6 Problems (p. 30), (d)-(f)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem (d) | exponential types, `ν(q) = q^α`: the optimal schedule | `problem_2_d`, `nonlinearExpMechanism`, `problem_2_d_excluded`, `problem_2_d_half` (`α = 1/2`) |
| Problem (d) | does the unbounded support cause a problem? | no: `problem_2_d_profit_bound`, and the comparison in `problem_2_d` |
| Problem (e) | the conditions in (2.18) are sufficient for incentive compatibility | `problem_2_e` |
| Problem (f) | the prices (2.42) maximise profit | `problem_2_f`, `equation_2_42` |

## Notes to Chapter 2 (p. 30) on Sections 2.3 and 2.4

| Source | Claim | Lean |
| --- | --- | --- |
| Note 7 | deterministic mechanisms are optimal under Assumption 2.1 (cited) | `claim_2_3_deterministic`, `claim_2_3_note_7`, `nonlinearDirac_spec` |
