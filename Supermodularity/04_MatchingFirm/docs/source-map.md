# Source map: Matching and the comparative statics of the firm (Sections 3.1-3.3)

Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998), Sections 3.1 to 3.3 (pp. 94-125). Lean names are relative to `Topkis.MatchingFirm`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 3.2: matching (pp. 95-102)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 95 | overview of Sections 3.6-3.10 | not formalised: verbal; the results are in their sections |
| p. 96 | matchings, represented by the qualities of the workers | `IsMatching`, `isMatching_iff_count`, `IsMatching.mem_box`; `qualityBox` is `×ᵢ Xᵢ` |
| p. 96 | the representation and the assignments of distinct workers to firms | `claim_3_2_matching_iff_assignment` |
| p. 96 | with at least `m` workers of each type some matching exists | `claim_3_2_matching_exists`, `claim_3_2_matching_exists_iff`, `matching_exists_increasing` |
| p. 96 | tight labour market; each worker is hired | `IsTight`, `claim_3_2_tight_all_hired` |
| p. 96 | loose labour market; the hiring opportunities do not depend on the other firms, and otherwise they may | `IsLoose`, `claim_3_2_loose_matching_iff`, `claim_3_2_loose_iff`; examples `matching_markets_instance` |
| p. 96 | increasing matchings | `IsIncreasingMatching`, `claim_3_2_increasing_iff_succ` |
| p. 96 | tight: the `j`-th best worker of each type is at firm `m - j + 1` (printed `n - j + 1`) | `claim_3_2_tight_jth_best`, `tight_increasing_eq_sort`, `claim_3_2_tight_jth_best_printed_false` |
| pp. 96-97 | tight: the representation of an increasing matching is unique | `claim_3_2_tight_increasing_unique` |
| p. 97 | ordered matchings | `IsOrderedMatching`, `IsIncreasingMatching.isOrdered`, `claim_3_2_ordered_permutation` |
| p. 97 | tight: an ordered matching has the `j`-th best workers of all types at the same firm, and is a permutation of the increasing matching | `claim_3_2_tight_ordered_jth_best`, `claim_3_2_tight_ordered_iff` |
| p. 97 | homogeneous firms | `HomogeneousOn`, `HomogeneousOn.supermodularOn`, `HomogeneousOn.totalProfit_perm` |
| (3.2.1), p. 97 | the matching problem; optimal matchings | `totalProfit`, `optimalMatchings` |
| p. 97 | there are finitely many matchings, so an optimal matching exists | `claim_3_2_finitely_many`, `claim_3_2_optimal_exists` |
| p. 97 | several workers of one type: replicate the type; (3.2.1) must be modified | `IsPooledMatching`, `claim_3_2_pooled_id`, `claim_3_2_pooled_differs`, `claim_3_2_pooled_increasing` |
| p. 97 | no worker of a type: add `m` artificial workers | `IsPartialMatching`, `withArtificial`, `claim_3_2_no_worker`, `claim_3_2_no_worker_optimal`, `claim_3_2_no_worker_profit` |
| p. 97 | Becker [1973], Brock: assortative matching for two types | `claim_3_2_becker` |
| pp. 97-98 | Lin [1992]: homogeneous firms, tight labour market | `claim_3_2_lin_ordered_optimal`, `claim_3_2_lin_optimal_ordered`, `claim_3_2_lin_optimal_iff_ordered` |
| p. 98 | Kremer [1993]: Cobb-Douglas production function with exponents 1 | `claim_3_2_kremer`, `prod_strictSupermodularOn` |
| p. 98 | supermodularity of `f(x, j)` as complementarity of each two types and of each type with the efficiency of the firm | `claim_3_2_complementarity_iff`, `claim_3_2_complementarity_iff_strict`; the interpretation in words is not formalised |
| (3.2.2), p. 98 | loose: a matching is optimal iff each firm maximizes its own profit | `hiringDecisions`, `claim_3_2_loose_optimal_iff` |
| Theorem 3.2.1, p. 98 | loose: the optimal hiring decisions are increasing in the firm, and an increasing optimal matching exists | `theorem_3_2_1`, `hiringDecisions_increasing`; instance `matching_instance_3_2_1` |
| Theorem 3.2.2, p. 99 | increasing optimal hiring decisions for all wage functions imply supermodularity | `theorem_3_2_2`, `theorem_3_2_2_net`; with the converse `claim_3_2_wages_iff`; instance `matching_instance_3_2_2` |
| p. 99 | comparison of Theorems 3.2.1 and 3.2.3 | not formalised: verbal |
| Theorem 3.2.3, p. 99 | an increasing optimal matching exists; tight: each increasing matching is optimal | `theorem_3_2_3`, `theorem_3_2_3_tight`; a tight market is needed: `claim_3_2_tight_needed`; supermodularity is needed: `claim_3_2_supermodular_needed` |
| Theorem 3.2.3, proof, pp. 99-100 | the exchange of workers, inequality (3.2.3) | `exchange`, `IsMatching.exchange`, `exchange_totalProfit_le` |
| Theorem 3.2.3, proof, pp. 99-100 | the lexicographic choice of the pair of firm and type | `ViolatesAt`, `claim_3_2_monotone_iff_no_violation`, `claim_3_2_exchange_lexicographic` |
| Theorem 3.2.3, proof, pp. 99-100 | the argument as an algorithm (not stated as one in the book): finitely many exchanges lead to an increasing matching with at least the same total profit | `claim_3_2_exchange_algorithm` |
| p. 100 | equivalent form of the hypotheses of Theorem 3.2.4 | `claim_3_2_hypotheses_iff` |
| Theorem 3.2.4, p. 100 | each optimal matching is ordered | `theorem_3_2_4`; strictness is needed: `claim_3_2_strict_needed_for_ordered` |
| Theorem 3.2.5, p. 101 | each optimal matching is increasing | `theorem_3_2_5`; strictness in `(x, j)` is needed: `claim_3_2_strict_needed_for_increasing` |
| p. 101 | tight: a matching is optimal iff it is increasing | `claim_3_2_tight_optimal_iff_increasing`; instance `matching_instance_3_2_5` |
| (3.2.4), p. 101 | operational decisions; the profit after optimizing over them; the set `S` | `IsOperationalProfit`, `operationalProfit_exists`, `operationalDecisions`, `operationalSet` |
| pp. 101-102 | supermodularity of `g(z, x, j)` as complementarity of each pair of components | `claim_3_2_operational_complementarity_iff` (product sets); for a general sublattice false: `claim_3_2_operational_complementarity_printed_false` |
| Theorem 3.2.6(a), p. 102 | `f(x, j)` is supermodular | `theorem_3_2_6_a` |
| Theorem 3.2.6(b), p. 102 | an increasing optimal matching exists | `theorem_3_2_6_b` |
| Theorem 3.2.6(c), p. 102 | the optimal operational decisions are increasing in the firm | `theorem_3_2_6_c` |
| Theorem 3.2.7(a), p. 102 | `f(x, j)` is strictly supermodular | `theorem_3_2_7_a`; instance for Theorems 3.2.6 and 3.2.7 `matching_instance_3_2_7` |
| Theorem 3.2.7(b), p. 102 | each optimal matching is increasing | `theorem_3_2_7_b` |
| Theorem 3.2.7(c), p. 102 | the optimal operational decisions are increasing in the firm | `theorem_3_2_7_c` |

There are no computational-complexity or algorithm-correctness claims on pp. 95-102.

## Section 3.3.1: model of the firm (pp. 103-104)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 103 | overview; what the variables and parameters may stand for | not formalised: verbal |
| (3.3.1), p. 104 | the profit function | `firmProfit` |
| p. 104 | price as decision variable, variable parameter or constant parameter | the arguments of the five profit functions: `example_3_3_1`, `example_3_3_3`, `example_3_3_3_parameter`, `example_3_3_5`, `example_3_3_7`, `example_3_3_9`, `example_3_3_9_parameter` |

## Section 3.3.2: conventions (pp. 104-106)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 104-105 | the general model is tractable with any two of the three degrees of generality | Theorems 3.3.1, 3.3.3 and 3.3.4 |
| p. 105 | but not with all three | `claim_3_3_three_degrees`: a precise version; for a continuous cost `c(z)`, profit is supermodular for all demands `β (1 - p) + x + t` iff `c` is affine |
| p. 105 | summary of the five models; monopoly and competitive firms | not formalised: verbal |
| pp. 105-106 | feasible sets are nonempty and optimal solutions exist | explicit hypotheses `IsGreatest`, `Nonempty`; `claim_3_3_regularity`, `firm_isGreatest_iff` |
| p. 106 | compact sets of solutions have increasing greatest and least elements | `claim_3_3_compact_convention`, `firm_extremes_pair` |
| p. 106 | upper semicontinuity and compactness give the assumption | `claim_3_3_regularity` |
| p. 106 | applications of Theorem 2.7.6 and Theorem 2.8.2 | `firm_statics_max`, `firm_statics_argmax` |
| p. 106 | hypotheses only for each chain of parameters | `ForChains`, `claim_3_3_chain_convention`, `ForChains.pair` |

## Section 3.3.2: constant price (pp. 106-109)

| Source | Claim | Lean |
| --- | --- | --- |
| Example 3.3.1, (3.3.2), p. 106 | the model | `profitConstantPrice`, `example_3_3_1` |
| Theorem 3.3.1, p. 106 | hypotheses, with an instance | `ConstantPriceConditions`, `constantPrice_instance`, `ConstantPriceConditions.mono` |
| Theorem 3.3.1(a), p. 106 | profit is supermodular | `theorem_3_3_1_a`, `profit_operating_supermodular` |
| Theorem 3.3.1(b), p. 106 | maximal profit is supermodular | `theorem_3_3_1_b` |
| Theorem 3.3.1(c), p. 106 | optimal decisions increase in `(t, X)` | `theorem_3_3_1_c` |
| p. 107 | the hypotheses for a linear production cost | `claim_3_3_linear_cost_constant_price`, `cost_linear_submodular_iff`, `cost_linear_margin_iff`, `cost_linear_concave_convex` |
| p. 107 | comparison with Milgrom and Roberts, Bagwell and Ramey | not formalised: verbal |
| Example 3.3.2, (3.3.3), pp. 107-108 | the manufacturing model | `ManufacturingModel`, `manufacturingProfit`, `manufacturingValue` |
| p. 108 | change of signs; any subset of the variables is the decision | `manufacturingValue`, `firmVectors`, `firmVectors_join`, `firmVectors_isSublattice` |
| Corollary 3.3.1, p. 108 | hypotheses, with an instance for each choice of the decision | `ManufacturingConditions`, `ShrinkageConditions`, `manufacturing_instance`, `manufacturing_instance_all` |
| Corollary 3.3.1(a), p. 108 | profit is supermodular | `corollary_3_3_1_a`, `manufacturing_supermodular` |
| Corollary 3.3.1(b), p. 108 | maximal profit is supermodular | `corollary_3_3_1_b` |
| Corollary 3.3.1(c), p. 108 | optimal decisions increase | `corollary_3_3_1_c` |
| proof, p. 109 | the shrinkage factor is increasing and supermodular | `shrinkage_supermodular`, `unitCost_antitone`, `fixedCost_submodular` |

## Section 3.3.2: price as a decision and variable unit cost (pp. 109-115)

| Source | Claim | Lean |
| --- | --- | --- |
| Example 3.3.3, (3.3.4), p. 109 | the model | `profitVariableCost`, `example_3_3_3`, `example_3_3_3_parameter` |
| Theorem 3.3.2, p. 109 | hypotheses, with an instance | `PriceDecisionConditions`, `priceDecision_instance`, `PriceDecisionConditions.mono` |
| Theorem 3.3.2(a), p. 109 | profit maximized over the price is supermodular in `(-c, x, t)` | `theorem_3_3_2_a` |
| (3.3.5) and proof, p. 110 | the logarithm of the margin | `priceMargin`, `priceMargin_exchange`, `priceMargin_max_supermodular` |
| Theorem 3.3.2(b), p. 109 | optimal `-p` increases in `(-c, x, t, -P)` | `theorem_3_3_2_b`; the added hypothesis is needed: `claim_3_3_price_above_cost_needed` |
| Theorem 3.3.2(c), p. 109 | maximal profits are supermodular | `theorem_3_3_2_c`, `theorem_3_3_2_c_cost` |
| Theorem 3.3.2(d), p. 110 | optimal `x`, and optimal `(-c, x)`, after maximizing over the price | `theorem_3_3_2_d`, `theorem_3_3_2_d_cost` |
| Theorem 3.3.2(e), p. 110 | greatest and least joint optima increase | `theorem_3_3_2_e`, `theorem_3_3_2_e_cost`; stronger: `theorem_3_3_2_e_increasing_sets`, `theorem_3_3_2_e_cost_increasing_sets` |
| p. 110 | stronger assumptions than in Theorem 3.3.1 | `claim_3_3_stronger_conditions` |
| p. 111 | no strictly increasing transformation of profit is supermodular | `claim_3_3_no_transformation` |
| p. 111 | profit need not be supermodular | `claim_3_3_no_transformation` with the identity |
| p. 111 | direction of the price; use of logarithms in the literature | not formalised: verbal |
| pp. 111-112 | why part (e) is about greatest and least elements only | not needed: the sets increase, see `theorem_3_3_2_e_increasing_sets` |
| p. 112 | a Giffen good is permitted | `claim_3_3_giffen` |
| p. 112 | no version with the price as a variable parameter | `claim_3_3_anomaly_conditions`, `claim_3_3_price_parameter`, `claim_3_3_price_parameter_optimum`, `claim_3_3_price_parameter_optimum_printed_false` |
| p. 112 | part (e) has no monotonicity in `-P` | `claim_3_3_not_monotone_in_prices` |
| Example 3.3.4, pp. 112-113 | the manufacturing model with price as a decision | `PricingModel`, `pricingProfit`, `pricingValue`, `pricingValue_eq` |
| p. 113 | comparison with Milgrom and Roberts (1990b) | not formalised: verbal; for the next claim see below |
| p. 113 | a supermodular demand is not enough; separable counterexample | `claim_3_3_supermodular_not_enough` |
| Corollary 3.3.2, p. 114 | hypotheses, with an instance for each choice of the decision | `PrintedPricingConditions`, `PricingConditions`, `pricing_instance`, `pricing_instance_all` |
| Corollary 3.3.2(a), p. 114 | profit maximized over the price is supermodular | `corollary_3_3_2_a`; as printed false: `corollary_3_3_2_a_printed_false` |
| Corollary 3.3.2(b), p. 114 | optimal `-p` increases | `corollary_3_3_2_b` |
| Corollary 3.3.2(c), p. 114 | maximal profits are supermodular | `corollary_3_3_2_c` (both statements, by the choice of `I`) |
| Corollary 3.3.2(d), p. 114 | optimal decisions other than the price increase | `corollary_3_3_2_d` (both statements) |
| Corollary 3.3.2(e), p. 114 | greatest and least joint optima increase | `corollary_3_3_2_e` (both statements) |
| proof, pp. 114-115 | the maximal margin is convex in the unit cost | `priceMargin_max_convex`, `priceMargin_max_supermodular` |

## Section 3.3.2: variable price, three models (pp. 115-121)

| Source | Claim | Lean |
| --- | --- | --- |
| Example 3.3.5, (3.3.6), p. 115 | the model | `profitVariablePrice`, `example_3_3_5` |
| Theorem 3.3.3, p. 115 | hypotheses, with an instance | `VariablePriceConditions`, `variablePrice_instance`, `VariablePriceConditions.forChains` |
| Theorem 3.3.3(a), p. 115 | profit is supermodular in `(p, x, t)` | `theorem_3_3_3_a`, `profit_margin_supermodular` |
| Theorem 3.3.3(b), p. 115 | maximal profits are supermodular | `theorem_3_3_3_b`, `theorem_3_3_3_b_price` |
| Theorem 3.3.3(c), p. 115 | optimal decisions increase | `theorem_3_3_3_c`, `theorem_3_3_3_c_price` |
| p. 116 | comparison with Theorem 3.3.2 | not formalised: verbal; demand need not decrease in the price in `VariablePriceConditions` |
| Example 3.3.6, p. 116 | price and quality increase with the prices of substitutes | `SubstituteProducts`, `example_3_3_6`, `example_3_3_6_instance` |
| Example 3.3.7, (3.3.7), p. 117 | the model | `profitPriceDemand`, `example_3_3_7` |
| Theorem 3.3.4, p. 117 | hypotheses, with an instance | `PriceDemandConditions`, `priceDemand_instance`, `PriceDemandConditions.forChains` |
| Theorem 3.3.4(a), p. 117 | profit is supermodular in `(p, x, t)` | `theorem_3_3_4_a` |
| Theorem 3.3.4(b), p. 117 | maximal profits are supermodular | `theorem_3_3_4_b`, `theorem_3_3_4_b_price` |
| Theorem 3.3.4(c), p. 117 | optimal decisions increase | `theorem_3_3_4_c`, `theorem_3_3_4_c_price` |
| p. 117 | the hypotheses for a linear production cost | `claim_3_3_linear_cost_price_demand`, `cost_linear_submodular_neg_iff` |
| p. 117 | comparison with Theorem 3.3.3 | not formalised: verbal |
| Example 3.3.8, pp. 117-118 | price decreases and technology increases with knowledge and the previous technology | `technologyProfit`, `example_3_3_8_profit`, `TechnologyConditions`, `example_3_3_8`, `example_3_3_8_instance` |
| p. 118 | the momentum property; sales increase | `momentum_of_monotone`, `example_3_3_8_momentum`, `example_3_3_8_momentum_instance` |
| p. 118 | uniqueness can be relaxed | `example_3_3_8_momentum_selection` |
| Example 3.3.9, (3.3.8), p. 119 | the model | `profitExtraVariable`, `example_3_3_9`, `example_3_3_9_parameter` |
| Theorem 3.3.5, p. 119 | hypotheses, with an instance | `ExtraVariableConditions`, `extraVariable_instance`, `ExtraVariableConditions.forChains` |
| Theorem 3.3.5(a), pp. 119-120 | profit is supermodular in `(p, y, x, t)` | `theorem_3_3_5_a`, `profit_extra_inequality`, `profit_convex_increment` |
| Theorem 3.3.5(b), p. 119 | three maximal profits are supermodular | `theorem_3_3_5_b_parameter_price`, `theorem_3_3_5_b_parameter_extra`, `theorem_3_3_5_b` |
| Theorem 3.3.5(c), p. 119 | three sets of optimal decisions increase | `theorem_3_3_5_c_parameter_price`, `theorem_3_3_5_c_parameter_extra`, `theorem_3_3_5_c` |
| p. 120 | comparison with Theorems 3.3.3 and 3.3.4 | not formalised: verbal |
| p. 120 | the hypotheses for a linear production cost | `claim_3_3_linear_cost_extra`, `cost_linear_supermodular_iff` |
| p. 120 | the result of Milgrom and Shannon (1994) with a log-supermodular demand | `claim_3_3_milgrom_shannon`, `demand_single_crossing` |
| p. 120 | log-supermodularity is the weaker assumption | `claim_3_3_log_weaker`, `claim_3_3_log_strictly_weaker` |
| p. 120 | the result of Vives (1990) | not formalised: conditions not stated in the book |
| Example 3.3.10, pp. 120-121 | optimal price increases with quality | `QualityConditions`, `example_3_3_10_price`, `example_3_3_10_instance` |
| Example 3.3.10, p. 121 | optimal quality increases with the price | `example_3_3_10_quality` |
| Example 3.3.10, p. 121 | price and quality increase with time | `example_3_3_10_time`, `QualityConditions.extraVariable` |

## Section 3.3.3: necessary conditions (pp. 121-124)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 121-122 | overview | not formalised: verbal |
| Theorem 3.3.6(a), p. 122 | `k` is submodular in `x` with decreasing differences | `theorem_3_3_6_a` (equivalence), `ArgmaxIncreasing`, `necessity_iff` |
| Theorem 3.3.6(b), p. 122 | demand is supermodular in `x` with increasing differences | `theorem_3_3_6_b` (equivalence) |
| Theorem 3.3.6(c), p. 122 | demand increases in `x` with increasing differences in `(p, x)` | corrected: `theorem_3_3_6_c`, `theorem_3_3_6_c_converse`; as printed false: `theorem_3_3_6_c_printed_false` |
| (3.3.9), p. 123 | the inequality for two prices | `necessity_scaling`, `necessity_margin` |
| Theorem 3.3.6(d), p. 122 | demand increases in `t` with increasing differences in `(p, t)` | corrected: `theorem_3_3_6_d` (equivalence); as printed false: `theorem_3_3_6_d_printed_false` |
| Theorem 3.3.6(e), p. 122 | production cost is submodular in `x` with decreasing differences | `theorem_3_3_6_e` (equivalence) |
| Theorem 3.3.6(f), p. 123 | production cost is concave | `theorem_3_3_6_f` (equivalence on orthants), `theorem_3_3_6_f_univ`, `theorem_3_3_6_f_instance`; for any set `T` false: `theorem_3_3_6_f_printed_false` |
| Theorem 3.3.7, p. 124 | demand is log-supermodular in `(-p, t)` | `theorem_3_3_7`, `demand_log_necessary`, `theorem_3_3_7_iff`, `theorem_3_3_7_instance` |
| (3.3.10)-(3.3.15), p. 124 | the choice of the unit cost | `demand_unit_cost` |
