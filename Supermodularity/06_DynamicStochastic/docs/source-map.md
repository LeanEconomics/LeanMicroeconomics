# Source map: Dynamic and stochastic decision problems (Sections 3.8-3.10)

Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998), Sections 3.8 to 3.10 (pp. 151-174). Lean names are relative to `Topkis.DynamicStochastic`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 3.8, Myopic Decisions (pp. 151-152)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 151-152 | Motivation; literature (Karlin, Veinott, Heyman and Sobel) | not formalised (survey) |
| p. 152 | Functions are measurable and integrable when needed | `IntegrableBounds` |

## Subsection 3.8.1, General Conditions (pp. 152-155)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 152 | The model with `m` periods | `MyopicModel`, `IsFeasiblePath`, `MyopicModel.profit`, `IsOptimalPath` |
| p. 152 | Supermodularity of `f_i(x)` in `(x, i)` does not give that of `α_i f_i(x)` | `claim_3_8_discount_not_supermodular` |
| pp. 152-153 | The recursion for `g_i(x_i)` | `boundValue`, `decisionValue`, `boundValue_eq`, `boundValue_eq_of_argmax` |
| p. 153 | With deterministic lower bounds the problem is to maximize the sum of the discounted profits | `claim_3_8_deterministic` (finite sets of decisions), `profit_eq_tailProfit` |
| p. 153 | Myopic decisions | `MyopicModel.myopic`, `IsMyopicPath` |
| p. 153 | Myopic decisions are optimal if and only if they are feasible | `myopic_profit_le`, `claim_3_8_myopic_optimal_iff` |
| p. 153 | Sufficient conditions for feasible myopic decisions | `claim_3_8_sufficient` |
| p. 154 | `X_i` increasing is equivalent to a sublattice of pairs `(x, i)` with nonempty sections | `claim_3_8_graph_sublattice` |
| Theorem 3.8.1, p. 154 | Greatest myopic decisions exist, increase with the period and are optimal, for each realization | `MyopicConditions`, `theorem_3_8_1_finite`, `theorem_3_8_1_compact` |
| Theorem 3.8.1, p. 154 | The same for the dynamic program | `theorem_3_8_1_recursion`, `theorem_3_8_1_recursion_finite`, `theorem_3_8_1_recursion_compact` |
| Theorem 3.8.1, p. 154 | The same for the expected present value | `theorem_3_8_1_expected` |
| Theorem 3.8.1, p. 154 | Concrete data with a random lower bound | `theorem_3_8_1_instance` |
| p. 154, proof | Greatest and least myopic decisions exist and are increasing | `myopic_extremes_finite`, `myopic_extremes_compact` |
| p. 154 | Least myopic decisions may not be optimal | `claim_3_8_least_may_fail` |
| p. 154 | Least myopic decisions are optimal if the least one of period 1 satisfies the bound `z_1` | `claim_3_8_least_optimal` |
| p. 154 | The dynamic definition: such decisions are feasible, and optimal if each maximizes over `X_i` | `IsDynamicMyopicPath`, `claim_3_8_dynamic_feasible` |
| p. 155 | With the first definition myopic decisions may be infeasible although feasible ones exist | `claim_3_8_myopic_may_be_infeasible` |
| p. 155 | Theorem 3.8.1 holds with the dynamic definition | `claim_3_8_dynamic_optimal`, `claim_3_8_dynamic_greatest` |
| p. 155 | A myopic first decision, found without information on later periods, begins an optimal sequence | `claim_3_8_first_period` |
| p. 155 | It requires less computation to solve `m` single-period problems than a dynamic program with `m` periods | out of scope (complexity) |

## Subsection 3.8.2, Dynamic Selection Problem (pp. 155-158)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 155-156 | The problem (3.8.1) | `SelectionProblem`, `IsSelectionPlan`, `SelectionProblem.objective` |
| p. 156 | The assumption on the requirements | `claim_3_8_requirements` |
| p. 156 | Feasible cumulative selections are closures; `𝒳_i` is a sublattice, increasing in `i` | `SelectionProblem.feasibleSets`, `claim_3_8_feasible_sets` |
| p. 156 | The returns `r'_i(x)` and the profits `f_i(X_i)` | `SelectionProblem.adjusted`, `SelectionProblem.toMyopic` |
| p. 157 | The transformation of the objective | `claim_3_8_transformation`, `selection_sum_by_parts` |
| p. 157 | The transformed problem has the form of Subsection 3.8.1 | `claim_3_8_same_constraints`, `selection_myopicConditions` |
| p. 157 | `𝒳_i` as a sublattice of a real space by Example 2.2.1(d) | not needed: the results hold for the lattice of finite sets |
| Theorem 3.8.2, pp. 157-158 | With returns increasing and concave in the period, greatest myopic selections exist and are optimal | `SelectionConditions`, `theorem_3_8_2`, `theorem_3_8_2_instance` |
| (3.8.2)-(3.8.4), pp. 157-158 | The profits are supermodular in `(X, i)` | `claim_3_8_adjusted_increasing`, `claim_3_8_profit_supermodular` |
| p. 158 | Each single-period problem is a maximum closure problem and a minimum cut problem | `claim_3_8_maximum_closure`, `claim_3_8_minimum_cut` |
| p. 158 | The dynamic selection problem can be solved by `m` minimum cut problems | correctness: `theorem_3_8_2` with `claim_3_8_minimum_cut`; computation: out of scope (complexity) |

## Section 3.9, Markov Decision Processes (pp. 158-159)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 158-159 | Literature (Heyman and Sobel, Serfozo, White, Glasserman and Yao) | not formalised (survey) |
| p. 159 | Sets are Borel sets and functions are measurable and integrable when needed | hypotheses of each result |

## Subsection 3.9.1, Property-Inducing Stochastic Transformations (pp. 159-163)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 159 | Stochastically increasing, decreasing | `StochIncreasingOn`, `StochDecreasingOn`, `stochIncreasingOn_iff`, `stochDecreasingOn_iff` |
| p. 159 | Stochastically larger | `StochLE`, `claim_3_9_stochastically_larger`, `stochLE_iff_integral` |
| p. 159 | Stochastically supermodular, submodular, convex, concave | `StochSupermodularOn`, `StochSubmodularOn`, `StochConvexOn`, `StochConcaveOn` |
| pp. 159-160 | Athey's characterization for general cones of integrands | not formalised (cited result) |
| Theorem 3.9.1, p. 160 | As printed, for each closed convex cone: false | `theorem_3_9_1_printed_false` |
| Theorem 3.9.1, p. 160 | Corrected: nonnegative functions; cones that contain `-1`; the exact condition; bounded functions | `theorem_3_9_1_nonneg`, `theorem_3_9_1`, `theorem_3_9_1_exact`, `theorem_3_9_1_bounded` |
| Corollary 3.9.1(a), p. 161 | Stochastically increasing (decreasing) families and expectations | `corollary_3_9_1_a`, `corollary_3_9_1_a_decreasing` |
| Corollary 3.9.1(b), p. 161 | Stochastically supermodular (submodular) families and expectations | `corollary_3_9_1_b`, `corollary_3_9_1_b_submodular` |
| Corollary 3.9.1(c), p. 161 | Stochastically convex (concave) families and expectations | `corollary_3_9_1_c`, `corollary_3_9_1_c_concave` |
| Corollary 3.9.1, p. 161 | Versions for functions that are increasing on the support | `corollary_3_9_1_a_support`, `corollary_3_9_1_a_decreasing_support`, `corollary_3_9_1_b_support`, `corollary_3_9_1_b_submodular_support` |
| Lemma 3.9.1(a), p. 161 | Families on the real line and closed sets of functions | `lemma_3_9_1_a` |
| Lemma 3.9.1(b), p. 161 | Stochastically increasing (decreasing) | `lemma_3_9_1_b`, `lemma_3_9_1_b_decreasing` |
| Lemma 3.9.1(c), p. 161 | Stochastically supermodular (submodular) | `lemma_3_9_1_c`, `lemma_3_9_1_c_submodular` |
| Lemma 3.9.1(d), p. 161 | Stochastically convex (concave) | `lemma_3_9_1_d`, `lemma_3_9_1_d_concave` |
| Example 3.9.1(a), p. 162 | Weibull and exponential distributions | `example_3_9_1_a`, `example_3_9_1_a_exponential`, `weibull_exists` |
| Example 3.9.1(b), p. 162 | Uniform distributions | `example_3_9_1_b`, `uniform_exists` |
| Example 3.9.1(c), p. 162 | Bernoulli distributions | `example_3_9_1_c`, `example_3_9_1_c_unique`, `bernoulliLaw_cdf` |
| p. 162 | Two independent stochastically increasing vectors form a stochastically increasing vector | `claim_3_9_product_increasing` |
| Example 3.9.2, p. 162 | The sum of two independent stochastically convex variables need not be stochastically convex | `example_3_9_2`, `example_3_9_2_cdf`, `example_3_9_2_vector` |
| Lemma 3.9.2, p. 162 | Stochastically supermodular families from decreasing and convex ones | `lemma_3_9_2`, `families_instance` |
| Lemma 3.9.3, p. 163 | A stochastically supermodular family with two decisions | `lemma_3_9_3`, `lemma_3_9_3_sublattice` |

## Subsection 3.9.2, Markov Decision Processes (pp. 163-169)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 163-164 | The decision process | `DecisionModel`, `IsRegular`, `MeasurableValues`, `MeasurableData`, `claim_3_9_measurable_values` |
| (3.9.1)-(3.9.2), p. 164 | The recursion for `f_i(t)` and `g_i(x, t)` | `equation_3_9_1`, `equation_3_9_2` |
| p. 164 | `f_i` and `g_i` are the maximal expected present values | `claim_3_9_value_is_maximum`, `claim_3_9_post_value_is_maximum` |
| p. 164 | `f_i` and `g_i` are bounded; the sets of optimal decisions are nonempty | `claim_3_9_bounded`, `claim_3_9_optimal_nonempty` |
| Lemma 3.9.4, p. 164 | `f_i(t)` is increasing in the state | `IncreasingModel`, `lemma_3_9_4`, `lemma_3_9_4_post` |
| p. 165 | The components of the state are complementary | `claim_3_9_states_complementary` |
| p. 165 | Literature on other dynamic programming models (Amir; Amir, Mirman and Perkins) | not formalised (survey) |
| Theorem 3.9.2(a), p. 165 | `g_i(x, t)` is supermodular | `SupermodularModel`, `theorem_3_9_2_a` |
| Theorem 3.9.2(b), p. 165 | `f_i(t)` is supermodular | `theorem_3_9_2_b` |
| Theorem 3.9.2(c), p. 165 | The set of optimal decisions is increasing in the state | `theorem_3_9_2_c` |
| Theorem 3.9.2(d), p. 165 | Greatest and least optimal decisions exist and are increasing | `theorem_3_9_2_d` |
| Theorem 3.9.2, p. 165 | Concrete data | `theorem_3_9_2_instance` |
| (3.9.3), p. 166 | The stationary process and the recursion on the horizon | `stationaryModel`, `claim_3_9_horizon_shift`, `equation_3_9_3` |
| p. 166 | Uniform convergence as the horizon goes to infinity | `claim_3_9_uniform_convergence`, `stationary_rate` |
| (3.9.4), p. 166 | The optimality equation | `equation_3_9_4` |
| p. 166 | The limit is the maximal present value over an infinite horizon (Blackwell) | `claim_3_9_infinite_value_exists`, `claim_3_9_blackwell` |
| p. 166 | The limit is increasing and supermodular | `claim_3_9_limit_increasing`, `claim_3_9_limit_supermodular` |
| (3.9.5), p. 166 | Optimal decisions are the maximizers of `g(x, t)` | `stationaryPost`, `claim_3_9_stationary_optimal` |
| p. 166 | Optimal decisions over an infinite horizon are increasing in the state | `claim_3_9_infinite_decisions` |
| p. 166 | A random environment as a component of the state | `EnvironmentModel`, `EnvironmentIncreasing`, `EnvironmentSupermodular`, `claim_3_9_environment_value`, `claim_3_9_environment_a`, `claim_3_9_environment_b`, `claim_3_9_environment_c`, `claim_3_9_environment_infinite`, `claim_3_9_environment_instance` |
| p. 166 | Literature (Jorgenson, McCall and Radner) | not formalised (survey) |
| Example 3.9.3, p. 167 | Optimal advertising decreases with past sales | `example_3_9_3_return`, `example_3_9_3`, `example_3_9_3_instance` |
| Example 3.9.4, pp. 167-168 | Optimal prices increase with past sales | `example_3_9_4_return`, `example_3_9_4`, `example_3_9_4_instance` |
| Example 3.9.5, pp. 168-169 | Optimal maintenance decisions increase with the state | `MaintenanceModel`, `maintenance_difference`, `example_3_9_5`, `example_3_9_5_instance` |
| Example 3.9.5, pp. 168-169 | For `m = 1` the distributions are stochastically supermodular; for `m > 1` they may not be | `example_3_9_5_supermodular`, `example_3_9_5_not_supermodular` |

## Section 3.10, Stochastic Inventory Problems and Supermodularity-Preserving Stochastic Transformations (p. 169)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 169 | Overview of the two subsections | not formalised (announcement) |
| p. 169 | Functions are Borel measurable and integrable when needed | hypotheses of each result; `preserving_integrable` |

## Subsection 3.10.1, Supermodularity-Preserving Stochastic Transformations (pp. 169-170)

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 3.10.1, p. 169 | The expectation of `f(x, t, w)` with respect to `F_t` is supermodular in `(x, t)` | `theorem_3_10_1`, `theorem_3_10_1_submodular` |
| Corollary 3.10.1, p. 170 | `∫ f(x - w, t) dF_t(w)` on the line, `f` concave in the first variable | `corollary_3_10_1`, `corollary_3_10_1_submodular` |
| Corollary 3.10.2, p. 170 | `∫ f(x + w, t) dF_t(w)` on `ℝⁿ`, `f` convex in each `z_i` | `corollary_3_10_2` |

## Subsection 3.10.2, Stochastic Inventory Problems (pp. 170-174)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 170-171 | The model with `n` products and `m` periods | `InventoryModel`, `freeProduction` |
| p. 171 | The discount factor `γ = 1 / (1 + β)` | `claim_3_10_discount_factor` |
| p. 171 | `f_i(x, t)` is the least expected present value of the costs of the periods `i, …, m` | `InventoryModel.planCost`, `IsPlan`, `claim_3_10_minimal_cost` |
| p. 171 | All minima are attained | `MinimaAttained`, `WellPosed`, `wellPosed_of_attained`; from conditions on the data: `GrowthConditions`, `growth_wellPosed`, `growth_minimaAttained` |
| (3.10.1), p. 171 | The recursion for `f_i(x, t)` | `InventoryModel.f`, `equation_3_10_1` |
| p. 171 | Literature (Karlin 1960) | not formalised (survey); the case of a single product is `theorem_3_10_2_c`, `theorem_3_10_3_c` |
| p. 171 | Optimal levels after production increase with the level before production | `claim_3_10_initial_inventory`, `claim_3_10_initial_inventory_single`, `claim_3_10_initial_inventory_several` |
| p. 170 | The analysis can be modified to include an upper bound on production | `claim_3_10_upper_bound_convex`, `claim_3_10_upper_bound_single`, `claim_3_10_upper_bound_several`, `claim_3_10_upper_bound_critical_level` |
| pp. 170-171 | Bounds on the net inventory level could affect feasibility | not formalised (verbal remark) |
| p. 172, proof | Convexity is preserved under minimization (Dantzig 1955) | `inventory_convex_sInf`, `inventory_convex` |
| Theorem 3.10.2, p. 172 | The hypotheses, with concrete data | `ConvexCostConditions`, `theorem_3_10_2_instance` |
| Theorem 3.10.2(a), p. 172 | `f_i(x, t)` is convex in `x` | `theorem_3_10_2_a` |
| Theorem 3.10.2(b), p. 172 | `f_i(x, t)` is submodular in `(x, t)` | `theorem_3_10_2_b` |
| Theorem 3.10.2(c), p. 172 | The set of optimal levels after production is increasing in `(x, t)` | `theorem_3_10_2_c` |
| (3.10.2), p. 172 | The recursion for `g_i(x, t) = f_i(x, t) + c_{t,i} · x` | `equation_3_10_2`, `equation_3_10_2_single` |
| Theorem 3.10.3, p. 172 | The hypotheses, with concrete data | `SingleProductConditions`, `theorem_3_10_3_instance`, `theorem_3_10_3_instance_critical` |
| Theorem 3.10.3(a), p. 172 | `g_i(x, t)` is convex in `x` | `theorem_3_10_3_a` |
| Theorem 3.10.3(b), p. 172 | `g_i(x, t)` is submodular in `(x, t)` | `theorem_3_10_3_b` |
| Theorem 3.10.3(c), p. 173 | The set of optimal levels after production is increasing in `(x, t)` | `theorem_3_10_3_c` |
| p. 173 | With a critical level `x'` it is optimal to produce up to `x ∨ x'` | `criticalLevels`, `claim_3_10_critical_level`, `claim_3_10_order_up_to_optimal` |
| p. 173 | The critical levels are the minimizers over all real levels; they need not exist | `claim_3_10_critical_level_iff`, `claim_3_10_critical_level_may_not_exist`, `growth_critical_attained` |
| p. 173 | Critical levels can be selected increasing in `t` | `claim_3_10_critical_levels_increasing`, `claim_3_10_instance_conclusion` |
| Lemma 3.10.1, p. 173 | Linear holding and penalty costs are convex in `z` and submodular in `(z, t)` | `holdingPenaltyCost`, `lemma_3_10_1` |
| p. 173 | For these costs the hypotheses of Theorems 3.10.2 and 3.10.3 hold | `claim_3_10_conditions_convex`, `claim_3_10_conditions_single` |
| Theorem 3.10.4, p. 174 | The hypotheses, with concrete data | `SeveralProductsConditions`, `theorem_3_10_4_instance` |
| Theorem 3.10.4(a), p. 174 | `g_i(x, t)` is submodular in `(x, t)` | `theorem_3_10_4_a` |
| Theorem 3.10.4(b), p. 174 | The set of optimal vectors of levels is increasing in `(x, t)` | `theorem_3_10_4_b` |
