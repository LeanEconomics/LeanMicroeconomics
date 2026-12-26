# Source map: Transportation, lot sizes, production planning and minimum cuts (Sections 3.4-3.7)

Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998), Sections 3.4 to 3.7 (pp. 125-151). Lean names are relative to `Topkis.NetworksPlanning`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 3.4.1 Transportation Problem (pp. 125-129)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 125 | the transportation problem | `shippingCost`, `transportShipments`, `transportCost`; with cost `⊤` for infeasible problems `transportCostE` |
| p. 125 | total capacity at least total demand makes the problem feasible, and an optimal solution exists | `claim_3_4_feasible_iff` (an equivalence), `transport_optimal_exists` |
| pp. 125-126 | the dual problem | `transportDualFeasible`, `transportDualObjective`; duality `transport_duality`, `transport_duality_ereal`, `transport_certificate` |
| p. 126 | `g(S, D)` and `Y(S, D)` | `transportCost`, `transportDualSolutions` |
| p. 126 | `h(I, K)` and `Z(I, K)` for sets of factories and customers | `transportSetCost`, `transportSetCostE`, `transportSetDual` |
| p. 126 | adding a factory or a customer corresponds to raising its capacity or demand from `0` | `claim_3_4_zero_capacity` (nonnegative costs); false without them, `claim_3_4_zero_demand_printed_false` |
| pp. 126-127 | two factories are substitutes, two customers are substitutes, a factory and a customer are complements | `claim_3_4_factories_substitutes`, `claim_3_4_customers_substitutes`, `claim_3_4_factory_customer_complements` |
| pp. 126-127 | how the value of capacity and the cost of demand change with the other parameters | `claim_3_4_capacity_value`, `claim_3_4_demand_cost` |
| p. 127 | the same for sets of factories and customers | `claim_3_4_new_factory`, `claim_3_4_new_customer`, `claim_3_4_substitutes_complements_sets` |
| p. 127 | dual variables are the marginal changes of the optimal cost | `claim_3_4_dual_subgradient`, `claim_3_4_dual_marginal_capacity`, `claim_3_4_dual_marginal_demand` |
| p. 127 | Samuelson's version of part (b), with `-S` as the parameter | `claim_3_4_samuelson` |
| p. 127 | Shapley's results for the assignment problem | `claim_3_4_assignment` |
| p. 127 | Erlenkotter's version of part (b) | `claim_3_4_erlenkotter` |
| p. 127 | increasing differences for pairs are equivalent to part (a) | `claim_3_4_equivalent_differences`, `increasingDiffPiOn_iff_of_ordConnected` |
| pp. 127-128 | Akinc and Khumawala: an efficient algorithm for locating factories, based on factories being substitutes | algorithm claim, not formalised; the property it uses is `claim_3_4_new_factory` |
| p. 128 | Gale and Politof: a version of part (a) for more general networks | cited result without a statement, not formalised |
| Theorem 3.4.1(a), p. 128, `g` | `g(S, D)` is supermodular in `(-S, D)` | the parameters are not a lattice, `theorem_3_4_1_a_printed_false`; corrected `theorem_3_4_1_a`, `theorem_3_4_1_a_sublattice`, `theorem_3_4_1_a_ereal` |
| Theorem 3.4.1(a), p. 128, `h` | `h(I, K)` is supermodular in `(I' \ I, K)` | `theorem_3_4_1_a_sets_printed_false`; corrected `theorem_3_4_1_a_sets`, `theorem_3_4_1_a_sets_sublattice`, `theorem_3_4_1_a_sets_ereal` |
| Theorem 3.4.1(b), p. 128, `Y` | `Y(S, D)` is increasing in `(-S, D)` | `theorem_3_4_1_b` |
| Theorem 3.4.1(b), p. 128, `Z` | `Z(I, K)` is increasing in `(I' \ I, K)` | `extendDual`, `theorem_3_4_1_b_sets`, in real prices `theorem_3_4_1_b_sets_real`; with zero capacities and demands `theorem_3_4_1_b_sets_zero` |
| Theorem 3.4.1(c), p. 128, `Y` | least optimal dual solutions exist and are increasing | `theorem_3_4_1_c_least`, `theorem_3_4_1_c` |
| Theorem 3.4.1(c), p. 128, `Z` | the same for sets of factories and customers | `theorem_3_4_1_c_sets_least`, `theorem_3_4_1_c_sets`, in real prices `theorem_3_4_1_c_sets_real` |
| p. 128, proof | the dual objective is supermodular, the dual feasible set and the set of dual solutions are sublattices | `claim_3_4_dual_objective_supermodular`, `claim_3_4_dual_sublattice`, `genDualSolutions_isSublattice` |
| p. 128, proof | only least elements: the dual solutions need not be bounded above | `transport_dual_translate`, `transport_dual_no_greatest` |
| p. 128 | without the change of sign of the capacity constraints the dual feasible set is not a sublattice | `claim_3_4_sign_needed` |
| p. 128 | the results of Chapter 2 do not apply to any version of the primal problem | informal; the feasible set of the primal need not be a sublattice, `claim_3_4_primal_not_sublattice` |
| p. 129 | the generalized transportation problem and its dual | `genShipments`, `genCost`, `genCostE`, `genDualFeasible`, `genDualSolutions`, `genTransport_duality`, `genTransport_duality_ereal` |
| p. 129 | the dual feasible set of the generalized problem is a sublattice | `claim_3_4_generalized_dual_sublattice` |
| p. 129 | Theorem 3.4.1 for the generalized problem, capacities and demands | `claim_3_4_generalized_a`, `claim_3_4_generalized_a_ereal`, `claim_3_4_generalized_b`, `claim_3_4_generalized_c`, `claim_3_4_generalized_c_least` |
| p. 129 | Theorem 3.4.1 for the generalized problem, sets of factories and customers | parts (a) and (b): `claim_3_4_generalized_a_sets`, `claim_3_4_generalized_b_sets`; least elements from `claim_3_4_generalized_c_least` |

## Section 3.4.2 Transshipment Problem (pp. 129-131)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 129 | the two-stage transshipment problem | `transshipPlans`, `transshipPlanCost`, `transshipCost`, `transshipCostE`; with sets of factories, warehouses and customers `transshipSetCost` |
| pp. 129-130 | with fixed warehouses it is a transportation problem with costs `min_j (a i j + b j k)` | `claim_3_4_transshipment_equivalence`, `viaCost`, `pathCost_spec`, `transshipSetCost_eq_transport` |
| p. 130 | in an optimal plan everything goes through a warehouse with the cheapest path | `claim_3_4_transshipment_cheapest` |
| p. 130 | part (a) of Theorem 3.4.1 for factories and customers in the transshipment problem | `claim_3_4_transshipment_a`, `claim_3_4_transshipment_a_real`, `claim_3_4_transshipment_substitutes` |
| p. 130 | with upper bounds on the flows through the warehouses the dual feasible set is not a sublattice | `transshipBoundedDualFeasible`, `transship_bounded_weak_duality`, `claim_3_4_bounded_dual_not_sublattice`; without bounds it is one, `claim_3_4_transship_dual_sublattice` |
| p. 130 | the conditions of Theorems 2.7.6 and 2.8.2 are not necessary for complementarity | remark, not formalised here |
| p. 130 | Nagelhout and Thompson: an algorithm for locating warehouses, claimed valid because warehouses are substitutes | algorithm claim, not formalised; the supposition is refuted by `example_3_4_1` |
| p. 130 | Topkis [1984b]: an example in which the algorithm of Nagelhout and Thompson does not locate warehouses optimally | algorithm claim, not formalised: neither the algorithm nor the example is in the book |
| Example 3.4.1, pp. 130-131 | two warehouses need not be substitutes | `example341Cost`, `example_3_4_1`, `transshipSetCost_certificate` |
| Example 3.4.2, p. 131 | a warehouse and a customer need not be complements | `example342Cost`, `example_3_4_2` |
| Example 3.4.3, p. 131 | a factory and a warehouse need not be complements | `example343Cost`, `example_3_4_3` |

## Section 3.5.1: Acyclic networks (pp. 131-134)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 132 | Networks, paths, cost of a path | `IsPath`, `pathCost`, `pathsTo` |
| p. 132 | Acyclic network with nodes `1, ..., n`; its set of edges is a sublattice | `acyclicEdge`, `acyclicEdges`, `claim_3_5_edges_sublattice` |
| p. 132, parenthesis | A more general acyclic network with an arbitrary set of edges, for which Theorem 3.5.1 needs the sublattice assumption separately | Not formalised: the book mentions this definition and does not use it |
| p. 132, (3.5.1) | The costs `f(i)` of the minimum cost paths satisfy the recursion; the recursion determines them | `PathRecursion`, `minPathCost`, `claim_3_5_recursion`, `claim_3_5_recursion_unique`, `claim_3_5_minPathCost` |
| p. 132 | The set `J(i)`; a minimum cost path to `i` is a minimum cost path to a node of `J(i)` with the last edge added | `optimalPredecessors`, `IsMinPath`, `claim_3_5_minPath_iff` |
| pp. 132-133 | Construction of a minimum cost path by tracing backwards | `backwardPath`, `claim_3_5_backwardPath` |
| p. 133 | Planning horizon: the initial part of the path does not depend on later costs | `claim_3_5_planning_horizon` |
| Theorem 3.5.1(a) | `J(i)` is increasing in `i` | `theorem_3_5_1_a` |
| Theorem 3.5.1(b) | The range of minimization can be reduced to `j(i-1), ..., i-1` | `theorem_3_5_1_b`, `theorem_3_5_1_b_replaces` |
| Theorem 3.5.1(c) | The greatest and the least element of `J(i)` are increasing in `i` | `theorem_3_5_1_c_greatest`, `theorem_3_5_1_c_least` |
| Theorem 3.5.1(d) | If `i-1` is in `J(i)`, minimum cost paths to later nodes can pass through `i-1` | `theorem_3_5_1_d` |
| Instance | A network with submodular costs | `network_instance` |

## Section 3.5.2: Dynamic economic lot size production models (pp. 134-138)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 134 | The problem of the firm: inventories, feasible plans, total cost | `inventory`, `claim_3_5_inventory_balance`, `feasiblePlans`, `planCost`, `IsOptimalPlan` |
| p. 134 | The minimum cost `f(i)` of the problem with `i-1` periods | `lotValue`, `lotValue_attained` |
| p. 135, (3.5.2) | The cost `c(i', i'')` | `lotCost` |
| p. 135 | Construction of a production vector from the recursion | `buildPlan` |
| p. 135 | Definition of an extreme point | `claim_3_5_extremePoint_iff` |
| Theorem 3.5.2(a) | Characterization of the extreme points | `LotForm`, `theorem_3_5_2_a`, `lotForm_iff` |
| Theorem 3.5.2(b) | Some optimal production vector is an extreme point; these satisfy the conditions of (a) | `theorem_3_5_2_b`, `theorem_3_5_2_b_form` |
| p. 136, proof of (b) | A concave function on a nonempty compact convex set has a minimum at an extreme point: false in general | `claim_3_5_compact_convex_not_enough` (counterexample), `extremePlans_finite`, `feasiblePlans_eq_convexHull` (what the proof uses instead) |
| Theorem 3.5.2(c) | `f(i)` can be computed from (3.5.1) with the costs (3.5.2) | `theorem_3_5_2_c`, `theorem_3_5_2_c_path` |
| Theorem 3.5.2(d) | The constructed production vector is optimal | `theorem_3_5_2_d` |
| Theorem 3.5.2(e) | `J(i+1)` is the set of last production periods of optimal vectors (of optimal extreme points) | `theorem_3_5_2_e`, `theorem_3_5_2_e_extreme` |
| p. 137, proof of (e) | An optimal vector with last production period `i'` gives an optimal extreme point with the same last period | `optimal_extreme_last` |
| p. 137 | Conditions on set-up, unit and holding costs that imply the assumptions of Corollary 3.5.1 | `setupCost`, `claim_3_5_setupCost_concave`, `claim_3_5_lotCost_submodular`, `claim_3_5_corollary_conditions` |
| p. 137 | Planning horizon | `corollary_3_5_1_d` |
| Corollary 3.5.1(a) | The set of last production periods is increasing | `corollary_3_5_1_a` |
| Corollary 3.5.1(b) | Reduced range of minimization | `corollary_3_5_1_b` |
| Corollary 3.5.1(c) | The latest and the earliest last production period are increasing | `corollary_3_5_1_c_latest`, `corollary_3_5_1_c_earliest` |
| Corollary 3.5.1(d) | Production levels before the planning horizon stay optimal | `corollary_3_5_1_d` |
| Instance | Costs and demands that satisfy all assumptions | `LotModel`, `lotModel_instance` |

## Section 3.6: Production planning (pp. 138-142)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 138-140 | The problem in production levels and in cumulative levels; the two formulations agree | `feasibleLevels`, `planningCost`, `minPlanningCost`, `optimalLevels`, `cumulative`, `claim_3_6_increment`, `claim_3_6_cumulative_increment`, `claim_3_6_reformulation` |
| p. 139 | Production in multiples of a unit through the constraint sets | Not formalised separately: the constraint sets are arbitrary closed subsets of the real line |
| Theorem 3.6.1(a) | Optimal cumulative production increases with the inventory bounds `(u, v)` | `theorem_3_6_1_a` |
| Theorem 3.6.1(b) | The optimal cost is submodular in `(u, v)` | `theorem_3_6_1_b` |
| p. 140 | The components of `(u, v)` are complements | `claim_3_6_bounds_complements`, `planning_complements` |
| Example 3.6.1 | Holding cost of the total volume and penalty costs; a fixed charge is allowed | `volumeCost`, `example_3_6_1`, `example_3_6_1_fixed_charge` |
| Theorem 3.6.2(a) | With one product, optimal cumulative production increases with cumulative demand | `theorem_3_6_2_a` |
| Theorem 3.6.2(b) | The optimal cost is submodular in `D`, and in the bounds of one period and the demand of another | `theorem_3_6_2_b`, `theorem_3_6_2_b_bounds` |
| p. 141 | Demands of distinct periods, and bounds and demand of distinct periods, are complements | `claim_3_6_demand_complements`, `claim_3_6_bounds_demand_complements` |
| p. 141 | Veinott's version of Theorem 3.6.2(a) by other methods | Not formalised: a reference to the literature |
| p. 142 | For the bounds and the demand of the same period the four sets are not sublattices in general | `claim_3_6_not_sublattice` |
| p. 142 | The optimal cost is convex in `(u, v, D)`; increasing marginal costs | `claim_3_6_convex`, `claim_3_6_marginal_costs` |
| Instance | Data that satisfy the assumptions of both theorems | `planning_instance` |

## Section 3.7.1: Minimum cut problem (pp. 142-146)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 143 | Capacitated network, cuts, cut capacity function, minimum cuts | `edgeCapacity`, `IsCut`, `cutCapacity`, `minCuts`, `minCutValue` |
| p. 143 | The cuts form a sublattice | `claim_3_7_cuts_sublattice` |
| p. 143 | The minimum cut problem is the dual of the maximum flow problem | `IsFlow`, `netOutflow`, `maxFlowValue`, `exists_max_flow`, `claim_3_7_max_flow_min_cut`, `maxFlowValue_eq` |
| Lemma 3.7.1 | The cut capacity function is submodular on the cuts, and on all sets of nodes (p. 143) | `lemma_3_7_1`, `lemma_3_7_1_univ`, `claim_3_7_cut_identity` |
| p. 144 | Unions and intersections of minimum cuts are minimum cuts; least and greatest minimum cut | `claim_3_7_minCuts_sublattice`, `claim_3_7_minCuts_extremes` |
| p. 145 | Decomposition of the parameterized cut capacity | `paramCapacity`, `claim_3_7_param_formula` |
| Lemma 3.7.2 | The cut capacity is submodular in `(X, c(s), -c(t))` | `lemma_3_7_2` |
| Theorem 3.7.1 | The minimum cut capacity is submodular in `(c(s), -c(t))` | `theorem_3_7_1` |
| p. 145 | Edges at the source are substitutes, edges at the sink are substitutes, an edge at the source and an edge at the sink are complements | `claim_3_7_source_substitutes`, `claim_3_7_sink_substitutes`, `claim_3_7_source_sink_complements`; for the maximum flow value `claim_3_7_flow_source_substitutes`, `claim_3_7_flow_sink_substitutes`, `claim_3_7_flow_complements` |
| Theorem 3.7.2 | Minimum cuts increase with `c(s)` and decrease with `c(t)` | `theorem_3_7_2`, `theorem_3_7_2_separate`, `theorem_3_7_2_networks` |
| p. 146 | The network with a node deleted | `minCutsIn`, `claim_3_7_deleted_network` |
| Corollary 3.7.1(a) | Minimum cuts decrease when a node that only the source precedes is deleted | `corollary_3_7_1_a` |
| Corollary 3.7.1(b) | Minimum cuts increase when a node that only the sink follows is deleted: false as printed, true after removal of the node from each minimum cut | `corollary_3_7_1_b`, `corollary_3_7_1_b_added`, `corollary_3_7_1_b_printed_false` |

## Section 3.7.2: Maximum closure problem (pp. 146-148)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 146 | Closures, weights, maximum closures; the closures form a sublattice | `IsClosure`, `closureWeight`, `maxClosures`, `maxClosureWeight`, `claim_3_7_closures_sublattice` |
| p. 147 | Picard's capacitated network | `selectionNetwork`, `closureCost`, `addSource` |
| Lemma 3.7.3(a) | `X` is a closure if and only if the capacity of `X ∪ {s}` is less than `γ` | `lemma_3_7_3_a` |
| Lemma 3.7.3(b) | The capacity of `X ∪ {s}` for a closure `X` | `lemma_3_7_3_b` |
| Lemma 3.7.3(c) | Maximum closures correspond to minimum cuts | `lemma_3_7_3_c` |
| Theorem 3.7.3 | The maximum weight is supermodular in the vector of weights | `theorem_3_7_3` |
| p. 147 | The weights are complements | `claim_3_7_weights_complements` |
| Theorem 3.7.4 | The maximum closures are increasing in the vector of weights | `theorem_3_7_4` |

## Section 3.7.3: Selection problem (pp. 148-150)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 148 | The profit function and the corresponding capacitated network | `selectionProfit`, `selectionNetwork`, `selectionNetwork_nonneg` |
| p. 148, (3.7.1) | The capacity of the cut `X ∪ {s}` | `claim_3_7_equation_1_sums`, `claim_3_7_equation_1` |
| Lemma 3.7.4 | The profit is supermodular in the selection | `lemma_3_7_4` |
| p. 149 | The activities are complementary | `claim_3_7_activities_complements` |
| Lemma 3.7.5 | Optimal selections correspond to minimum cuts; the formula for the optimal profit | `optimalSelections`, `maxProfit`, `lemma_3_7_5`, `lemma_3_7_5_value` |
| Theorem 3.7.5 | The maximum profit is supermodular in the returns | `theorem_3_7_5` |
| p. 149 | The returns are complements | `claim_3_7_returns_complements` |
| Theorem 3.7.6 | The optimal selections are increasing in the returns | `theorem_3_7_6` |
| p. 149 | The maximum profit is supermodular, and the optimal selections are increasing, in the set of available activities | `claim_3_7_available_activities` |
| pp. 149-150 | Requirements between activities as large costs | `claim_3_7_requirements` |
| p. 150 | Projects and facilities: the bipartite network, and the choice of facilities as a maximum closure problem (a minimum cut problem by Lemma 3.7.3) | `facilityRequirement`, `realizableProjects`, `facilityValue`, `claim_3_7_bipartite`, `claim_3_7_requirements_closure`, `claim_3_7_facilities`, `claim_3_7_facilities_closure` |

## Section 3.7.4: Equivalent combinatorial structures (pp. 150-151)

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 3.7.7 | Nonempty sublattices of the power set, sets of maximizers of supermodular functions, collections of minimum cuts without the source, and collections of maximum closures coincide | `theorem_3_7_7` |
| p. 151, proof | The closure problem that represents a sublattice | `sublattice_eq_maxClosures` |
| pp. 143, 150 | The same for maximizers of a supermodular function on a sublattice of the power set | `claim_3_7_maximizers_on_sublattice` |

## Computational complexity and algorithm claims (not formalised)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 133 | Monotonicity of the penultimate node may be used to reduce the computation in (3.5.1) | Not formalised: a statement on computational effort. The reduced recursion is `theorem_3_5_1_b_replaces` |
| p. 137 | Monotonicity of the last production period may be used to reduce the effort in computing optimal production vectors | Not formalised: a statement on computational effort. The reduced range is `corollary_3_5_1_b` |
| p. 142 | Efficient algorithms are available for finding optimal solutions of the minimum cut and maximum closure problems | Not formalised: correctness and complexity of algorithms are outside the scope |
| p. 143 | Efficient algorithms are available for the maximum flow problem | Not formalised: correctness and complexity of algorithms are outside the scope. The duality is `claim_3_7_max_flow_min_cut` |
| p. 143 | After a maximum flow has been found it is a simple matter to find the least and the greatest minimum cut | Not formalised: a statement on computational effort. The two cuts exist by `claim_3_7_minCuts_extremes` |
