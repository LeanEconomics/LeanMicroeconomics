# Source map: Activity optimization games (Sections 5.4-5.6)

Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998), Sections 5.4 to 5.6 (pp. 244-262). Lean names are relative to `Topkis.ActivityGames`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 5.4: activity optimization games (pp. 244-248)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 244-245 | Players, private and public activities, feasible levels `L`, `X(S)`, return `g(x, S)` | `coalitionSet`, `activityGraph`, `IsActivityGame`; a player without activities and a game without public activities are allowed |
| p. 245 | The zero vector is feasible for each coalition, so `X(S)` is nonempty | `claim_5_4_zero_feasible`, `claim_5_4_nonempty`; without private or public activities only the zero vector: `coalitionSet_eq_zero` |
| p. 245 | The return is bounded above for subsets `S` and `x` in `X(S)` | field `bddAbove`; `claim_5_4_bounded_iff` |
| p. 245 | Topkis [1987]: `g(x, S) = g₁(x) + g₂(S)` as a special case | `claim_5_4_separable` |
| p. 245 | `g(0, ∅) = 0` and `sup {g(x, ∅)} = 0` | fields `zero_return`, `public_return`; `claim_5_4_empty_iff` |
| (5.4.1), p. 245 | The characteristic function | `charFn` |
| p. 245 | Each `f(S)` is finite and `f(∅) = 0` | `claim_5_4_finite`, `claim_5_4_empty` |
| p. 245 | An activity optimization game is a cooperative game | with complementarity `claim_5_4_superadditive`; in general false: `claim_5_4_superadditive_printed_false` |
| p. 245 | Playable games; the supremum is attained and optimal levels exist | `IsPlayable`, `claim_5_4_attained`, `claim_5_4_optimal_exists`, `IsPlayable.bddAbove` |
| p. 245 | Activity optimization game with complementarity | `IsComplementaryActivityGame`; instances: the five games of Section 5.5 |
| p. 245 | The pairs `(x, S)` with `x ∈ X(S)` are a sublattice | `claim_5_4_graph_sublattice` |
| p. 245 | The activities are complementary, the players are complementary, and activities and players are complementary | `claim_5_4_complementarity` |
| p. 245 | `X(S)` is increasing in `S` | `claim_5_4_feasible_increasing` |
| Theorem 5.4.1, p. 246 | A game with complementarity is a convex game | `theorem_5_4_1` |
| Theorem 5.4.2, p. 246 | Optimal activity levels increase with the coalition; greatest and least optimal levels in playable games | `theorem_5_4_2`, `theorem_5_4_2_playable` |
| p. 246 | Greedy algorithm: after `f(S(π, j - 1))` with solution `x'`, it is enough to maximize over `X(S(π, j)) ∩ [x', ∞)` | `claim_5_4_reduced_domain`, `claim_5_4_reduced_value`, `claim_5_4_greedy_step` |
| p. 246 | The greedy algorithm needs the solution of `n` problems (5.4.1), and the smaller regions may decrease the required computational effort | out of scope (complexity) |
| Theorem 5.2.8 applied to these games | Population monotonic allocation schemes | `claim_5_4_population_monotonic` |
| p. 246 | Complementary parameter | `IsActivityParameter`, `activityParameter_iff` |
| pp. 246-247 | Its meaning for activity levels and coalitions | `claim_5_4_parameter_meaning` |
| Theorem 5.4.3, p. 247 | Optimal activity levels increase with the parameter; greatest and least optimal levels in playable games | `theorem_5_4_3`, `theorem_5_4_3_playable`; coalition and parameter together `claim_5_4_joint_increasing` |
| Theorem 5.4.4, p. 247 | The parameter is complementary for the games in characteristic function form | `theorem_5_4_4` |
| Corollary 5.4.1, p. 248 | Greedy payoffs and the Shapley value increase with the parameter | `corollary_5_4_1`; extreme points of the core `corollary_5_4_1_extremePoints` |
| p. 248 | Supermodular parameter | `IsSupermodularParameter` |
| Theorem 5.4.5, p. 248 | `f^t(S)` is supermodular in `t` | `theorem_5_4_5` |
| p. 248 | The results in the form used for the examples | `claim_5_4_statics`, `claim_5_4_parameter_statics` |

## Section 5.5: examples of activity optimization games (pp. 248-258)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 248 | Overview of the examples; the results of Sections 5.2 and 5.4 apply to each of them | the theorems below give a game with complementarity in each case |

## Section 5.5.1: general welfare game (pp. 249-250)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 249 | The model | `welfareOwner`, `welfareSet`, `welfareReturn`, `IsWelfareModel`; instance `welfareInstance_model` |
| p. 249 | The two forms of the characteristic function | `claim_5_5_1_charFn` |
| p. 249 | It is an activity optimization game | `claim_5_5_1_game` |
| p. 249 | It is playable under compactness and semicontinuity | `claim_5_5_1_playable` |
| p. 250 | Complementarity | `claim_5_5_1_complementarity`; the condition on `b` in the form of the book `claim_5_5_1_cost_condition` |
| p. 250 | Bounds on the difference between one good and a multiple of another define a sublattice | `claim_5_5_1_consumption_bounds` |
| p. 250 | Marginal costs of private goods are decreasing | `claim_5_5_1_marginal_cost` |
| p. 250 | Economies of scope; increasing returns to scale for private goods | `claim_5_5_1_scope`, `claim_5_5_1_returns_to_scale` |
| p. 250 | Public and private goods are complementary for each consumer | `claim_5_5_1_marginal_utility` |
| p. 250 | Convex game (Sharkey without public goods); optimal levels increase with the coalition | `claim_5_5_1_statics`; no public goods is the case of an empty type of public goods |
| p. 250 | Complementary parameter, and its consequences for optimal levels, extreme points of the core and the Shapley value | `claim_5_5_1_parameter`, `claim_5_5_1_parameter_statics` |
| p. 250 | Supermodular parameter, and supermodularity of the characteristic function | `claim_5_5_1_supermodular`, `claim_5_5_1_supermodular_charFn` |
| instance | One public and one private good: convex games, `f(S) = abs S - 1` | `welfareInstance_statics`, `welfareInstance_values` |

## Section 5.5.2: production game with common procurement of inputs (pp. 250-252)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 250-251 | The model | `procurementReturn`, `IsProcurementModel`; instance `procurementInstance_model` |
| p. 251 | The two forms of the characteristic function | `claim_5_5_2_charFn` |
| p. 251 | It is an activity optimization game, playable under compactness and semicontinuity | `claim_5_5_2_game`, `claim_5_5_2_playable` |
| p. 251 | Complementarity with concave input costs | `claim_5_5_2_complementarity` |
| p. 251 | Convex game; optimal production levels increase with the coalition | `claim_5_5_2_statics` |
| pp. 251-252 | Complementary parameter and its consequences | `claim_5_5_2_parameter`, `claim_5_5_2_parameter_statics` |
| p. 252 | Supermodular parameter and its consequence | `claim_5_5_2_supermodular`, `claim_5_5_2_supermodular_charFn` |
| p. 252 | `T` a sublattice of `ℝ^{n+k}` with one component for each firm and each input | `claim_5_5_2_separate_components` |
| instance | Quantity discounts: convex games, `f(S) = abs S - 1` | `procurementInstance_statics`, `procurementInstance_values` |

## Section 5.5.3: investment and production game (pp. 252-253)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 252 | The model | `investmentSet`, `investmentReturn`, `IsInvestmentModel`; instance `investmentInstance_model` |
| p. 252 | The two forms of the characteristic function | `claim_5_5_3_charFn` |
| p. 253 | It is an activity optimization game, playable under compactness and semicontinuity | `claim_5_5_3_game`, `claim_5_5_3_playable` |
| p. 253 | Complementarity with submodular production costs | `claim_5_5_3_complementarity` |
| p. 253 | The marginal cost of production decreases with the investment | `claim_5_5_3_marginal_cost` |
| p. 253 | Convex game; optimal investment and production increase with the coalition | `claim_5_5_3_statics` |
| p. 253 | Complementary parameter and its consequences | `claim_5_5_3_parameter`, `claim_5_5_3_parameter_statics` |
| p. 253 | Supermodular parameter and its consequence | `claim_5_5_3_supermodular`, `claim_5_5_3_supermodular_charFn` |
| instance | Investment that lowers unit costs: convex games, `f(S) = abs S - 1` | `investmentInstance_statics`, `investmentInstance_values` |

## Section 5.5.4: activity selection game (pp. 253-256)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 253 | The results are from Topkis [1983, 1987] | not formalised (references) |
| pp. 244, 253 | The trading game of Section 5.3.4 is a special case | `tradingOwner`, `tradingReturns`, `tradingCosts`, `claim_5_5_4_trading`; this is the instance of the model |
| pp. 253-254 | The model: private and public activities, returns and costs | `selectionLevels`, `selectionReturn`, `available`, `IsSelectionModel` |
| p. 254 | Vectors of zeros and ones correspond one-to-one to selections | `claim_5_5_4_selections`, `levels_mem_coalitionSet` |
| p. 254 | The profit is supermodular | `claim_5_5_4_profit_supermodular` |
| p. 254 | A playable activity optimization game with complementarity | `claim_5_5_4_game`, `claim_5_5_4_playable`, `claim_5_5_4_complementarity` |
| p. 254 | Each coalition solves a selection problem | `claim_5_5_4_charFn`, `claim_5_5_4_optimal` |
| p. 254 | Its solutions and its value from a minimum cut problem as in Lemma 3.7.5 | `penalizedReturns`, `claim_5_5_4_min_cut` |
| p. 254 | Applying the greedy algorithm involves solving `n` minimum cut problems | out of scope (complexity); the reduction for each coalition is `claim_5_5_4_min_cut` |
| p. 254 | Convex game; optimal selections increase with the coalition | `claim_5_5_4_statics` |
| pp. 254-255 | Returns that increase with a parameter, and the consequences | `claim_5_5_4_parameter`, `claim_5_5_4_parameter_statics` |
| p. 255 | Supermodular parameter and its consequence | `claim_5_5_4_supermodular`, `claim_5_5_4_supermodular_charFn` |
| p. 255 | `T` a sublattice of `ℝ^m` with one component for each activity | `claim_5_5_4_separate_components` |
| p. 255 | The vector of returns as the parameter | `claim_5_5_4_returns`; the admissible vectors need not be a lattice: `claim_5_5_4_returns_not_lattice` |
| p. 255 | The solution of the minimum cut problem appears to be a significant computational improvement over the ellipsoid method of Grötschel, Lovász and Schrijver [1981] for this convex game | out of scope (complexity) |
| p. 255 | For a feasible payoff vector, membership in the core is acceptability; the function `h(y, S, X)` | `coreGap`, `claim_5_5_4_accept_iff` |
| p. 255 | The network with `n + m + 2` nodes and its capacities | `membershipNetwork`, `claim_5_5_4_network` |
| p. 256, proof | `f(S)` is the payoff of `S` plus the maximum of `h(y, S, X)` over `X` | `claim_5_5_4_gap_value` |
| p. 256, proof | `y` is in the core iff `h(y, S, X) ≤ 0` for all `S` and `X` | `claim_5_5_4_core_iff` |
| p. 256, proof | The capacity of the cut `S ∪ X ∪ {s}` | `memberCut`, `claim_5_5_4_cuts`, `claim_5_5_4_cut_capacity` |
| p. 256, proof | Minimum cuts are the maximizers of `h`; `h(y, ∅, ∅) = 0`, so the maximum is nonnegative | `claim_5_5_4_cut_iff`, `coreGap_empty`, `claim_5_5_4_gap_nonneg` |
| Theorem 5.5.1, p. 256 | A minimum cut decides membership in the core and gives a violated inequality | `theorem_5_5_1`, `theorem_5_5_1_iff`, `claim_5_5_4_cut_exists` |
| p. 244 | Deng and Papadimitriou [1994]: the membership problem for the trading game by a minimum cut, a special case of the construction of Topkis [1983] | `claim_5_5_4_trading_membership`; their own network is not described in the book |

## Section 5.5.5: waste disposal game (pp. 256-258)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 256-257 | The model | `wasteSet`, `wasteReturn`, `IsWasteModel`; instance `wasteLinear_model` |
| p. 257 | The model of Shapley and Shubik [1969] with linear costs is a special case and a convex game | `claim_5_5_5_linear`, the values `claim_5_5_5_linear_values`; their inequalities between the slopes are not given in the book and are not needed |
| p. 257 | The two forms of the characteristic function | `claim_5_5_5_charFn` |
| p. 257 | It is an activity optimization game, playable under semicontinuity | `claim_5_5_5_game`, `claim_5_5_5_playable` |
| pp. 257-258 | Complementarity with increasing and concave purification costs | `claim_5_5_5_complementarity` |
| p. 258 | Convex game; optimal treatment levels increase with the coalition | `claim_5_5_5_statics` |
| p. 258 | Complementary parameter and its consequences | `claim_5_5_5_parameter`, `claim_5_5_5_parameter_statics`; the reach of the conditions `claim_5_5_5_parameter_constant`; instance `wasteInstance_statics` |
| p. 258 | Supermodular parameter and its consequence | `claim_5_5_5_supermodular`, `claim_5_5_5_supermodular_charFn` |

## Section 5.6: introduction (p. 258)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 258 | The games of this section "do not satisfy the formal conditions" of an activity optimization game with complementarity | `HasComplementaryForm`, `design_convex_of_supremum`, `claim_5_6_no_activity_form`; for the two examples `example_5_6_1_no_activity_form`, `example_5_6_2_no_activity_form`; instance `hasComplementaryForm_instance` |
| p. 258 | They need not be convex games and the core may be empty | `example_5_6_1_not_convex`, `example_5_6_1_core_empty`, `example_5_6_2_not_convex`, `example_5_6_2_core_empty` |

## Section 5.6.1: network design game (pp. 258-261)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 259 | The model: network, shipments, capacity costs, paths `P_i` and `Q_j` | `NetworkDesign`, `IsRoute`, `NetworkDesign.paths`, `IsNetworkDesign`; instance `hubNetwork_isNetworkDesign` |
| p. 259 | A coalition chooses capacities of minimum cost that satisfy the requirements of its members | `IsShipment`, `Accommodates`, `claim_5_6_design_problem` |
| p. 259 | There is an optimal solution that is an extreme point flow | `claim_5_6_design_extreme_optimal` |
| p. 259 | In an extreme point flow all units of each player travel on the same path | `claim_5_6_design_extreme` (with the converse), `isShipment_extremePoints`, `flow_decomposition` |
| p. 259 | `C(S)`, a minimum over the choices of paths, and `f(S) = ∑ r_i - C(S)` | `pathCost`, `minCost`, `designGame`, `claim_5_6_design_attained` |
| p. 259 | The game is a cooperative game (superadditive) | `claim_5_6_design_cooperative` |
| p. 259 | The marginal cost of capacity decreases | `claim_5_6_design_marginal_cost` |
| pp. 259-260 | The conjecture that the game is convex is false | `example_5_6_1_not_convex` |
| p. 259 | Topkis [1980], Sharkey [1982c] on versions of the example | not formalised (references) |
| Example 5.6.1, p. 260 | The network and its assumptions | `hubEdges`, `hubNetwork`, `hubNetwork_isNetworkDesign` |
| Example 5.6.1, p. 260 | `C(∅) = 0`, `C({i}) = 2`, `C({i, k}) = 2 + 2^α`, `C({1, 2, 3}) = 4 + 2^α` | `example_5_6_1_costs` |
| Example 5.6.1, p. 260 | `f({1,2,3}) + f({1}) - f({1,2}) - f({1,3}) = 2^α - 2 < 0` | `example_5_6_1_difference` |
| Example 5.6.1, p. 260 | `f` is not supermodular and the game is not convex | `example_5_6_1_not_supermodular`, `example_5_6_1_not_convex` |
| Example 5.6.1, pp. 260-261 | The core is empty | `example_5_6_1_core_empty` |
| p. 261 | Extension with paths restricted to subsets `P'_i` of `P_i` | `minCost`, `designGame` with sets `P`; `claim_5_6_design_attained`, `claim_5_6_design_cooperative` |
| p. 261 | With a single path for each player the game is convex | `claim_5_6_design_single_formula`, `claim_5_6_design_single_path`; instance `claim_5_6_design_single_instance` |

## Section 5.6.2: max-min game (pp. 261-262)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 261-262 | The model: strategies, zero-sum returns, players I and II | `joinStrategies`, `coalitionReturn`, `IsZeroSumGame`, `isZeroSumGame_of_finite`; instance `exampleGame_isZeroSumGame` |
| p. 262 | The return of player II is the negative of the return of player I | `claim_5_6_maxmin_opponent` |
| p. 262 | `f(S)` as a max-min problem; minimum and maximum are attained | `securityLevel`, `maxMinGame`, `claim_5_6_maxmin_attained`, `maxMinGame_eq` |
| p. 262 | `f` is superadditive (Von Neumann and Morgenstern) | `claim_5_6_maxmin_cooperative`, `claim_5_6_maxmin_univ` |
| Example 5.6.2, p. 262 | Each `g_i` and `-g_i` is concave, convex, supermodular and submodular | `exampleReturn`, `exampleReturn_apply`, `example_5_6_2_well_behaved` |
| Example 5.6.2, p. 262 | The values of `f` | `example_5_6_2_values`, general form `exampleGame_eq` |
| Example 5.6.2, p. 262 | `f({1,2,3}) + f({1}) - f({1,2}) - f({1,3}) = -1`; `f` is not supermodular; the game is not convex | `example_5_6_2_difference`, `example_5_6_2_not_supermodular`, `example_5_6_2_not_convex` |
| Example 5.6.2, p. 262 | The core is empty | `example_5_6_2_core_empty` |
| p. 262 | The characteristic function is the same with `X_1 = X_2 = X_3 = [0, 1]` | `claim_5_6_example_interval` |
| p. 262 | The example is unaffected by mixed strategies | `claim_5_6_example_mixed`, `claim_5_6_example_jointMixed`; general results `claim_5_6_mixed_eq`, `claim_5_6_jointMixed_eq` |
| pp. 261-262 | The value of the two-player zero-sum game with mixed strategies (background, not in the book) | `claim_5_6_jointMixed_value`, `claim_5_6_jointMixed_cooperative`, `claim_5_6_mixed_cooperative` |
| pp. 258-262 | Claims on computational complexity | none in this section |
