# Source map: Convex games (Sections 5.1-5.3)

Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998), Sections 5.1 to 5.3 (pp. 207-244). Lean names are relative to `Topkis.ConvexGames`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 5.1: introduction, definitions and notation (pp. 207-211)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 207-208 | Overview of the chapter | not formalised (summary of later sections) |
| p. 207 | The greedy algorithm is "remarkably simple, effective, and efficient" | out of scope (complexity) |
| p. 208 | Cooperative game, coalition, superadditive, subgame, convex game | `IsCooperativeGame`, `IsConvexGame`; subgames by a set `N` of players, or as `restrictGame` |
| p. 208 | A subgame of a cooperative game is a cooperative game | `claim_5_1_subgame` |
| p. 209 | A game is convex iff the marginal value of each player increases with the coalition | `claim_5_1_convex_iff_marginal` |
| p. 209 | Supermodular with `f(∅) = 0` implies superadditive | `claim_5_1_convex_superadditive` |
| p. 209 | Payoff vector, acceptable, feasible, core | `AcceptableOn`, `coreOn`, `core`, `mem_core` |
| p. 209 | The core need not be nonempty | `majorityGame`, `claim_5_1_core_empty` |
| p. 209 | Large core; payoffs with given upper bounds | `LargeCoreOn`, `claim_5_1_large_core` |
| p. 209 | Totally large core | `TotallyLargeCore` |
| p. 209 | Cost games and the equivalent game `-c` | `claim_5_1_cost_game`, `claim_5_1_cost_game_cooperative`; as printed false: `claim_5_1_cost_game_printed_false` |
| p. 210 | Polymatroid rank function, polymatroid (5.1.1), base | `IsPolymatroidRank`, `polymatroid`, `polymatroidBase`; instance `isPolymatroidRank_instance` |
| p. 210 | Relation of the bases of polymatroids and the cores of convex games | `claim_5_1_base_eq_core`, `claim_5_1_core_eq_base`, `claim_5_1_core_translate` |
| p. 210 | Permutations, the `n!` permutations, `S(π, j)` | `ahead`, `claim_5_1_card_permutations`, `ahead_succ`, `card_ahead`, `exists_perm_of_chain` |
| p. 210 | Greedy algorithm; the payoff is the marginal value when joining the players before | `greedy`, `greedy_apply`, `greedy_eq_marginal` |
| p. 210 | Shapley's axioms; existence and uniqueness of the value | `IsShapleyRule`, `shapley_isShapleyRule`, `shapleyRule_unique`, `claim_5_1_shapley_unique`, `claim_5_1_shapley_unique_convex` |
| p. 210 | Formula of the Shapley value, a weighted average of marginal values | `shapley`, `shapley_eq`, `claim_5_1_shapley_weights` |
| p. 210 | The Shapley value is the average of the `n!` greedy payoff vectors | `claim_5_1_shapley_average` |
| p. 210 | The Shapley value is feasible, but need not be acceptable or in the core | `claim_5_1_shapley_feasible`, `marketGame`, `claim_5_1_shapley_not_in_core` |
| p. 211 | Role of the core and the Shapley value; references | not formalised (survey) |

## Section 5.2.1: the core and the greedy algorithm (pp. 211-221)

| Source | Claim | Lean |
| --- | --- | --- |
| general | The core is a compact convex set, with bounds for each player | `core_convex`, `core_isClosed`, `core_isCompact`, `core_bounds` |
| Theorem 5.2.1(a), p. 211 | The greedy payoffs of a convex game are in the core | `theorem_5_2_1_a` |
| Theorem 5.2.1(b), p. 211 | The core of a convex game is nonempty | `theorem_5_2_1_b` |
| Theorem 5.2.1(c), p. 211 | The Shapley value of a convex game is in the core | `theorem_5_2_1_c` |
| Lemma 5.2.1(a), p. 213 | The first `j` players receive `f(S(π, j))` | `lemma_5_2_1_a`, `greedy_sum_ahead` |
| Lemma 5.2.1(b), p. 213 | The greedy payoffs maximize the payoff of all sets of last players | `lemma_5_2_1_b` |
| Lemma 5.2.1(c), p. 213 | They maximize `(y_{π(n)}, …, y_{π(1)})` lexicographically | `lemma_5_2_1_c`, strict form `lemma_5_2_1_c_strict` |
| Lemma 5.2.2, p. 214 | Strictly supermodular iff the `n!` greedy payoff vectors are distinct | `lemma_5_2_2`; instance `squareGame_isConvexGame` |
| (5.2.1), p. 215 | Payoffs after two consecutive players change places | `exchange`, `exchangeGain`, `greedy_exchange_fst_eq`, `greedy_exchange_snd_eq`, `greedy_exchange_of_ne` |
| p. 215 | A linear function on the core is maximized by a greedy payoff vector | `claim_5_2_linear_max`, general form `core_weighted_max` |
| p. 215 | The same for a polymatroid (Edmonds) | `truncatedGreedy`, `claim_5_2_polymatroid_linear_max` |
| p. 215 | Lexicographic maximization over a polymatroid | `claim_5_2_polymatroid_lex_max` |
| p. 216 | There is a permutation with `r^{π(1)} ≤ … ≤ r^{π(n)}` lexicographically | `claim_5_2_exists_lex_permutation` |
| p. 216 | It is "straightforward" to find this permutation | out of scope (complexity) |
| Theorem 5.2.2, p. 216 | The greedy algorithm solves lexicographic linear programs over the core | `theorem_5_2_2` |
| p. 216 | Dunstan and Welsh: if the greedy algorithm is optimal over (5.1.1), `g` is submodular | `claim_5_2_polymatroid_converse` |
| Theorem 5.2.3, p. 216 | If all greedy payoff vectors are in the core, the game is convex | `theorem_5_2_3`, `theorem_5_2_3_iff` |
| Theorem 5.2.4(a), p. 217 | The extreme points of the core are the greedy payoff vectors | `theorem_5_2_4_a` |
| p. 217 | The same for polymatroids (Edmonds) | `claim_5_2_polymatroid_extremePoints` |
| p. 217 | At most `n!` extreme points; exactly `n!` iff strictly supermodular | `claim_5_2_extreme_count`, `claim_5_2_extreme_count_eq_iff` |
| Theorem 5.2.4(b), p. 217 | The core consists of the convex combinations of at most `n + 1` greedy payoff vectors | `theorem_5_2_4_b`, `convexHull_greedy`; with `n` vectors `theorem_5_2_4_b_sharp` |
| p. 218 | `f_{g,ε}` and the `g`-`ε`-core | `epsGame`, `epsCore`, `claim_5_2_epsGame_not_cooperative` |
| p. 218 | Examples `g(S) = 1` and `g(S) = abs S` for `1 ≤ abs S ≤ n - 1` | `claim_5_2_interior_one`, `claim_5_2_interior_card` |
| p. 218 | Payoffs of coalitions in the `g`-`ε`-core | `claim_5_2_epsCore_payoff` |
| p. 218 | In a convex game `f(S)` is the greatest lower bound of the payoff of `S` in the core | `claim_5_2_least_payoff` |
| p. 218 | The largest `ε` for which `f_{g,ε}` is a convex game | `claim_5_2_largest_epsilon` |
| p. 218 | Below the bound the greedy algorithm generates the extreme points of the `g`-`ε`-core | `claim_5_2_epsCore_extremePoints`; `ε ≥ 0` is needed: `claim_5_2_negative_epsilon` |
| p. 218 | Above the bound some greedy payoff vector is not in the `g`-`ε`-core | `claim_5_2_epsCore_above` |
| Theorem 5.2.5, pp. 218-219 | `f_{g,ε}` is supermodular iff `ε ≤ min {ε₁, ε₂}` | `IsInteriorSupermodular`, `epsOne`, `epsTwo`, `epsOne_attained`, `epsTwo_attained`, `theorem_5_2_5`, `theorem_5_2_5_convexGame` |
| p. 220 | The core of a convex game is large (Sharkey) | `convexGame_largeCore` |
| p. 220 | A subgame of a convex game is a convex game | `claim_5_2_subgame_convex` |
| Theorem 5.2.6, p. 220 | A cooperative game is convex iff it has a totally large core | `theorem_5_2_6`, `theorem_5_2_6_large`, `theorem_5_2_6_convex` |

## Section 5.2.2: games with a parameter (pp. 221-223)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 221 | Complementary parameter; the description by differences | `IsComplementaryParameter`, `claim_5_2_complementary_iff`; instance `complementaryParameter_instance` |
| p. 221 | Marginal values increase with a complementary parameter | `claim_5_2_complementary_marginal_iff` |
| Theorem 5.2.7(a), p. 221 | The greedy payoffs increase with the parameter | `theorem_5_2_7_a` |
| Theorem 5.2.7(b), p. 221 | The Shapley value increases with the parameter | `theorem_5_2_7_b` |
| Theorem 5.2.7(c), p. 221 | `α ↦ ∑ α(π) y(π)` is linear and maps the weights onto the core; it increases with the parameter for fixed `α ≥ 0` | `theorem_5_2_7_c`, `greedyCombination`, `theorem_5_2_7_c_onto`, `theorem_5_2_7_c_monotone` |
| p. 222 | A vector of the core for one parameter extends to an increasing family of vectors of the cores | `claim_5_2_core_selection`, `claim_5_2_core_comparison` |
| p. 222 | Ichiishi [1990] on pairs of games with ordered cores | not formalised (cited without a precise statement) |
| p. 222 | Population monotonic allocation scheme; its payoffs are in the cores of the subgames | `IsPopulationMonotonic`, `claim_5_2_populationMonotonic_core` |
| Theorem 5.2.8(a), p. 223 | The greedy payoffs of the subgames are such a scheme | `theorem_5_2_8_a` |
| Theorem 5.2.8(b), p. 223 | The Shapley values of the subgames are such a scheme | `shapleyOn`, `shapleyOn_eq_shapley_restrict`, `theorem_5_2_8_b` |
| p. 223, in the proof | Each permutation of `N'` corresponds to `(abs N'')! / (abs N')!` permutations of `N''` | not formalised (step of the printed proof; the Lean proof is different) |

## Section 5.2.3: validation and membership (pp. 223-227)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 223-224 | The core has `2^n` inequalities; more than `10^12` for 40 players | `claim_5_2_constraint_count` |
| p. 224 | Deng and Papadimitriou [1994]: problems on the core of the trading game are tractable for convex games and generally intractable otherwise | out of scope (complexity) |
| p. 224 | Definitions of strongly polynomial, polynomial and `O(g(k))` running times | out of scope (complexity) |
| p. 225 | The greedy algorithm runs in time `O(n)` | out of scope (complexity) |
| p. 225 | Its output is in the core and is an extreme point | `theorem_5_2_1_a`, `theorem_5_2_4_a`, `greedy_extreme` |
| p. 225 | Lexicographic maximization of `m` linear functions over the core takes time `O(m n log n)`, for sorting the coefficients | out of scope (complexity); the method is `theorem_5_2_2` |
| p. 225 | Certificate for an extreme point: a permutation `π` with `y' = y(π)` | `claim_5_2_extreme_certificate` |
| p. 225 | This certificate is checked in time `O(n)` | out of scope (complexity) |
| p. 225 | Certificate for a vector that is not an extreme point: a tight set `S' ≠ N` with no tight set `S' ∪ {i'}` | `claim_5_2_not_extreme_certificate` |
| p. 225 | This certificate is checked in time `O(n)` | out of scope (complexity) |
| p. 225 | Certificate for a member of the core: `n + 1` permutations and weights | `theorem_5_2_4_b` |
| p. 225 | This certificate is checked in time `O(n^2)` | out of scope (complexity) |
| p. 225 | Certificate for a vector outside the core: `y'(N) ≠ f(N)` or a violated inequality | `claim_5_2_not_mem_core_iff` |
| p. 225 | This certificate is checked in time `O(n)` | out of scope (complexity) |
| p. 226 | Deciding whether a vector is an extreme point, and finding the permutation, takes time `O(n^2)` | out of scope (complexity); correctness is `theorem_5_2_11` |
| p. 226 | Strongly polynomial membership algorithms: activity selection games (Topkis [1983]), matroid polyhedra (Cunningham [1984]), two network synthesis games (Tamir [1991]) | out of scope (complexity; cited) |
| p. 226 | `g(S) = f(S) - y'(S)` is supermodular | `excess`, `claim_5_2_excess_supermodular` |
| pp. 226-227 | For a maximizer `S'` of `g`: `y'` is in the core iff `g(S') ≤ 0`; otherwise `S'` is a violated inequality | `claim_5_2_core_iff_max_excess` |
| p. 227 | The ellipsoid method maximizes a supermodular set function, and so decides membership in the core, in polynomial time (Grötschel, Lovász and Schrijver [1981]) | out of scope (complexity) |
| p. 227 | A strongly polynomial method is not known | out of scope (complexity; a remark on the literature of 1998) |

## Section 5.2.3: tight sets and the relation of a payoff vector (pp. 227-228)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 227 | `y`-tight sets; for `y` in the core they are the maximizers of `f(S) - y(S)` | `IsTight`, `claim_5_2_tight_iff_max` |
| p. 227 | The `y`-tight sets form a sublattice | `claim_5_2_tight_sublattice`, `isTight_union_inter` |
| p. 227 | Conversely, each sublattice with `∅` and `N` is the family of tight sets for some convex game and some vector of its core | `sublatticeGame`, `sublatticeGame_isGreatest`, `claim_5_2_tight_converse` |
| p. 227 | The set `B(y, i)`, with the convention for the empty intersection | `tightHull`, `mem_tightHull` |
| p. 228 | `i ∈ B(y, i)` if `B(y, i)` is not empty, and so for `y` in the core | `claim_5_2_self_mem_of_nonempty`, `claim_5_2_self_mem` |
| p. 228 | `B(y, i)` is tight for `y` in the core | `claim_5_2_tightHull_tight` |
| p. 228 | The relation `≼^y`; `i' ≼^y i''` iff `i' ∈ B(y, i'')` when `B(y, i')` is not empty | `TightLE`, `claim_5_2_tightLE_iff` |
| p. 228 | The set `C(y, i)` of the players covered by `i` | `tightCovers`, `claim_5_2_covers_iff`; the printed formula: `claim_5_2_covers_printed_false` |
| p. 228 | Compatible permutations, their existence, and the construction by minimal elements | `IsCompatible`, `claim_5_2_exists_compatible`, `claim_5_2_compatible_iff_minimal` |
| p. 228 | The permutation `τ(π, i', i'')` and the payoffs after an exchange of consecutive players | `swapPlayers`, `swapPlayers_eq_exchange`, `claim_5_2_swap_payoffs` |

## Section 5.2.3: extreme points (pp. 228-232)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 229, in the proof | `≼^y` is reflexive and transitive | `claim_5_2_tightLE_preorder` |
| Theorem 5.2.9(a), p. 228 | For an extreme point `y` the relation `≼^y` is a partial order | `theorem_5_2_9_a` |
| Theorem 5.2.9(b), p. 229 | If `y` is in the core and `≼^y` is a partial order, then `y` is an extreme point | `theorem_5_2_9_b` |
| Theorem 5.2.9(c), p. 229 | A permutation compatible with `≼^y` generates the extreme point `y` | `theorem_5_2_9_c` |
| Theorem 5.2.9(d), p. 229 | A permutation that generates the extreme point `y` is compatible with `≼^y` | `theorem_5_2_9_d`, `theorem_5_2_9_cd` |
| Theorem 5.2.9(e), p. 229 | If `f` is strictly supermodular, then the players are a chain for each extreme point | `theorem_5_2_9_e` |
| Theorem 5.2.9(f), p. 229 | If the players are a chain for each extreme point, then `f` is strictly supermodular | `theorem_5_2_9_f` |
| p. 230 | For `i' ∈ C(y, i'')` a permutation generates `y` with `B(y, i'')` first, `i''` last in it and `i'` directly before `i''` | `claim_5_2_cover_permutation` |
| p. 230 | Extreme points that differ exactly in `i'` and `i''`: `i' ∈ C(y', i'')` iff `i'` is directly before `i''` in some permutation that generates `y'` | `claim_5_2_two_components` |
| p. 230 | Then `y'(i') < y''(i')`, `τ(π, i', i'')` generates `y''`, and `i'' ∈ C(y'', i')` | `claim_5_2_two_components_permutation` |
| Theorem 5.2.10, p. 230 | An extreme point `y'` maximizes `r · y` over the core iff `r` increases with the relation of `y'` | `theorem_5_2_10`; for all vectors of the core in one direction `le_of_max_of_tightLE` |
| Algorithm 5.2.1, p. 231 | The algorithm, for every admissible choice in step (b) | `AlgState`, `algStart`, `algStep`, `IsAdmissibleChoice`; instance `exists_admissibleChoice` |
| p. 231 | The algorithm can be implemented in time `O(n^2)` | out of scope (complexity) |
| Theorem 5.2.11, p. 231 | The algorithm terminates, in step (b) | `theorem_5_2_11_terminates`, `algorithm_final_unique` |
| Theorem 5.2.11, p. 231 | If `D ≠ N`, then `y` is not an extreme point; if `D = N`, then `y` is an extreme point, `y = y(π)` and `B_j = B(y, π(j))` | `theorem_5_2_11` |
| p. 232, in the proof | Numbers of iterations of the steps (b), (c), (d) | `theorem_5_2_11_terminates`, `claim_5_2_step_b_count`; step (b) as printed: `claim_5_2_step_b_printed_false` |

## Section 5.2.3: adjacent extreme points (pp. 232-235)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 232 | Polyhedra; the core is a polyhedron | `polyhedron`, `core_eq_polyhedron` |
| p. 232 | Adjacent extreme points, by line segments | `IsAdjacent`, `isAdjacent_iff_isExtreme` |
| p. 233 | Equivalent definition by the rank `n - 1` of the common equalities, for each polyhedron | `claim_5_2_adjacent_iff_rank`; for the core `claim_5_2_core_adjacent_iff_rank` |
| Theorem 5.2.12, p. 233 | Extreme points are adjacent iff they differ in exactly two components `i'`, `i''` and `i' ∈ C(y', i'')` | `theorem_5_2_12` |
| Theorem 5.2.12, p. 233 | The size `ε` of the difference | `theorem_5_2_12_step` |
| p. 234 | Adjacent extreme points correspond to pairs of players; at most `n(n-1)/2` | `claim_5_2_adjacent_count`, `claim_5_2_adjacent_le`; best bound `claim_5_2_adjacent_le_sharp`, `claim_5_2_adjacent_sharp_attained` |
| p. 234 | Exactly `n - 1` adjacent extreme points and covering pairs if `f` is strictly supermodular | `claim_5_2_adjacent_strict` |
| pp. 234-235 | An exchange of consecutive players leads to an adjacent extreme point or to the same one | `claim_5_2_exchange_adjacent` |

## Section 5.2.3: paths (pp. 235-238)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 235 | Path, path length, distance, diameter, (strictly) `r`-increasing paths | `IsPath`, `pathDistance`, `pathDiameter`, `IsIncreasingPath`, `IsStrictPath`; the minimum and the maximum exist: `theorem_5_2_13_d_attained` |
| p. 235 | For `r` with distinct components `r`-increasing paths are strictly `r`-increasing | `claim_5_2_distinct_strict` |
| p. 235 | Bounds for general polyhedra (Klee and Kleinschmidt [1987], Klee and Minty [1972]) | not formalised (cited without a precise statement) |
| p. 235 | A strictly `r`-increasing path to a given maximizer need not exist | `claim_5_2_no_strict_path`, `claim_5_2_no_strict_path_instance` |
| p. 235 | For `r` with distinct components the maximizer is unique and part (b) simplifies | `claim_5_2_distinct_unique`, `claim_5_2_distinct_path` |
| p. 236, in the proof | Integer components of the extreme points; replacing `r` by the ranks of its components | `claim_5_2_integer_extreme`, `valueRank`, `claim_5_2_rank_path_iff` |
| Theorem 5.2.13(a), p. 235 | `f` increasing with integer values: strictly `r`-increasing paths have length at most `(n-1) f(N)` | `theorem_5_2_13_a`; instance `theorem_5_2_13_a_instance` |
| Theorem 5.2.13(b), pp. 235-236 | An `r`-increasing path of length at most `n(n-1)/2` to a maximizer, strict up to the first maximizer | `theorem_5_2_13_b` |
| Theorem 5.2.13(c), p. 236 | `f` strictly supermodular: strictly `r`-increasing paths have length at most `n(n-1)/2` | `theorem_5_2_13_c_le` |
| Theorem 5.2.13(c), p. 236 | Equality for paths from the minimizer to the maximizer when `r` has distinct components | `theorem_5_2_13_c_eq` |
| Theorem 5.2.13(d), p. 236 | The diameter is at most `n(n-1)/2` | `theorem_5_2_13_d_le` |
| Theorem 5.2.13(d), p. 236 | It equals `n(n-1)/2` if `f` is strictly supermodular | `theorem_5_2_13_d_eq`; for each `n` `theorem_5_2_13_d_instance` |
| p. 238, in the proof | The distance for a permutation and the reversed one | `claim_5_2_distance_reversed`; all distances `claim_5_2_distance_strict` |

## Section 5.3: examples of convex games (pp. 238-244)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 238 | Overview of the four examples | not formalised (summary) |
| general | Shapley values of sums of games, of additive games, and of the games in which a coalition earns when it contains, or meets, a given coalition | `shapley_sum_games`, `shapley_add_games`, `shapley_neg_game`, `shapley_additive`, `shapley_unanimity`, `shapley_meeting` |

## Subsection 5.3.1: monopoly firm (pp. 238-239)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 238-239 | The firm, the consumers, the revenues that the firm wants, the game `f(S) = -c(∑ x⁽ⁱ⁾)` | `monopolyGame`, `IsStableRevenue` |
| p. 239 | The firm wants `-r` to be in the core | `claim_5_3_revenues_core` |
| Theorem 5.3.1(a), p. 239 | Different products and weak cost complementarity: the game is convex | `theorem_5_3_1_a`; instance `theorem_5_3_1_a_instance`, `squareCost_weak`; the assumption of different products is needed: `theorem_5_3_1_a_disjoint_needed` |
| Theorem 5.3.1(b), p. 239 | Cost complementarity: the game is convex | `theorem_5_3_1_b`; instance `theorem_5_3_1_b_instance` |
| p. 239, in the proof | The consumptions of `S' ∪ S''` and `S' ∩ S''` are the join and the meet | `claim_5_3_consumption_lattice` |
| p. 239, with Theorem 5.2.1 | Greedy payoffs and the Shapley value give such revenues | `claim_5_3_stable_revenues` |
| p. 239 | Sharkey and Telser: cost complementarity implies supportability, by a construction based on the greedy algorithm | `claim_5_3_greedy_prices`, `claim_5_3_supportable`; see also `lemma_2_6_3` in project 02 |

## Subsection 5.3.2: monotonic surplus sharing (pp. 240-241)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 240 | Surplus sharing problem and its game | `IsSurplusSolution`, `surplusGame`, `surplusGame_eq` |
| p. 240 | `f` is supermodular iff `q ≥ ∑ rᵢ`; the game is convex | `claim_5_3_surplus_convex_iff` (two or more agents), `claim_5_3_surplus_convex`; as printed false for one agent: `claim_5_3_surplus_convex_iff_printed_false`, `claim_5_3_surplus_one_agent` |
| p. 240 | The solutions are the vectors in the core | `claim_5_3_surplus_core` |
| p. 240 | Greedy payoffs | `lastPlayer`, `surplusTo`, `claim_5_3_surplus_greedy` |
| p. 240 | They are identical for the `(n - 1)!` permutations with the same last agent | `claim_5_3_surplus_permutations` |
| p. 240 | The `n` distinct greedy payoff vectors are the extreme points of the core and of the set of solutions | `claim_5_3_surplus_extremePoints`, `surplusTo_injective` |
| p. 240 | Shapley value, in two forms | `claim_5_3_surplus_shapley` |
| p. 240 | Monotonic surplus sharing problem | `IsMonotonicSurplusSolution`, `IsMonotonicSurplusData`; instance `monotonicSurplusData_instance` |
| p. 240 | Moulin [1989] on versions of the problem | not formalised (cited without a precise statement) |
| p. 241 | The conditions for `t` to be a complementary parameter | `claim_5_3_surplus_complementary`, `claim_5_3_surplus_complementary_iff` (two or more agents); one agent: `claim_5_3_surplus_complementary_one_agent` |
| p. 241 | The extreme points increase with `t` and solve the monotonic problem | `claim_5_3_surplus_extreme_monotone` |
| p. 241 | The same for the Shapley value | `claim_5_3_surplus_shapley_monotone` |
| p. 241 | Distribution by fractions `αᵢ` of the surplus, in two forms; it solves the monotonic problem | `surplusShare`, `claim_5_3_surplusShare_eq`, `claim_5_3_surplus_shares` |
| p. 241 | The extreme points and the Shapley value are special cases | `claim_5_3_surplusShare_special`; every solution has this form: `claim_5_3_surplusShare_iff` |

## Subsection 5.3.3: aircraft landing fee game (pp. 241-243)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 241 | Cost `g(S) = max cᵢ` of a runway | `runwayCost`, `neg_runwayCost` |
| p. 241 | `g` is submodular, by Example 2.6.2(f) | `claim_5_3_runway_submodular` |
| p. 241 | Net profit of a set of flights | `netProfitGame`, `claim_5_3_netProfit_convex`, `claim_5_3_netProfit_core`, `claim_5_3_netProfit_shapley` |
| p. 242 | The two constraints on the landing fees; `z` satisfies them iff `-z` is in the core of `(N, -g)` | `IsLandingFee`, `claim_5_3_landing_core` |
| p. 242 | `(N, -g)` is a convex game | `claim_5_3_landing_convex`, `claim_5_3_landing_convex_iff` |
| p. 242 | Extreme points: each flight pays the additional cost in some permutation | `claim_5_3_landing_extremePoints` |
| p. 242 | The Shapley value is the average of these additional costs | `claim_5_3_landing_average`, `claim_5_3_landing_shapley_fee` |
| p. 242 | Distinct costs `0 = h₀ < h₁ < … < hₘ` and the partition `N₁, …, Nₘ` | `IsRunwayLevels`, `claim_5_3_runwayLevels_exist`, `flightClass`, `claim_5_3_flightClass_partition`, `flightsFrom`, `mem_flightsFrom` |
| p. 242 | The games `-gₖ` are convex | `levelCost`, `claim_5_3_level_convex` |
| pp. 242-243 | Shapley value of `-gₖ` | `claim_5_3_level_shapley` |
| p. 243 | `g(S) = ∑ gₖ(S)` | `claim_5_3_runway_sum_levels` |
| p. 243 | Landing fees of the Shapley value of `(N, -g)` | `claim_5_3_landing_shapley`; instance `claim_5_3_landing_instance` |
| p. 243 | `h₁` is allocated equally among all flights, and each further step among the flights that need it | `claim_5_3_flightsFrom_one`, `claim_5_3_landing_shapley` |

## Subsection 5.3.4: trading game (pp. 243-244)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 243 | Return `f(S)` of a trading block | `tradingGame`, `tradingGame_eq` |
| p. 243 | `f` is supermodular; the game is convex | `claim_5_3_trading_convex` |
| p. 243 | Rosenthal [1988], a closely related convex game | not formalised (cited without a precise statement) |
| p. 243 | Greedy payoffs: the returns of the sets of which the country is the last member | `IsLastIn`, `isLastIn_iff`, `claim_5_3_trading_greedy`; extreme points `claim_5_3_trading_extremePoints` |
| p. 244 | A member of `Qₖ` is the last one in a fraction `1/abs Qₖ` of the permutations | `claim_5_3_trading_last_fraction` |
| p. 244 | Shapley value | `claim_5_3_trading_shapley`, `claim_5_3_trading_shapley_core`; instance `claim_5_3_trading_instance` |
| p. 244 | The trading game is a special case of activity selection games | each block selects an optimal collection of the sets that it contains: `claim_5_3_trading_selection`; the general model is in Subsection 5.5.4, not in this project |
| p. 244 | Deng and Papadimitriou: a minimum cut problem in a capacitated network answers the membership problem for the core | `tradingCapacity`, `IsTradingCut`, `tradingCutCapacity`, `tradingCutCapacity_eq`, `tradingCapacity_nonneg`, `claim_5_3_trading_min_cut` |
| p. 244 | The membership problem for the core is solved by solving a minimum cut problem (as a statement on an algorithm and its running time) | out of scope (complexity); the equivalence itself is `claim_5_3_trading_min_cut` |
