# Source map: Supermodular games (Chapter 4)

Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998), Chapter 4 (pp. 175-206). Lean names are relative to `Topkis.SupermodularGames`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 4.1: definitions and notation (pp. 175-179)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 175-176 | overview of the chapter | not formalised: verbal |
| p. 176, definition | noncooperative game, feasible joint strategies, payoff functions | `Game` |
| p. 176 | mixed strategies | not formalised: the chapter has pure strategies only |
| p. 176, notation | `x₋ᵢ` and `(yᵢ, x₋ᵢ)` | `Function.update`; `Game.update_congr`, `Game.feasible_congr`, `Game.bestResponse_congr`, `Game.feasible_update` |
| p. 176, definition | `Sᵢ(x₋ᵢ)`, the section of `S` at `x₋ᵢ` | `Game.feasible` |
| pp. 176-177, definition | `S₋ᵢ`, a projection of `S` | `Game.others`, `claim_4_1_others_projection` |
| p. 177, definition | `Sᵢ`, the union of the sets `Sᵢ(x₋ᵢ)` and a projection of `S` | `Game.strategies`, `claim_4_1_strategies_union` |
| p. 177, definition | `S(x)` | `Game.responses` |
| p. 177 | `S = ×ᵢ Sᵢ` if and only if `S(x) = S` for each `x` in `S` | `Game.IsProduct`, `claim_4_1_product_iff`; for infinitely many players only one direction holds: `Game.IsProduct.responses_eq`, `claim_4_1_product_infinite_false` |
| p. 177, definition | best response correspondence, best response, best response function | `Game.bestResponse`; a best response function is a selection, `IsSelectionOn` of project 01 |
| p. 177, definition | `g(y, x)` | `Game.jointPayoff` |
| p. 177, definition | best joint response correspondence `Y(x)` | `Game.bestJointResponse` |
| pp. 177-178 | for `S = ×ᵢ Sᵢ`: `Yᵢ(x₋ᵢ)` is an argmax over `Sᵢ` and `Y(x) = ×ᵢ Yᵢ(x₋ᵢ)` | `claim_4_1_bestResponse_product`, `claim_4_1_bestJointResponse_product` |
| p. 178 | with infinitely many players the sum `g(y, x)` may not be defined | `claim_4_1_infinite_sum` |
| p. 178 | sums do not preserve quasisupermodularity and the single crossing property, but preserve supermodularity and increasing differences | project 02: `claim_2_6_sum_quasisupermodular_false`, `supermodularOn_sum`, `lemma_2_6_1_b_increasingDiff` |
| p. 178, definition | equilibrium point; the equivalent form with best responses | `Game.IsEquilibrium`, `claim_4_1_equilibrium_iff` |
| p. 178, definition | supermodular game | `Game.IsSupermodular` |
| p. 178, definition | the conditions on the payoffs on `Sᵢ × S₋ᵢ`, a set that can be larger than `S` | conditions at feasible points: `Game.IsCrossSupermodular`, `Game.IsSupermodular.cross`, `claim_4_1_feasible_chains`; restricting the book's conditions to `S` is not enough: `claim_4_1_restricted_conditions_false` |
| pp. 178-179 | complementarity of the components of the strategies | `claim_4_1_complements` |
| p. 179, definition | quasisupermodular game | `Game.IsQuasisupermodular`, `Game.IsCrossQuasisupermodular`, `Game.IsQuasisupermodular.cross`, `Game.IsSupermodular.isQuasisupermodular`, `claim_4_1_quasi_not_supermodular` |

## Section 4.2: existence of an equilibrium point, parametric properties (pp. 179-185)

| Source | Claim | Lean |
| --- | --- | --- |
| Lemma 4.2.1, p. 179 | the equilibrium points are the fixed points of `Y(x)` | `lemma_4_2_1`; arbitrary set of players: `lemma_4_2_1_product` |
| Lemma 4.2.2, p. 180 | all parts for strategies in `ℝ^{mᵢ}` | `lemma_4_2_2`; finite `S`, no topology: `lemma_4_2_2_finite` |
| Lemma 4.2.2(a) | `Yᵢ(x₋ᵢ)` is a nonempty compact sublattice | `lemma_4_2_2_a`, `lemma_4_2_2_a_feasible` |
| Lemma 4.2.2(b) | `Y(x)` is a nonempty compact sublattice | `lemma_4_2_2_b`, `lemma_4_2_2_b_feasible` |
| Lemma 4.2.2(c) | greatest and least best responses exist | `lemma_4_2_2_c`, `lemma_4_2_2_c_feasible` |
| Lemma 4.2.2(d) | greatest and least best joint responses exist | `lemma_4_2_2_d`, `lemma_4_2_2_d_feasible` |
| Lemma 4.2.2(e) | `Yᵢ(x₋ᵢ)` is increasing in `x₋ᵢ` | `lemma_4_2_2_e`, `lemma_4_2_2_e_feasible` |
| Lemma 4.2.2(f) | `Y(x)` is increasing in `x` | `lemma_4_2_2_f`, `lemma_4_2_2_f_feasible` |
| Lemma 4.2.2(g) | the greatest (least) best response is increasing, with values in `Sᵢ` | `lemma_4_2_2_g`, `lemma_4_2_2_g_feasible` |
| Lemma 4.2.2(h) | the greatest (least) best joint response is increasing, with values in `S` | `lemma_4_2_2_h`, `lemma_4_2_2_h_feasible` |
| pp. 180-181, proof | `Sᵢ(x₋ᵢ)` and `S(x)` are compact and increasing | `claim_4_2_feasible_compact`, `claim_4_2_responses_compact`, `claim_4_2_feasible_increasing`, `claim_4_2_responses_increasing` |
| Theorem 4.2.1, p. 181 | the equilibrium points form a nonempty complete lattice, with a greatest and a least element | `theorem_4_2_1`, `theorem_4_2_1_euclidean`, `theorem_4_2_1_feasible`, `theorem_4_2_1_finite` |
| p. 181 | Algorithms 4.3.1 and 4.3.2 approximate the extreme equilibrium points | see Section 4.3 |
| p. 182 | for `n = 1` the equilibrium points are the maxima of `f₁` on `S` | `claim_4_2_one_player` |
| p. 182 | for `n = 1` they form a compact sublattice | `claim_4_2_one_player_compact_sublattice` |
| p. 182 | the set of equilibrium points is compact under the other hypotheses of Theorem 4.3.2 | `IsLscCorrOn`, `claim_4_2_equilibria_compact`, `claim_4_2_product_lsc` |
| p. 182 | in Example 4.2.1 `Sᵢ(x₋ᵢ)` is not lower semicontinuous | `claim_4_2_example_not_lsc` |
| Example 4.2.1, p. 182 | the set of equilibrium points need not be closed or subcomplete | `game421`, `example_4_2_1`, `example_4_2_1_supermodular`, `example_4_2_1_regular`, `example_4_2_1_equilibria` |
| Example 4.2.2, p. 182 | the set of equilibrium points need not be a sublattice | `game422`, `example_4_2_2`, `example_4_2_2_supermodular`, `example_4_2_2_regular`, `example_4_2_2_equilibria` |
| pp. 182-183, definition | strong equilibrium point | `Game.IsStrongEquilibrium`, `claim_4_2_strong_equilibrium` |
| Example 4.2.3, p. 183 | a supermodular game with concave payoffs and no strong equilibrium point | `game423`, `example_4_2_3` |
| Theorem 4.2.2, p. 183 | the greatest (least) equilibrium point increases with the parameter | false as printed: `theorem_4_2_2_printed_false`, `theorem_4_2_2_printed_false_one_player`; corrected: `theorem_4_2_2`, `theorem_4_2_2_euclidean`, `theorem_4_2_2_union`, `claim_4_2_2_supermodular`; true as printed for a common `S`: `theorem_4_2_2_common`; feasible points only: `theorem_4_2_2_feasible` |
| p. 183, proof | fixed points increase with the parameter when the domain `S^t` varies | `fixedPoint_family`, `equilibria_family` |
| Theorem 4.2.3, p. 184 | the games `N'` are supermodular games | `Game.subgame`, `claim_4_2_3_supermodular` |
| Theorem 4.2.3, p. 184 | the greatest (least) equilibrium strategies increase as players are added | `theorem_4_2_3`, `theorem_4_2_3_euclidean`, `theorem_4_2_3_feasible` |
| p. 184, proof | equilibrium points of the game `N'` and of the game with frozen players; the feasible sets increase with `N'` | `Game.frozen`, `Game.subgame_equilibrium_iff`, `claim_4_2_3_feasible_increasing` |
| p. 184 | Lemma 4.2.2 for best responses in quasisupermodular games with an arbitrary set of players | `lemma_4_2_2_a_quasi`, `lemma_4_2_2_c_quasi`, `lemma_4_2_2_e_quasi`, `lemma_4_2_2_g_quasi` |
| p. 184 | Lemma 4.2.2 for best joint responses in such games, `S = ×ᵢ Sᵢ` | `lemma_4_2_2_b_quasi`, `lemma_4_2_2_d_quasi`, `lemma_4_2_2_f_quasi`, `lemma_4_2_2_h_quasi`; at feasible points: `lemma_4_2_2_b_product`, `lemma_4_2_2_f_product` |
| p. 184 | Theorems 4.2.1, 4.2.2 and 4.2.3 for such games, `S = ×ᵢ Sᵢ` | `theorem_4_2_1_quasi`, `theorem_4_2_2_quasi`, `claim_4_2_3_quasisupermodular`, `theorem_4_2_3_quasi` |
| p. 185 | references to other theory of supermodular games | not formalised: a list of papers |

## Section 4.3: algorithms for approximating an equilibrium point (pp. 185-195)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 185 | overview; the algorithms as behavioural processes | not formalised: verbal |
| p. 185 | if `Sᵢ(x₋ᵢ)` does not depend on `x₋ᵢ`, then each player individually selects a best response in Algorithm 4.3.2 | `claim_4_3_simultaneous_product`, `algorithm_4_3_2_product` |
| p. 185 | Brown (1951), Robinson (1951): fictitious play in finite zero-sum two-player games | not formalised: a surveyed result |
| p. 185 | the pure joint strategies generated by such processes need not converge | `claim_4_3_no_convergence`, for alternating best responses |
| Algorithm 4.3.1, p. 186 | round-robin optimization: steps (a), (b), (c), and when the algorithm stops | `Game.roundRobin`, `Game.GeneratesRoundRobin`, `algorithm_4_3_1`, `algorithm_4_3_1_stops`; the iterations of step (b) as one sequence: `roundRobinIterate`, `roundRobinIterate_eq` |
| p. 186 | step (b) can be restricted to `Sᵢ₊₁(x₋₍ᵢ₊₁₎) ∩ [xᵢ₊₁, ∞)` | `claim_4_3_1_restricted` |
| p. 186 | the stopping rule: stop after `n` successive equal joint strategies; a generated joint strategy is an equilibrium point if and only if it is generated `n` successive times | `claim_4_3_1_stopping_rule` |
| Theorem 4.3.1, pp. 186-187 | all parts for strategies in `ℝ^{mᵢ}` | `theorem_4_3_1_euclidean`; feasible points only: `theorem_4_3_1_feasible`, `theorem_4_3_1_generated` |
| Theorem 4.3.1(a) | the algorithm does not stop, `x^{k,i}` is increasing in `k` and `i`, and converges in `S` | `theorem_4_3_1_a`, `roundRobin_monotone`, `algorithm_monotone_limit` |
| Theorem 4.3.1(b) | a joint strategy that appears `n` successive times is an equilibrium point | `theorem_4_3_1_b`, `theorem_4_3_1_b_run` |
| Theorem 4.3.1(c) | an equilibrium point is generated again at each subsequent iteration | `theorem_4_3_1_c` |
| Theorem 4.3.1(d) | an equilibrium point in at most `(n - 1) ∑ᵢ qᵢ - n² + n + 1` iterations | `ChainBound`, `roundRobinBound`, `theorem_4_3_1_d`, `theorem_4_3_1_d_run`; finite `S`, no topology, least equilibrium point: `theorem_4_3_1_finite`, `claim_4_3_1_least` |
| p. 187, proof | the sequence has at most `∑ᵢ (qᵢ - 1) + 1` distinct elements | `claim_4_3_1_distinct`, `claim_4_3_product_chainBound` |
| p. 188, proof | the bound as `(n - 1) ∑ᵢ (qᵢ - 1) + 1` | `claim_4_3_1_bound_forms` |
| p. 188 | adding one element to `Sₕ` adds `∏_{i ≠ h} qᵢ` elements to `S`, and `n - 1` or `0` to the bound | `claim_4_3_add_element_card`, `IsChainNumber`, `claim_4_3_chainNumber_insert`, `claim_4_3_1_bound_add_element`; both cases occur: `claim_4_3_add_element_cases` |
| p. 188 | for `qᵢ = q` the bound is `(n² - n)(q - 1) + 1` | `claim_4_3_1_bound_const` |
| p. 188 | `q ^ n` is an upper bound on the number of feasible joint strategies | false as printed: `claim_4_3_1_strategies_bound_printed_false`; true if `q` bounds the number of elements of each `Sᵢ`: `claim_4_3_1_strategies_bound` |
| p. 186 | "Algorithm 4.3.1 is very efficient computationally when `S` is finite" | out of scope (complexity) |
| p. 188 | "These observations and Example 4.3.1 illustrate the efficiency of Algorithm 4.3.1 for `S` finite": the bound increases with `n²`, `q ^ n` exponentially in `n` | out of scope (complexity); the two formulas are above |
| Example 4.3.1, p. 188 | 20 players, `Sᵢ = {1, ..., 10}`: `10 ^ 20` joint strategies, at most 3421 iterations | `example_4_3_1`, `example_4_3_1_card`; such a game: `example_4_3_1_instance` |
| Example 4.3.1, p. 188 | each iteration of step (b) requires looking at no more than `qᵢ = 10` joint strategies and making at most `qᵢ - 1 = 9` comparisons, so an equilibrium point is found by looking at no more than `10 · 3421 = 34,210` joint strategies and making no more than `9 · 3421 = 30,789` comparisons | out of scope (complexity) |
| p. 188, definition | lower semicontinuous correspondence | `IsLscCorrOn` (Section 4.2) |
| pp. 188-189 | `Sᵢ(x₋ᵢ)` and `S(x)` are lower semicontinuous if `S` is finite or a product | `claim_4_3_finite_lsc`, `claim_4_2_product_lsc`, `claim_4_3_product_responses_lsc` |
| p. 189 | the hypotheses of Theorem 4.3.2 are stronger than those of Theorems 4.2.1 and 4.3.1 | `claim_4_3_continuous_usc` |
| p. 189 | Theorem 4.3.2 is constructive and the proof of Theorem 4.2.1 is not | not formalised: verbal |
| Theorem 4.3.2, p. 189 | the limit is an equilibrium point, and the least one | `theorem_4_3_2`, `theorem_4_3_2_euclidean`, `theorem_4_3_2_feasible`, `theorem_4_3_2_run`, `roundRobin_le_equilibrium`; an instance with infinite `S`: `claim_4_3_infinite_instance` |
| Example 4.3.2, p. 190 | `S₂(x₋₂)` not lower semicontinuous: the limit is `(1, 1)`, the equilibrium point is `(1, 2)` | `game432`, `example_4_3_2`, `example_4_3_2_supermodular`, `example_4_3_2_compact`, `example_4_3_2_equilibria`, `example_4_3_2_not_lsc`, `example_4_3_2_lsc`, `game432_feasible_one` |
| Example 4.3.3, p. 190 | `f₂` not continuous: the limit is `(0, 0)`, the equilibrium point is `(0, 1)` | `game433`, `example_4_3_3`, `example_4_3_3_supermodular`, `example_4_3_3_regular`, `example_4_3_3_equilibria` |
| Example 4.3.3, p. 190 | derivatives with respect to `x₂` increase in `x₁`; `f₂` is continuous in `x₂`, upper semicontinuous in `x`, not continuous in `x₁` | `example_4_3_3_derivatives`, `payoff433_continuous`, `example_4_3_3_usc`, `example_4_3_3_not_continuous` |
| p. 190 | Theorems 4.3.1 and 4.3.2 for quasisupermodular games | `theorem_4_3_1_quasi`, `theorem_4_3_2_quasi` |
| Algorithm 4.3.2, pp. 190-191 | simultaneous optimization: steps (a), (b), (c), and when the algorithm stops | `leastIteration`, `Game.simultaneous`, `Game.GeneratesSimultaneous`, `algorithm_4_3_2`, `algorithm_4_3_2_stops` |
| p. 191 | step (b) can be restricted to `S(x^k) ∩ [x^k, ∞)` | `claim_4_3_3_restricted` |
| p. 191 | a generated joint strategy is an equilibrium point if and only if it is the same as the previous one | "only if" is false as printed: `claim_4_3_3_stopping_printed_false`; corrected, with the stopping rule: `claim_4_3_3_stopping_rule` |
| p. 191 | "Algorithm 4.3.2 is very efficient computationally when `S` is finite" | out of scope (complexity) |
| Theorem 4.3.3, pp. 191-192 | all parts for strategies in `ℝ^{mᵢ}` | `theorem_4_3_3_euclidean`; feasible points only: `theorem_4_3_3_feasible`, `theorem_4_3_3_generated` |
| Theorem 4.3.3(a) | the algorithm does not stop, `x^k` is increasing and converges in `S` | `theorem_4_3_3_a` |
| Theorem 4.3.3(b) | a joint strategy that appears two successive times is an equilibrium point | `theorem_4_3_3_b` |
| Theorem 4.3.3(c) | an equilibrium point is generated again at each subsequent iteration | `theorem_4_3_3_c` |
| Theorem 4.3.3(d) | an equilibrium point in at most `q - 1` iterations | `theorem_4_3_3_d`, `iteration_bound`; finite `S`, no topology, least equilibrium point: `theorem_4_3_3_finite`, `claim_4_3_3_least` |
| p. 193 | adding one element to `Sₕ` increases the bound by `0` or `1` | `claim_4_3_3_bound_add_element` |
| p. 193 | `∑ᵢ (qᵢ - 1) + 1` bounds the chains in `S`, and `∑ᵢ (qᵢ - 1)` the number of iterations; proportional to `n` if `qᵢ = q` | `claim_4_3_product_chainBound`, `claim_4_3_3_strategy_bound`, `claim_4_3_3_bound_const`; the bound on the chains is attained: `claim_4_3_product_chainNumber` |
| p. 193 | sets of integer vectors with `aⱼ ≤ zⱼ ≤ bⱼ`: chains have at most `∑ⱼ (bⱼ - aⱼ) + 1` elements, `S` as many as `∏ⱼ (bⱼ - aⱼ + 1)` | `claim_4_3_integer_box` |
| Example 4.3.4, p. 193 | chains have at most 181 elements, at most 180 iterations | `example_4_3_4` |
| Example 4.3.4, p. 193 | each iteration of step (b) requires looking at no more than `q = 181` joint strategies and making at most `q - 1 = 180` comparisons, so an equilibrium point is found by looking at no more than `180 · 181 = 32,580` joint strategies and making no more than `180 · 180 = 32,400` comparisons | out of scope (complexity) |
| p. 193 | the hypotheses of Theorem 4.3.4 are stronger than those of Theorems 4.2.1 and 4.3.3 | `claim_4_3_continuous_usc` |
| Theorem 4.3.4, p. 194 | the limit is an equilibrium point, and the least one | `theorem_4_3_4`, `theorem_4_3_4_euclidean`, `theorem_4_3_4_feasible`, `theorem_4_3_4_run` |
| Example 4.3.5, p. 194 | the game of Example 4.3.2: `S(x)` is not lower semicontinuous, the limit is `(1, 1)` | `example_4_3_5`, `example_4_3_2_not_lsc` |
| Example 4.3.6, pp. 194-195 | the game of Example 4.3.3: `x^k = (-(1/2)^k, -(1/2)^k)`, the limit is `(0, 0)` | `example_4_3_6` |
| p. 195 | the algorithms started at the greatest element of `S` decrease to the greatest equilibrium point | `Game.reversed`, `Game.GeneratesRoundRobinGreatest`, `algorithm_4_3_1_greatest`, `theorem_4_3_1_greatest`, `theorem_4_3_2_greatest`, `Game.GeneratesSimultaneousGreatest`, `algorithm_4_3_2_greatest`, `theorem_4_3_3_greatest`, `theorem_4_3_4_greatest` |
| p. 195 | any optimal solutions for which the sequence is increasing | possible at each step: `claim_4_3_1_any_optimal_step`, `claim_4_3_3_any_optimal_step`; what remains true: `claim_4_3_1_any_optimal`, `claim_4_3_3_any_optimal`; what is lost: `claim_4_3_1_any_optimal_not_least`, `claim_4_3_3_any_optimal_not_least` |
| p. 195 | Theorems 4.3.3 and 4.3.4 for quasisupermodular games with infinitely many players, `S = ×ᵢ Sᵢ` | `Game.simultaneousProduct`, `Game.GeneratesSimultaneousProduct`, `theorem_4_3_3_quasi`, `theorem_4_3_4_quasi`, `theorem_4_3_3_product_feasible`, `theorem_4_3_4_product_feasible`; from the greatest element: `theorem_4_3_3_quasi_greatest`, `theorem_4_3_4_quasi_greatest` |

## Section 4.4: examples of supermodular games (pp. 195-206)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 195-196 | overview of the eight examples; references to further examples | not formalised: verbal |
| p. 195 | the theory of Section 4.2 applies to each example | tools for games with `S = ×ᵢ Sᵢ`: `Game.box`, `box_supermodular`, `box_equilibria`, `box_entry`, `box_parametric`, `parametric_finite`; statements: `Game.HasExtremeEquilibria`, `EquilibriaMonotone`, `Game.EntryMonotone` |

## Section 4.4.1: pricing game with substitute products (pp. 196-197)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 196, definition | the pricing game with payoffs `(xᵢ - tᵢ) Dᵢ(x)` | `pricingPayoff`, `pricingGame` |
| p. 196 | closed form of an equilibrium point for affine demands (Levitan and Shubik) | not formalised: cited without a statement |
| p. 196 | bounds on the prices and on their differences define a sublattice | `claim_4_4_1_price_constraints` |
| p. 196 | `fᵢ(yᵢ, x₋ᵢ)` has increasing differences in `(yᵢ, x₋ᵢ)` | `claim_4_4_1_increasing_differences` |
| p. 196 | the game is supermodular | `claim_4_4_1_supermodular` with the conditions on the demand on `×ᵢ Sᵢ`; false with the conditions on `S` only: `claim_4_4_1_feasible_only_false`; existence of the greatest and the least equilibrium point: `claim_4_4_1_equilibria`; instance: `claim_4_4_1_instance` |
| pp. 196-197 | meaning of the two assumptions on the demand | not formalised: verbal |
| p. 197 | a separable demand function has increasing differences | `claim_4_4_1_separable`; affine demands: `claim_4_4_1_affine` |
| p. 197 | the prices in the greatest and the least equilibrium point decrease as firms enter | `claim_4_4_1_entry`, `claim_4_4_1_entry_no_demand`; the argument in the parentheses leaves no interaction between the firms: `claim_4_4_1_entry_no_interaction`; the game with prices without demand is quasisupermodular: `claim_4_4_1_no_demand_quasisupermodular`; instances: `claim_4_4_1_entry_instance`, `claim_4_4_1_entry_instance_affine` |
| p. 197 | increasing differences of `log Dᵢ` and the price elasticity of demand | `claim_4_4_1_elasticity` |
| p. 197 | the payoff can be replaced by its logarithm | `claim_4_4_1_log_payoff`, `claim_4_4_1_log_equilibrium` |
| p. 197 | the transformed game is supermodular | `claim_4_4_1_log_supermodular`; the original game is quasisupermodular: `claim_4_4_1_log_quasisupermodular` |
| p. 197 | the greatest and the least equilibrium point increase with the unit costs `t` | `claim_4_4_1_log_parametric`, instance: `claim_4_4_1_log_instance` |

## Section 4.4.2: production game with complementary products (pp. 198-199)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 198, definition | the model and the payoffs | `ProductionModel`, `ProductionModel.payoff`, `ProductionModel.game` |
| p. 198 | the game is supermodular | `ProductionModel.IsComplementary`, `claim_4_4_2_supermodular` |
| p. 198 | conditions for the extreme equilibrium points to increase as firms enter | `ProductionModel.IsRegular`, `claim_4_4_2_entry` |
| pp. 198-199 | `fᵢ(x, τ)` has increasing differences in `(xᵢ, τ)` | `ProductionModel.IsTimeMonotone`, `claim_4_4_2_time_differences` |
| p. 199 | the greatest and the least equilibrium point exist and increase with the period | `claim_4_4_2_parametric`; the hypotheses hold in an instance: `productionSample`, `claim_4_4_2_instance` |

## Section 4.4.3: multimarket oligopoly (pp. 199-200)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 199, definition | the model and the payoffs | `oligopolyPayoff`, `oligopolyGame` |
| p. 199 | generalization to a cost that depends on the joint strategy | `claim_4_4_3_general_cost` (supermodularity) |
| p. 199 | the model of Bulow, Geanakoplos and Klemperer | an instance with its structure: `claim_4_4_3_instance` |
| p. 199 | the game is supermodular | `claim_4_4_3_supermodular` |
| p. 199 | the hypotheses as complementarities | `claim_4_4_3_complements` |
| p. 199 | conditions for the activity levels to increase as firms enter | `claim_4_4_3_entry` |
| pp. 199-200 | the greatest and the least equilibrium point exist and increase with the parameter | `claim_4_4_3_parametric` |

## Section 4.4.4: arms race game (pp. 200-201)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 200 | the game is supermodular | `claim_4_4_4_supermodular` |
| p. 200 | existence of an equilibrium point and of a least one | `claim_4_4_4_equilibria`, instance: `claim_4_4_4_instance`; added: if the payoffs decrease with the arms of the others, every country prefers the least equilibrium point, `claim_4_4_4_least_preferred` |
| p. 200 | Algorithms 4.3.1 and 4.3.2 converge to the least equilibrium point | the general theorems are in Section 4.3; they need more than the hypotheses of this subsection (see the corrections) |
| p. 200 | the model of Milgrom and Roberts, `gᵢ(xᵢ - x₋ᵢ) - cᵢ(xᵢ)` with concave `gᵢ` | `claim_4_4_4_milgrom_roberts` |
| p. 200 | dynamic generalization of that model | not formalised: cited without a statement |
| p. 200 | conditions for the arms levels to increase as countries enter | `claim_4_4_4_entry` |
| p. 201 | the arms levels increase with a parameter | `claim_4_4_4_parametric` |

## Section 4.4.5: trading partner search game (pp. 201-202)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 201 | the model; the game is supermodular | `searchPayoff`, `claim_4_4_5_supermodular` |
| p. 201 | the model of Milgrom and Roberts, `α xᵢ ∑ xₖ - c(xᵢ)` | `claim_4_4_5_milgrom_roberts` for `α ≥ 0`; false for `α < 0`: `claim_4_4_5_negative_alpha` |
| p. 201 | conditions for the search levels to increase as firms enter | `claim_4_4_5_entry` |
| pp. 201-202 | the payoff has increasing differences in `(xᵢ, t)` | `claim_4_4_5_increasing_differences` |
| p. 202 | the greatest and the least equilibrium point increase with the parameter | `claim_4_4_5_parametric`, instance: `claim_4_4_5_instance` |

## Section 4.4.6: optimal consumption game with multiple products (pp. 202-203)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 202, definition | the model and the payoffs | `consumptionCost`, `consumptionPayoff` |
| p. 202 | the cost of a product has decreasing differences in the decisions of two consumers | `claim_4_4_6_cost_differences` |
| p. 202 | the game is supermodular | `claim_4_4_6_supermodular`; existence of the extreme equilibrium points: `claim_4_4_6_equilibria`; instance: `claim_4_4_6_instance` |
| p. 202 | all combinations of products, and constraints "`j` only with `j'`", define sublattices | `claim_4_4_6_strategies` |
| pp. 202-203 | the average cost `dⱼ(z)/z` decreases if `dⱼ(0) = 0` and `dⱼ` is concave | `claim_4_4_6_average_cost` |
| pp. 202-203 | allocation of the production cost in proportion to use | `claim_4_4_6_allocation`, `claim_4_4_6_allocated` |
| p. 203 | conditions for the consumption levels to increase as consumers enter | `claim_4_4_6_entry` |

## Section 4.4.7: facility location game (pp. 203-204)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 203, definition | the model and the payoffs | `facilityPayoff`, `facilityGame` |
| p. 203 | the game is supermodular | `claim_4_4_7_supermodular`; jointly in the strategies and the parameter: `claim_4_4_7_joint` |
| pp. 203-204 | the rectilinear and the squared Euclidean distance are submodular on `ℝ⁴`, the Euclidean distance is not | `rectilinearDistance`, `squaredDistance`, `claim_4_4_7_distances` |
| p. 204 | algorithms for one firm (Picard and Ratliff; White) | not formalised: cited without a statement |
| p. 204 | the greatest and the least equilibrium point exist and increase with the locations of the existing facilities | `claim_4_4_7_parametric`, instances for both distances: `claim_4_4_7_instance` |

## Section 4.4.8: minimum cut game (pp. 204-206)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 204, definition | network, cut capacity, game | `networkCut`, `jointCut`, `cutGame`; `S` is the set of subsets of `M`: `claim_4_4_8_strategies` |
| pp. 204-205 | the payoffs are supermodular (Lemma 3.7.1); the game is supermodular | `networkCut_supermodular`, `claim_4_4_8_supermodular` |
| p. 205 | the problem of one player is a minimum cut problem with `mᵢ + 2` nodes | `reducedCapacity`, `reducedCapacity_nonneg`, `claim_4_4_8_reduced` |
| p. 205 | game version of the selection problem | `selectionCost`, `selectionGame` |
| pp. 205-206 | the selection game as a minimum cut game; the display for `gᵢ(X)` | `selectionCapacity`, `claim_4_4_8_selection_display`, `claim_4_4_8_selection_cut` |
| p. 206 | the selection game is supermodular; a greatest and a least equilibrium point exist | `claim_4_4_8_selection_supermodular`, `claim_4_4_8_equilibria`, instance with two equilibrium points: `claim_4_4_8_instance` |
| p. 206 | the greatest and the least equilibrium point increase with each `r x` and decrease with each `c x` | `claim_4_4_8_selection_parametric` |

No claim on computational complexity is made on pp. 195-206.
