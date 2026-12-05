# Source map

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, Chapter 13, "The Core",
pp. 257-275, with the Notes (pp. 274-275). Printed pages; Lean names relative to `OR.Core`.
Covered: coalitional games with transferable payoff (Definition 257.1, on a `Finset` universe
with `v ∅ = 0`), cohesiveness and superadditivity, the core (Definitions 258.2 and 268.3) with a
bridge to MWG 18's `tuCore`, Examples 259.1, 259.2, 260.1 and 260.3 and Exercises 259.3,
260.2, 260.4 (convex games, through MWG's marginal vectors), 261.1, 261.2 and 261.3, balanced
games and the Bondareva-Shapley theorem (Proposition 262.1, through MWG 18 and a bridge from
O&R's weights on all coalitions to MWG's generalised partitions), the book's separation argument
(263.1) in corrected form and Exercise 263.2, markets with transferable payoff (264.1),
Proposition 264.2, Example 265.1 and Exercise 265.2, competitive equilibria of such markets,
Proposition 267.1 and Exercises 267.2 and 268.1, coalitional games without transferable payoff
(Definition 268.2) with a bridge to MWG 18's `NTUGame`, exchange economies and their cores,
Proposition 272.1, equal treatment in replica economies (Lemma 272.2, through MWG's
Proposition 18.B.2), the Debreu-Scarf theorem (Proposition 273.1, through MWG's Proposition
18.B.3) and Exercise 274.1, with existence of competitive equilibrium taken from MWG 17. Items
marked VERBAL (also CITED or GRAPHICAL) are listed only (interpretation, motivation, figure or
citation); OPEN items state what is missing; names of MWG and Mathlib declarations are marked as
such; departures and book errors are in [corrections](corrections.md).

## §13.1 Coalitional games with transferable payoff (pp. 257-258)

| Source | Claim | Lean |
| --- | --- | --- |
| Def 257.1 (p. 257) | Coalitional game with transferable payoff ⟨N, v⟩: finite N, worth v(S) of each coalition (nonempty S ⊆ N) | `TUGame` (fields `N`, `v`, `v_empty`; v extended to all finite sets with v ∅ = 0, correction 1), `IsCoalition`, `definition_257_1` (Basic) |
| Notation (p. 258) | x(S) = Σ_{i∈S} xᵢ | `coalitionSum`, `coalitionSum_eq`, `coalitionSum_empty`, `coalitionSum_union` (Basic) |
| Def 258.1 (p. 258) | Cohesive: v(N) ≥ Σ_k v(S_k) for every partition {S_1, …, S_K} of N | `TUGame.IsCohesive` (partitions as Mathlib `Finpartition G.N`, nonempty blocks), `definition_258_1` (Basic) |
| claim_13_1_a (p. 258) | Cohesiveness is a special case of superadditivity (v(S ∪ T) ≥ v(S) + v(T) for disjoint coalitions): superadditive ⇒ cohesive | `TUGame.IsSuperadditive`, `TUGame.sum_le_of_superadditive` (any finite family of pairwise disjoint coalitions), `claim_13_1_a`; concrete game: `TUGame.ofWeights`, `TUGame.ofWeights_isSuperadditive` (Basic) |
| claim_13_1_b (pp. 257–258) | Interpretations of v(S); cohesiveness ensures N forms; analysis meaningful without it | VERBAL |

## §13.2 The core (pp. 258-261)

| Source | Claim | Lean |
| --- | --- | --- |
| Def 258.2 (pp. 258–259) | S-feasible payoff vector (y(S) = v(S)), feasible payoff profile (x(N) = v(N)); core = feasible x with no coalition S and S-feasible y with yᵢ > xᵢ ∀ i ∈ S | `TUGame.IsSFeasible`, `TUGame.IsFeasible`, `TUGame.Blocks`, `TUGame.core`, `definition_258_2`, `TUGame.blocks_iff` (S improves on x ⟺ x(S) < v(S)) (Basic) |
| claim_13_2_a (p. 259) | "Obviously equivalent": core = {x feasible : v(S) ≤ x(S) for every coalition S} | `claim_13_2_a`, `TUGame.mem_core_iff`; instance `TUGame.ofWeights_mem_core` (Basic) |
| claim_13_2_a, bridge (p. 259) | The O&R core corresponds to MWG 18's `tuCore` after relabelling N ≃ Fin \|N\| | `labelEmb` (inverse of Mathlib's `Finset.equivFin`), `labelEmb_mem`, `map_labelEmb_subset`, `exists_map_labelEmb`, `univ_map_labelEmb`, `TUGame.toMWG`, `TUGame.toMWGPayoff`, `TUGame.core_iff_mem_tuCore`, `TUGame.toMWGPayoff_surjective`, `TUGame.tuCore_toMWG_eq_image` (Basic; MWGCoreFoundations.CoopGames `tuCore`) |
| claim_13_2_b (p. 259) | The core is the solution set of weak linear inequalities, hence closed and convex | `claim_13_2_b` (Basic) |
| claim_13_2_c (p. 259) | "The following examples indicate the wide range of situations that may be modeled as coalitional games" | VERBAL |
| Ex 259.1 (p. 259) | Three-player majority game: N = {1,2,3}, v(N) = 1, v(S) = α for \|S\| = 2, v({i}) = 0 | `majority3Game` (N = `Fin 3`) (Examples) |
| Ex 259.1, first claim (p. 259) | Core = nonnegative x with x(N) = 1 and x(S) ≥ α for every two-player S | `example_259_1_a` (every real α) (Examples) |
| Ex 259.1, second claim (p. 259) | Core nonempty ⟺ α ≤ 2/3 | `example_259_1_b` (every real α) (Examples) |
| Ex 259.2 (p. 259) | Treasure game v(S) = \|S\|/2 (even), (\|S\|−1)/2 (odd) | `treasureGame`; helpers `pair_constraints_sum`, `treasureGame_pair` (Examples) |
| Ex 259.2, even (p. 259) | \|N\| ≥ 4 even ⇒ core = {(1/2, …, 1/2)} | `example_259_2_a` (Examples) |
| Ex 259.2, odd (p. 259) | \|N\| ≥ 3 odd ⇒ core empty | `example_259_2_b` (Examples) |
| Exer 259.3 (p. 259) | Production economy: core = {x : 0 ≤ xᵢ ≤ f(w) − f(w−1) (i ∈ W), x(N) = f(w)} | `prodGame` (f on ℕ), `increments_mul_le_of_concave`, `exercise_259_3` (reusable form: only discrete concavity of f : ℕ → ℝ, any w), `exercise_259_3_concave` (book form: f : ℝ → ℝ concave on ℝ₊) (Examples); corrections 3, 4 |
| Exer 259.3, interpretation (p. 259) | Interpret the members of the core | VERBAL (workers get at most their marginal product f(w) − f(w−1)) |
| Ex 260.1 (p. 260) | Indivisible-good market: N = B ∪ L, v(S) = min{\|S∩B\|, \|S∩L\|} | `indivGame`, `sum_split_buyers_sellers`, `indivGame_core_facts` (Examples) |
| Ex 260.1, claim (p. 260) | \|B\| > \|L\| ⇒ core = {sellers 1, buyers 0} | `example_260_1` (L = ∅ handled separately, correction 5) (Examples) |
| Ex 260.1, MWG instance (p. 260) | B = {0,1}, L = {2} is MWG's glove game; core {(0,0,1)} | `indivGame_glove_v`, `example_260_1_glove` via bridge `TUGame.core_eq_tuCore_of_N_univ` and MWG `example_18_AA_7_core` (MWGCoreFoundations.ShapleyExamples) (Examples) |
| Exer 260.2 (p. 260) | Core when \|B\| = \|L\|: every seller t, every buyer 1 − t, t ∈ [0,1] | `exercise_260_2` (Examples) |
| Exer 260.2, interpretation (p. 260) | Interpret (any common price t) | VERBAL |
| Ex 260.3 (p. 260) | Majority game (n ≥ 3 odd, v(S) = 1 iff \|S\| ≥ n/2) has an empty core | `majorityGame`, `example_260_3`; generalisation to n ≥ 2 `majorityGame_core_eq_empty` (Examples) |
| Exer 260.4 (pp. 260–261) | Convex game v(S)+v(T) ≤ v(S∪T)+v(S∩T); marginal vector xᵢ = v(Sᵢ ∪ {i}) − v(Sᵢ) is in the core | `TUGame.IsConvex`, bridge `TUGame.isConvexGame_of_isConvex` (to MWG `IsConvexGame`), `exercise_260_4` (via MWG `marginal_vector_mem_core`, `sum_margContrib`), `exercise_260_4_nonempty`; instance `squareGame`, `squareGame_isConvex` (Exercises13_2) |
| Exer 261.1 (p. 261) | Simple game, winning coalition, veto player | `TUGame.IsSimple`, `TUGame.IsVeto`, `TUGame.core_eq_of_isSimple` (core description without hypothesis on veto players); instances `majority3Game_one_isSimple_noVeto`, `unanimityGame`, `unanimityGame_isSimple_veto` (Exercises13_2) |
| Exer 261.1(a) (p. 261) | No veto player ⇒ core empty | `exercise_261_1_a` (Exercises13_2) |
| Exer 261.1(b) (p. 261) | Veto set nonempty ⇒ core = nonnegative feasible profiles giving 0 to non-veto players | `exercise_261_1_b` (hypothesis unused, see `TUGame.core_eq_of_isSimple`) (Exercises13_2) |
| Exer 261.2 (p. 261) | Zerosum, additive; zerosum and not additive ⇒ core empty | `TUGame.IsZerosum`, `TUGame.IsAdditive`, `exercise_261_2`; instance `majority3Game_one_zerosum_not_additive` (Exercises13_2) |
| claim_13_2_d (p. 261) | When a coalition's actions affect its complement there may be several ways to define v(S) | VERBAL |
| Exer 261.3(a) (p. 261) | Pollute the lake: v(S) = highest payoff S can guarantee when no outsider treats = −\|S\| min{nc, (n−\|S\|)c + b} | `lakePayoff`, `lakePayoff_isGreatest`, `lakeGame`, `exercise_261_3_a` (Exercises13_2) |
| Exer 261.3(b) (p. 261) | Conditions for nonempty core / singleton core (c ≤ b ≤ nc): always nonempty; singleton iff b = nc or n = 1 | `lake_sub_mul_nonneg`, `lakeGame_v_N`, `exercise_261_3_b_nonempty`, `exercise_261_3_b_singleton`, `exercise_261_3_b_not_singleton`, `exercise_261_3_b` (Exercises13_2) |
| Exer 261.3(c) (p. 261) | Interpretation of the core given the assumption on outsiders' behaviour | VERBAL |
| Bridge (Def 258.2) | Game on all of `Fin n`: O&R core = MWG `tuCore` of v directly | `TUGame.core_eq_tuCore_of_N_univ` (Examples) |
| Helpers | Core gives every subset its worth; core membership depends only on payoffs in N | `TUGame.worth_le_sum_of_mem_core`, `TUGame.mem_core_congr` (Examples) |

## §13.3 Nonemptiness of the core (pp. 262-263)

| Source | Claim | Lean |
| --- | --- | --- |
| Def (p. 262) | C = set of all coalitions; characteristic vector 1_S | `coalitions`, `mem_coalitions`, `charVec` (Balanced) |
| Def (p. 262) | Balanced collection of weights: λ_S ∈ [0,1], ∑_S λ_S 1_S = 1_N | `IsBalancedCollection` (per-player form), `isBalancedCollection_iff` (vector form); λ_S ≤ 1 redundant: `isBalancedCollection_of_nonneg` (Balanced) |
| Def (p. 262) | Balanced game: ∑_S λ_S v(S) ≤ v(N) for every balanced collection | `TUGame.IsBalanced` (Balanced) |
| claim_13_3_a (p. 262) | \|N\| = 3: λ_S = 1/2 for \|S\| = 2, else 0, is balanced | `claim_13_3_a` (any N with \|N\| = 3) (Balanced) |
| claim_13_3_b (p. 262) | λ_S = 1 for \|S\| = 1, else 0, is balanced | `claim_13_3_b` (any N) (Balanced) |
| claim_13_3_c (p. 262) | Core defined by linear inequalities; nonemptiness could follow from general theorems of the alternative | VERBAL (MWG's proof of 262.1, used through the bridge, is exactly such a theorem: Farkas) |
| claim_13_3_d (p. 262) | Time-allocation interpretation of balancedness | VERBAL |
| Bridge (p. 262 ↔ MWG Ex. 18.AA.1) | O&R weights on all coalitions ↔ MWG generalised partitions (indexed, repeated coalitions merged) | `TUGame.isBalanced_toMWG`, `TUGame.isBalanced_of_toMWG`, `TUGame.isBalanced_iff_toMWG`; helpers `sum_filter_mem_eq`, `sum_smul_charVec_apply`, `sum_coalitions_swap` (Balanced) |
| Prop 262.1 (p. 262) | Bondareva–Shapley: core nonempty ⟺ balanced | `proposition_262_1` (alias `bondareva_shapley`), through MWGCoreFoundations `isBalanced_of_core` and `core_nonempty_of_isBalanced` via the bridges and `TUGame.core_iff_mem_tuCore`/`tuCore_toMWG_eq_image` (Balanced) |
| Prop 262.1, proof, first half (p. 262) | x ∈ core ⇒ ∑ λ_S v(S) ≤ ∑ λ_S x(S) = x(N) = v(N) | via MWG `isBalanced_of_core` (same computation) in `proposition_262_1` (Balanced) |
| claim_13_3_e (p. 263) | Balanced ⇒ ray {(1_N, v(N)+ε) : ε > 0} disjoint from the cone generated by the (1_S, v(S)) | `claim_13_3_e`; cone/ray/inner product `TUGame.balancingCone`, `TUGame.balancingRay`, `balancingDot`, `balancingDot_sum`, `balancingDot_charVec`, `TUGame.charVec_mem_balancingCone` (Balanced) |
| claim_13_3_e, (263.1) and conclusion (p. 263) | Separating (α_N, α) has α < 0 and α_N/(−α) is in the core | `claim_13_3_e_core` (corrected: from WEAK separation, correction 9) (Balanced) |
| claim_13_3_e, existence of (263.1) (p. 263) | A nonzero (α_N, α) with the printed strict inequalities exists | `claim_13_3_e_separation` (obtained from a core member via Prop 262.1, not from Rockafellar 11.3; also the instance for `claim_13_3_e_core`'s hypotheses) (Balanced) |
| Exer 263.2 (p. 263) | The 4-player game has an empty core, using a balanced collection supported on {1,2},{1,3},{1,4},{2,3,4} | `exercise263Game`, `exercise263Weights` (1/3,1/3,1/3,2/3), `exercise_263_2_balanced`, `exercise_263_2_not_balanced` (∑ = 5/4 > 1), `exercise_263_2` (core = ∅); helper `exercise263Weights_support` (Balanced) |

## §13.4.1-§13.4.2 Markets with transferable payoff: definition and nonemptiness of the core (pp. 263-265)

| Source | Claim | Lean |
| --- | --- | --- |
| Def (pp. 263–264) | Market with transferable payoff ⟨N, ℓ, (ω_i), (f_i)⟩: ℓ ≥ 1, ω_i ∈ ℝ^ℓ_+, f_i : ℝ^ℓ_+ → ℝ_+ continuous, nondecreasing, concave | `TPMarket` (bundles `Fin ℓ → ℝ`, orthant = MWG `nonnegOrthant`; instances `example265Market`, `exercise265Market`, `minMarket`) (Market) |
| Def (p. 264) | Input vector; allocation (∑ z_i = ∑ ω_i) | `market_mem_orthant_iff`, `TPMarket.IsAllocation`, `TPMarket.allocSet` (S-allocations, zero off S) (Market) |
| (264.1) (p. 264) | v(S) = max {∑_{i∈S} f_i(z_i) : z_i ∈ ℝ^ℓ_+, ∑_S z_i = ∑_S ω_i}; core of a market | `TPMarket.output`, `TPMarket.worth`, `TPMarket.game`, `eq_264_1`, `TPMarket.core`; `TPMarket.worth_empty`, `TPMarket.worth_eq_of_max` (Market) |
| claim_13_4_a (p. 264) | The maximum in (264.1) is attained | `claim_13_4_a` (compactness `TPMarket.isCompact_allocSet`, `TPMarket.allocSet_nonempty`, continuity `TPMarket.continuousOn_output`) (Market) |
| claim_13_4_a, consequences (p. 264) | v(S) ≥ 0; the market game is superadditive (hence cohesive) | `claim_13_4_a_nonneg`, `claim_13_4_a_superadditive`, `TPMarket.game_isCohesive` (Market) |
| claim_13_4_b (p. 264) | Agents may gain by cooperating, conflict over distribution; same output and independence of N∖S essential | VERBAL |
| Prop 264.2 (p. 264) | Every market with transferable payoff has a nonempty core | `proposition_264_2`; main step `TPMarket.game_isBalanced` (z* = ∑_{S∋i} λ_S z_i^S is an allocation; Mathlib's Jensen inequality `ConcaveOn.le_map_sum`), then `proposition_262_1` (Market) |
| Ex 265.1 (p. 265) | Market N = K ∪ M, ℓ = 2, ω = (1,0) on K, (0,1) on M, f = min | `example265Endow`, `example265Endow_mem`, `example265Market`; general min markets `minMarket`, `minMarket_worth` (v(S) = min{∑_S ω_i1, ∑_S ω_i2}) (Market) |
| Ex 265.1, v (p. 265) | v(S) = min{\|K∩S\|, \|M∩S\|} | `example_265_1_a` (K, M disjoint) (Market) |
| Ex 265.1, core nonempty (p. 265) | By Prop 264.2 the core is nonempty | `example_265_1_b` (Market) |
| Ex 265.1, \|K\| < \|M\| (p. 265) | Core = single point: 1 to each agent in K, 0 to each in M (proof as Ex 260.1) | `example_265_1_c` (through `example_260_1` with buyers M, sellers K, and `TUGame.core_congr`) (Market) |
| Exer 265.2(a), worth (p. 265) | Coalitional form of the 5-agent market | `exercise265Endow`, `exercise265Market`, `exercise_265_2_a_worth`: v(S) = min{2\|S∩{1,2}\|, \|S∩{3,4,5}\|} (Market) |
| Exer 265.2(a), core (p. 265) | The core | `exercise_265_2_a`: core = {(0,0,1,1,1)} (x₁ ≥ 2x₂, x₂ ≥ 2x₁ from the coalitions {i,j,k}) (Market) |
| Exer 265.2(b), syndicate game (p. 265) | Syndicate {3,4,5} acting as a block: three-player game | `syndicateBlocks`, `syndicateGame` (worth of a set of blocks = market worth of the union), `syndicateGame_worth` (v({1,s}) = v({2,s}) = 2, v(N) = 3, else 0), `syndicate_sum` (Market) |
| Exer 265.2(b), core (p. 265) | Core of the syndicate game | `exercise_265_2_b_core`: {x₁, x₂ ∈ [0,1], x₁ + x₂ + x_s = 3} (Market) |
| Exer 265.2(b), question (p. 265) | Does the core predict that the syndicate benefits its members? | `exercise_265_2_b`: no — the syndicate gets x_s ∈ [1,3], never more than the 3 its members get together in the core of (a), possibly less (x = (1,1,1)); interpretation VERBAL (Market) |

## §13.4.3 The core and the competitive equilibria (pp. 265-268)

| Source | Claim | Lean |
| --- | --- | --- |
| claim_13_4_c (p. 265) | Single input, identical f: v(S) = \|S\| f(Σ_S ω_i/\|S\|) | `claim_13_4_c` (stated for any ℓ; Jensen), with `TPMarket.avgEndow`, `TPMarket.splitOn`, `TPMarket.splitOn_mem`, `TPMarket.card_smul_avgEndow`, `TPMarket.avgEndow_mem` (MarketEquilibrium) |
| claim_13_4_c, equal split (p. 265) | The equal split (ω*, …, ω*) maximises total output | `claim_13_4_c_split` (MarketEquilibrium) |
| claim_13_4_d, tangent (p. 265) | "Let p* be the slope of a tangent to f at ω*" | `IsSupergradientAt`; existence at ω* ≫ 0: `claim_13_4_d_exists` (geometric Hahn–Banach on the hypograph, `market_supporting_hyperplane`); need not exist when ω* = 0: `claim_13_4_d_no_tangent` (f = √); supergradients of nondecreasing f are ≥ 0: `IsSupergradientAt.nonneg` (MarketEquilibrium) |
| claim_13_4_d (pp. 265-266) | (g(ω_i))_i is in the core: v(S) ≤ Σ_S g(ω_i), v(N) = Σ_N g(ω_i) | `claim_13_4_d` (MarketEquilibrium) |
| claim_13_4_e (p. 266) | ω* solves max_z f(z) − p*(z − ω_i); (p*, (ω*)_i) is a CE; g(ω_i) is i's competitive payoff | `claim_13_4_e`; "the solution" is not unique: `claim_13_4_e_printed_false` (f(z) = z, `marketLin`) (MarketEquilibrium) |
| claim_13_4_f (p. 266) | Interpretation of trade at fixed prices in units of output | VERBAL |
| Def (p. 266), (266.1) | Agent i's problem (266.1) | `TPMarket.SolvesAgentProblem` (MarketEquilibrium) |
| Def (p. 266), competitive equilibrium | Competitive equilibrium (p* ∈ ℝ^ℓ_+, allocation z*, each z_i* solves (266.1)) | `TPMarket.IsCompEq` (MarketEquilibrium) |
| Def (p. 266), competitive payoff | Competitive payoff f_i(z_i*) − p*(z_i* − ω_i) | `TPMarket.compPayoff` (MarketEquilibrium) |
| claim_13_4_g (p. 267, proof of 267.1) | In a CE, z* maximises total output over allocations, so v(N) = Σ f_i(z_i*) | `claim_13_4_g` (MarketEquilibrium) |
| Prop 267.1 (p. 267) | Every profile of competitive payoffs is in the core | `proposition_267_1` (MarketEquilibrium) |
| claim_13_4_h (p. 267) | "Every market with TP has a CE (Exer 267.2)", hence another proof of 264.2 | printed false: `claim_13_4_h_printed_false` (one input, f = √, ω = 0, `marketSqrt`); corrected (Σω ≫ 0): `claim_13_4_h` (CE exists and core nonempty via 267.1) (MarketEquilibrium) |
| Exer 267.2, setting (p. 267) | Sets X_i, Σ X_i, {(z,y): z ≤ Σz*, y ≥ Σf(z*)}, the problem max Σf_i s.t. Σz_i ≤ Σω_i | `TPMarket.prodSet`, `TPMarket.aggProdSet`, `TPMarket.upperSet267`, `TPMarket.IsSolution267` (solution exists: `exercise_267_2_solution_exists`); `MarketWeaklySeparates`, `sepPrice` (prices from the coefficients), `sepPrice_apply`; convexity `TPMarket.convex_aggProdSet` (MarketEquilibrium) |
| Exer 267.2, the two sets (p. 267) | The two sets are not disjoint (separation only weak) | `exercise_267_2_not_disjoint` (MarketEquilibrium) |
| Exer 267.2, separation (p. 267) | A separating hyperplane exists (output coefficient > 0, Slater Σω ≫ 0) | `exercise_267_2_separation` (geometric Hahn–Banach, `market_supporting_hyperplane`) (MarketEquilibrium) |
| Exer 267.2, prices (p. 267) | Its coefficients define competitive prices | every separating hyperplane with output coefficient > 0 gives p ≥ 0 at which each z_i* solves (266.1): `exercise_267_2_prices`; a CE when z* is an allocation: `exercise_267_2_ce_of_alloc`; some separating hyperplane gives competitive prices (z* + unused endowment of value 0 to one agent): `exercise_267_2`; printed form false for Σz* < Σω: `exercise_267_2_printed_false` (`marketZero`, `market267Hyperplane`) (MarketEquilibrium) |
| claim_13_4_i (pp. 267-268) | CE captures small bargaining power; large markets | VERBAL; formal content in Exer 268.1 |
| Exer 268.1, market (p. 268) | Market: N = {c} ∪ W, ℓ = 2, ω_c = (1,0), ω_i = (0,1), f with f(0,m) = 0, f(1,0) = 0, lim f(1,m) < ∞, inputs indivisible | `Exercise268Hyp` (satisfiable: `exercise268Hyp_min`, f = min{a,b,1}), `endow268`, `intAllocSet268`, `intWorth268` (max over integer allocations), `indivGame268` (ReplicatedMarket) |
| Exer 268.1, associated game (p. 268) | The associated game is that of Exer 259.3 | `intWorth268_eq` (v(S) = f(1,\|S∩W\|) if c ∈ S, else 0), `exercise_268_1_a` (`indivGame268 = prodGame c W (m ↦ f(1,m))`), `exercise_268_1_a_fhat` (f̂(0) = 0, f̂ nondecreasing, increments nonincreasing, convergent) (ReplicatedMarket) |
| Exer 268.1, core bound (p. 268) | ∀ ε > 0 ∃ k*(ε) ∀ k > k*(ε): every core member gives player 1 at least f(1,k) − ε | `exercise_268_1` (via `exercise_259_3` and `market268_mul_increment_small`: k(f̂(k) − f̂(k−1)) ≤ ε for large k) (ReplicatedMarket) |
| Exer 268.1, interpretation (p. 268) | Economic interpretation | VERBAL |

## §13.5 Coalitional games without transferable payoff (pp. 268-269)

| Source | Claim | Lean |
| --- | --- | --- |
| Def 268.2 (p. 268) | Coalitional game ⟨N, X, V, (≿ᵢ)⟩: finite N, consequences X, V(S) ⊆ X per coalition, preference relations ≿ᵢ on X | `CoalitionalGame` (fields `N`, `V`, `pref`, `pref_total`, `pref_trans`), `CoalitionalGame.StrictPref`, `definition_268_2` (Basic) |
| Def 268.2, TU association (p. 268) | X = ℝ^N, V(S) = {x : x(S) = v(S), xⱼ = 0 for j ∈ N \ S}, x ≿ᵢ y ⟺ xᵢ ≥ yᵢ | `TUGame.toNTU`, `TUGame.toNTU_N`, `TUGame.toNTU_strictPref` (Basic) |
| Def 268.3 (p. 268) | Core = {x ∈ V(N) : no coalition S and y ∈ V(S) with y ≻ᵢ x ∀ i ∈ S} | `CoalitionalGame.Blocks`, `CoalitionalGame.core`, `definition_268_3` (Basic) |
| claim_13_5_a (p. 268) | The association is a coalitional game: preferences complete and transitive, strict preference yᵢ > xᵢ, V(S) ≠ ∅ for coalitions | `claim_13_5_a` (Basic) |
| claim_13_5_b (p. 268) | "The set of TU games is a subset of the set of all coalitional games": the association is injective | `claim_13_5_b` (same N: equal V on coalitions ⟺ equal v on coalitions) (Basic) |
| claim_13_5_c (p. 268) | The core of the associated game (Def 268.3) is the core of ⟨N, v⟩ (Def 258.2) | `claim_13_5_c` (Basic) |
| Def 268.2/268.3, bridge | O&R preference-based game ↦ MWG 18 utility-possibility game (`NTUGame`); with utilities representing ≿ᵢ, x ∈ core ⟺ x ∈ V(N) and the utility vector of x ∈ MWG `ntuCore` | `CoalitionalGame.IsRepresentedBy`, `CoalitionalGame.toMWG`, `CoalitionalGame.utilVec`, `CoalitionalGame.core_iff_mem_ntuCore`; instance `TUGame.toNTU_isRepresentedBy` (Basic; MWGCoreFoundations.CoopGames `ntuCore`) |
| claim_13_5_d (pp. 268–269) | Under balancedness-like conditions the core of an NTU game is nonempty (Scarf 1967, Billera 1970, Shapley 1973); "we do not discuss these conditions" | CITED only, OPEN: O&R merely cite the result and state no condition ("we do not discuss these conditions"), so there is no precise statement to prove; Scarf's theorem (NTU balancedness ⇒ nonempty core) needs Scarf's combinatorial lemma or a Kakutani-type argument on the NTU game; neither is in Mathlib or MWG 18 (which has only the TU Bondareva–Shapley theorem). The book states no precise condition; TU special case is Prop 262.1 (§13.3) |

## §13.6.1 Exchange economies: definitions (pp. 269-271)

| Source | Claim | Lean |
| --- | --- | --- |
| Notation (p. 7), for relations | ≿ nondecreasing: x > y (every coordinate) ⇒ x ≿ y; "increasing": x > y ⇒ x ≻ y | `PrefNondecreasing`; "increasing" = MWG `PrefMonotone`; with continuity x ≤ y ⇒ y ≿ x: `ExchangeEconomy.pref_of_le`; strong monotonicity ⇒ increasing: `exch_prefMonotone_of_stronglyMonotone`; increasing ⇒ locally nonsatiated: `exch_lns_of_prefMonotone` (Exchange) |
| Def (p. 269), exchange economy | Exchange economy ⟨N, ℓ, (ω_i), (≿_i)⟩: ω_i ∈ ℝ^ℓ_+, Σω_i ≫ 0, ≿_i on ℝ^ℓ_+ nondecreasing, continuous, quasi-concave | `ExchangeEconomy` (fields `hℓ`, `ω_mem`, `total_pos`, `pref_rational`, `pref_nondecreasing`, `pref_cont`, `pref_quasiConcave`); N ≠ ∅: `ExchangeEconomy.nonempty`; instances `linearExchange` (u = Σ x_k), `sqrtExchange` (u = Σ √x_k) (Exchange) |
| Def (p. 269), allocation | Allocation: x_i ∈ ℝ^ℓ_+, Σ x_i = Σ ω_i | `ExchangeEconomy.IsAllocation` (Exchange) |
| Def (p. 269), competitive equilibrium | Competitive equilibrium (p* ∈ ℝ^ℓ_+, p* ≠ 0, allocation x*, p*x_i* ≤ p*ω_i and (269.1)); competitive allocation | `ExchangeEconomy.IsCompEq`, `eq_269_1`, `ExchangeEconomy.IsCompAlloc` (Exchange) |
| claim_13_6_a (p. 269) | Σω ≫ 0 means a positive quantity of every good; agents "demand" and "supply" goods | VERBAL (the condition is the field `ExchangeEconomy.total_pos`) |
| claim_13_6_b (p. 270) | An exchange economy in which every ≿_i is increasing has a CE (Arrow–Hahn 1971, Thm 5) | every ω_i ≫ 0: `claim_13_6_b` (via MWG `footnote_17_BB_82`; hypotheses checked in `ExchangeEconomy.generalExistenceHyp`; free-disposal eqm → O&R CE: `ExchangeEconomy.exists_compEq_of_walras`; instance `claim_13_6_b_example`); only Σω ≫ 0 but ≿_i represented by continuous, strictly quasi-concave, strongly monotone utilities: `claim_13_6_b_utility` (via MWG `proposition_17_C_1_economy`; instance `claim_13_6_b_utility_example`) (Exchange); only Σω ≫ 0 (some ω_i may be 0) and every ≿_i strongly monotone (no utility, no strict convexity): `claim_13_6_b_stronglyMonotone` (MWG quasi-equilibrium `proposition_17_BB_2`, prices ≫ 0 by `smalltype_17_BB_price_pos`, positive-wealth agents maximize by `proposition_17_BB_1`, zero-wealth agents can afford only 0; instance `claim_13_6_b_stronglyMonotone_example`, linear utilities with ω₂ = 0); only Σω ≫ 0, each ≿_i strongly monotone in a nonempty set D_i of desired goods and the economy indecomposable (MWG `Indecomposable`): `claim_13_6_b_indecomposable` (via MWG `exercise_17_BB_2`; instance `claim_13_6_b_indecomposable_example`, `exchCrossBox`: each agent wants only the good the other owns, not strongly monotone `exchCrossBox_not_stronglyMonotone`); conversion helper `ExchangeEconomy.exists_compEq_of_priv` (ExchangeExistence). General statement (merely increasing, i.e. y ≫ x ⇒ y ≻ x, quasi-concave relations, only Σω ≫ 0): OPEN — at MWG's quasi-equilibrium some prices may be 0 and some agents may have zero wealth, and turning it into an equilibrium needs Arrow–Hahn's resource-relatedness argument (their Thm 5, p. 119), which MWG 17 does not contain (its Exercise 17.BB.2 covers only the indecomposable desired-goods case above) |
| claim_13_6_c (p. 270, footnote 1) | Arrow–Hahn apply with Y_f = {0}; increasing preferences make every agent resource related to every other | CITED/VERBAL (resource relatedness not formalised; see claim 13.6 b) |
| claim_13_6_d (p. 270) | An economy may possess many equilibria | `claim_13_6_d` (the set of competitive allocations of `exchLinearBox`, u_i = x_1 + x_2, ω = (1,0),(0,1), is infinite: `exchLinearBox_compEq`, `exchSwapAlloc_injective`) (Exchange) |
| claim_13_6_e (pp. 270-271, Fig. 270.1) | Edgeworth box; the budget line through ω and x*; price ratio = −slope | budget line passes through x*: `claim_13_6_e` (p*x_i* = p*ω_i); the box picture is GRAPHICAL/VERBAL (Exchange) |
| Def (p. 271), game of an economy | Coalitional game of an exchange economy: X = (ℝ^ℓ_+)^N, V(S), (x_j) ≿_i (y_j) ⟺ x_i ≿_i y_i; core of the economy | `BundleProfile`, `ExchangeEconomy.game` (a `CoalitionalGame`, Def 268.2), `ExchangeEconomy.core` (Def 268.3); direct description `ExchangeEconomy.Blocks`, `ExchangeEconomy.mem_core_iff` (Exchange) |
| claim_13_6_f (p. 271) | Each agent cares only about his own consumption | `claim_13_6_f` (Iff.rfl; built into `ExchangeEconomy.game`) (Exchange) |
| claim_13_6_g (p. 271) | V(N) = set of allocations; V({j}) = {(ω_i)} | `claim_13_6_g` (Exchange) |
| claim_13_6_h (p. 271) | Two agents: core = {allocations x : x_j ≿_j ω_j, no allocation x' with x'_j ≻_j x_j for both} | `claim_13_6_h` (no monotonicity needed); general halves `ExchangeEconomy.core_pref_endowment`, `ExchangeEconomy.core_not_dominated` (Exchange) |
| claim_13_6_i (p. 271) | In Figure 270.1 the core is the contract-curve segment between I'_1, I'_2 and contains x* | GRAPHICAL/VERBAL; general content: `claim_13_6_h`, `proposition_272_1` |
| Bridge (MWG 18.B) | O&R economy as MWG `CoreEconomy` with Y = −ℝ^ℓ_+ | `ExchangeEconomy.toMWG`; O&R core ⊆ MWG core: `ExchangeEconomy.core_subset_toMWG_core`; equal under strong monotonicity: `ExchangeEconomy.core_eq_toMWG_core` (instance `exchLinearBox_core_eq`); CE → MWG eqm: `ExchangeEconomy.isCompEq_toMWG`, `ExchangeEconomy.isFeasible_toMWG`; MWG eqm prices ≥ 0 / ≠ 0 / ≫ 0: `ExchangeEconomy.walras_price_nonneg`, `ExchangeEconomy.walras_price_ne_zero`, `ExchangeEconomy.walras_price_pos`; no disposal: `ExchangeEconomy.walras_isAllocation`; CE ↔ MWG eqm: `ExchangeEconomy.isCompEq_iff_toMWG`, `ExchangeEconomy.isCompAlloc_iff_toMWG` (Exchange) |
| Bridge (MWG 18.B standing) | Increasing + strictly quasi-concave (+ continuity) ⇒ MWG standing assumptions | `ExchangeEconomy.prefStronglyMonotone_of_strictlyConvex`, `ExchangeEconomy.toMWG_standing` (instance `sqrtExchange_standing`, via `exch_sqrtU_strictlyConvex`, `exch_sqrtU_stronglyMonotone`) (Exchange) |

## §13.6.2 The core and the competitive equilibria (pp. 271-274)

| Source | Claim | Lean |
| --- | --- | --- |
| Prop 272.1 (p. 272) | Every competitive allocation is in the core | `proposition_272_1`, `proposition_272_1_alloc` (direct, book's proof; no monotonicity) (Exchange) |
| claim_13_6_j (p. 272) | An economy with a CE has a nonempty core | `claim_13_6_j` (Exchange) |
| claim_13_6_k (p. 272) | In a two-good two-agent economy the core may be large | `claim_13_6_k` (Exercise 274.1, k = 1: the competitive allocations form a proper subset of the core, a segment) (Exercise274) |
| claim_13_6_l, claim_13_6_r (pp. 272, 274) | The core shrinks to the competitive allocations as agents increase; "the larger k, the closer are the core and the CE of kE" | VERBAL (formal content: `proposition_273_1_iff`, `claim_13_6_n`, `ExchangeEconomy.typeAlloc_core_mono`) |
| Def (p. 272), replica economy | Replica kE: k copies of each agent, type ι(j) | `ExchangeEconomy.replica` (agents ι × Fin k, type = first component, k ≥ 1); `ExchangeEconomy.replica_toMWG` (= MWG `CoreEconomy.replica`, rfl) (Exchange) |
| Lemma 272.2 (p. 272) | Increasing, strictly quasi-concave preferences, k ≥ 1: in every core allocation of kE agents of the same type get the same bundle | `lemma_272_2`, `lemma_272_2_types` (via MWG `proposition_18_B_2` (MWGCoreFoundations.EqualTreatment) and the bridge `ExchangeEconomy.replica_core_eq_mwg`, `ExchangeEconomy.replica_stronglyMonotone`); only strict quasi-concavity assumed (it implies "increasing" with the standing assumptions; correction 20); instance `repSqrtEconomy_hyp` (Replica) |
| claim_13_6_m (pp. 272-273, proof of Lemma 272.2) | Type averages z_t: ∑ z_t = ∑ ω_t; z_t ≿_t worst agent's bundle (quasi-concavity); strictly if two bundles of type t differ | `repTypeAvg`, `claim_13_6_m_sum`, `claim_13_6_m_worst`, `claim_13_6_m_strict` (via MWG `avg_strict`); the final redistribution step is inside MWG `proposition_18_B_2` (Replica) |
| claim_13_6_n (p. 273) | Under Lemma 272.2 the core of kE is identified with type profiles and is a subset of the core of E | `claim_13_6_n`; without assumptions: `ExchangeEconomy.mem_core_of_typeAlloc`, monotonicity C_k ⊆ C_j (j ≤ k) `ExchangeEconomy.typeAlloc_core_mono`; allocations `ExchangeEconomy.isAllocation_typeAlloc_iff`, `sum_typeAlloc`; bridge to MWG's C_N `ExchangeEconomy.mem_CN_iff` (Replica) |
| Prop 273.1 (p. 273) | Increasing, strictly quasi-concave preferences, every ωᵢ ≫ 0; if the equal-treatment allocation of x is in the core of kE for every k ≥ 1, x is competitive | `proposition_273_1` (via MWG `proposition_18_B_3` (MWGCoreFoundations.DebreuScarf), `ExchangeEconomy.mem_CN_iff`, `ExchangeEconomy.isCompAlloc_iff_toMWG`); with the converse `proposition_273_1_iff`; instance `repSqrtEconomy_noTrade_compAlloc` (Replica) |
| claim_13_6_o (pp. 273-274, proof of Prop 273.1) | Q convex; 0 ∉ Q (rational α; irrational "approximation" omitted, correction 24); unit vectors in Q ⇒ p ≥ 0; p·xᵢ = p·ωᵢ; y ≻ᵢ xᵢ ⇒ p·y > p·ωᵢ ("pwᵢ > 0", misprint, correction 24) | `claim_13_6_o_pos` (p·ωᵢ > 0), `claim_13_6_o_eps` (ε → 0), `claim_13_6_o_alloc` (equality in an allocation), `claim_13_6_o_theta` (last step); convexity of Q, 0 ∉ Q with the rounding, separation: MWG `convex_strictUpper`, `exists_type_combination`, `exists_rounding`, `disjoint_improving_trades` inside `proposition_18_B_3` (Replica) |
| claim_13_6_p (p. 274) | In any CE of kE all agents of the same type consume the same bundle, so the CE is associated with a CE of E | FALSE as printed: `claim_13_6_p_printed_false` (Exercise274); corrected (strict quasi-concavity): `claim_13_6_p` (via MWG `replica_walras_equalTreatment`), `claim_13_6_p_assoc` (Replica) |
| claim_13_6_q (p. 274) | An equal-treatment CE of kE corresponds to a CE of E (same prices) and conversely | `claim_13_6_q` (k ≥ 1, no assumption on preferences) (Replica) |
| Exer 274.1 (p. 274) | ω₁ = (1,0), u₁ = x₁ + x₂; ω₂ = (0,1), u₂ = min{x₁, x₂}: find the core and the competitive allocations of kE for every k ≥ 1 | economy `ex274Economy` (`ex274Lin`, `ex274Min`, `ex274U`); CE: `exercise_274_1_compEq` (p₁ = p₂ > 0, `Ex274Form`, `ex274Form_iff`), `exercise_274_1_compAlloc`, k = 1 `exercise_274_1_compAlloc_one`; core k = 1: `exercise_274_1_core_one` ({((a,a),(1−a,1−a)) : a ∈ [1/2,1]}); core k ≥ 2 = competitive allocations: `exercise_274_1_core`, `exercise_274_1_core_subset` (blocking criterion `ex274_blocks`; steps `ex274_core_lin_ge`, `ex274_core_diag`, `ex274_core_sum`, `ex274_core_min_le`, `ex274_core_pair`, `ex274_core_min_eq`); instance `ex274Form_half`; hypotheses of 272.2 fail: `ex274_not_strictlyConvex` (Exercise274) |

## Notes (pp. 274-275)

| Source | Claim | Lean |
| --- | --- | --- |
| claim_13_notes_a, claim_13_notes_c (pp. 274-275) | Attributions (von Neumann–Morgenstern, Gillies, Shapley–Shubik, Bondareva, Shapley, Aumann–Peleg, Edgeworth, Shubik, Debreu–Scarf, Varian's diagrammatic proof, sources of Examples/Exercises, surveys, Peleg's axiomatizations) | VERBAL |
| claim_13_notes_b (p. 275) | Aumann (1964): with a continuum of agents the core coincides with the set of competitive equilibria | CITED, outside the chapter's mathematics (measure-theoretic economies; not formalised) |
