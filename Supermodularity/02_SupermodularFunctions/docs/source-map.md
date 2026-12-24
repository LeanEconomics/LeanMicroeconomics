# Source map: Supermodular functions and their maximizers (Sections 2.6-2.7)

Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998), Sections 2.6-2.7 (pp. 42-74). Lean names are relative to `Topkis.SupermodularFunctions`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 2.6 Supermodular Functions on a Lattice

### Definitions (pp. 42-43)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 42 | Increasing, strictly increasing, decreasing and strictly decreasing differences in `(x, t)` | `IncreasingDiffOn`, `StrictIncreasingDiffOn`, `DecreasingDiffOn`, `StrictDecreasingDiffOn`, `decreasingDiffOn_iff`, `strictDecreasingDiffOn_iff`, `decreasingDiffOn_neg_iff` |
| p. 42, text | The definition by sections: `f x t'' - f x t'` is increasing in `x` on the common part of the sections | `claim_2_6_increasingDiff_sections`, `claim_2_6_strictIncreasingDiff_sections` |
| p. 42, text | The two variables have the same role | `claim_2_6_increasingDiff_symm`, `claim_2_6_strictIncreasingDiff_symm` |
| p. 42 | The four notions for a function on a subset of a product `×_α X_α` | `IncreasingDiffPiOn`, `StrictIncreasingDiffPiOn`, `DecreasingDiffPiOn`, `StrictDecreasingDiffPiOn`, `increasingDiffPiOn_box_iff`, `strictIncreasingDiffPiOn_box_iff` |
| p. 43 | Supermodular, strictly supermodular, submodular, strictly submodular, valuation | `SupermodularOn`, `StrictSupermodularOn`, `SubmodularOn`, `StrictSubmodularOn`, `ValuationOn`, `submodularOn_iff`, `strictSubmodularOn_iff`, `valuationOn_iff`, `StrictSupermodularOn.supermodularOn` |

### Section 2.6.1 Characterization and Complementarity (pp. 42-49)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 42, text | Differentiable `f` on `ℝⁿ`: increasing differences iff `∂f/∂xᵢ` is increasing in `xⱼ` for all `i ≠ j` | `claim_2_6_deriv`, `claim_2_6_deriv_box`, `increasingDiffOn_iff_deriv_param` |
| p. 42, text | Twice differentiable `f` on `ℝⁿ`: increasing differences iff the mixed second partial derivatives are nonnegative | `claim_2_6_deriv2`, `claim_2_6_deriv2_box`, `claim_2_6_deriv2_box_decreasing`, `claim_2_6_deriv2_interior`, `increasingDiffOn_iff_deriv2`; strict sufficient conditions `strictIncreasingDiffPiOn_of_deriv2_pos`, `strictIncreasingDiffOn_of_deriv_param` |
| pp. 42-43, text | Complements: the additional utility `f (x + ε uᵢ) - f x` is increasing in the level of every other product | `claim_2_6_additional_utility` |
| p. 43, text | Complementary activities: a utility on the subsets of `S`, viewed on `{0,1}^S`; the additional utility of an activity is increasing in the set of other activities | `increasingDiffPiOn_indicator_iff`, `claim_2_6_marginal_iff` (finite `S`); false for infinite `S`: `claim_2_6_marginal_infinite_false` |
| p. 43, text | Substitutes: the same with decreasing differences | `claim_2_6_additional_utility_substitutes` |
| pp. 43-44, text | On a finite product of chains supermodularity is the same as increasing differences, and the same as supermodularity in each pair of components | `claim_2_6_supermodular_iff_increasingDiff`, `claim_2_6_pairwise` |
| p. 44, text | Supermodularity is a second-order property for twice differentiable functions | `claim_2_6_supermodular_deriv2`, `claim_2_6_submodular_deriv2` |
| p. 43, text | Strategic complements, other notions of complementarity | Terminology and references; not formalised. The comparison of the notions is in Section 2.9 of the book |
| Theorem 2.6.1, p. 44 | (Strictly) supermodular on a sublattice of any product of lattices implies (strictly) increasing differences | `theorem_2_6_1`, `theorem_2_6_1_strict`, `theorem_2_6_1_submodular`, `theorem_2_6_1_strictSubmodular`, `theorem_2_6_1_prod`, `theorem_2_6_1_prod_strict`, `theorem_2_6_1_prod_submodular` |
| Theorem 2.6.2, p. 45 | On a finite product of lattices, (strictly) increasing differences and (strict) supermodularity in each component imply (strict) supermodularity | `theorem_2_6_2`, `theorem_2_6_2_strict`, `theorem_2_6_2_submodular`, `theorem_2_6_2_strictSubmodular`, `theorem_2_6_2_box`, `theorem_2_6_2_box_strict`, `theorem_2_6_2_prod`, `theorem_2_6_2_prod_strict` |
| Corollary 2.6.1, p. 45 | On a finite product of chains (strictly) increasing differences imply (strict) supermodularity | `corollary_2_6_1`, `corollary_2_6_1_strict`, `corollary_2_6_1_box`, `corollary_2_6_1_box_strict`, `corollary_2_6_1_box_submodular`, `corollary_2_6_1_box_strictSubmodular`, `corollary_2_6_1_prod`, `corollary_2_6_1_prod_strict`, `corollary_2_6_1_prod_submodular`, `corollary_2_6_1_prod_strictSubmodular` |
| p. 45, text | Whitney's result on the rank function of a matroid | Reference only; not formalised |
| Example 2.6.1, pp. 45-46 | Corollary 2.6.1 fails for countably many chains | `infinitelyManyOnes`, `example_2_6_1` |
| Example 2.6.2(a), p. 46 | Every real function on a chain is a valuation; also strictly supermodular | `example_2_6_2_a`, `example_2_6_2_a_real`, `strictSupermodularOn_of_linearOrder` |
| Example 2.6.2(b), p. 46 | Supermodular set functions; equivalence with functions on `{0,1}^S` and on `ℝ^S` | `example_2_6_2_b`, `supermodularOn_indicatorVector_iff`, `example_2_6_2_b_real`; for finite sets `supermodularOn_finset_iff_marginal`, `supermodularOn_finset_iff_pair` |
| Example 2.6.2(c), p. 46 | `x₁ x₂` | `example_2_6_2_c`, `example_2_6_2_c_prod` |
| Example 2.6.2(d), p. 46 | `x · t` in `(x, t)` | `example_2_6_2_d` |
| Example 2.6.2(e), p. 46 | Cobb-Douglas function for `x ≥ 0` | `example_2_6_2_e` |
| Example 2.6.2(f), p. 46 | Perfect complements; the minimum of functions that are all increasing or all decreasing | `example_2_6_2_f_perfect_complements`, `example_2_6_2_f` |
| Example 2.6.2(f), last sentence, p. 46 | `min {αᵢ : i ∈ S}` as a function of the set `S` | `example_2_6_2_f_sets`, `example_2_6_2_f_sets_iff` (the value at the empty set matters) |
| Example 2.6.2(g), p. 46 | `-∑ abs (xᵢ - zᵢ)` | `example_2_6_2_g`, general form `supermodularOn_sum_concave_sub` |
| Example 2.6.2(h), p. 46 | `-∑ (xᵢ - zᵢ)²`; minus the Euclidean distance is not supermodular for `n ≥ 2` | `example_2_6_2_h`, `example_2_6_2_h_distance` |
| Example 2.6.2(i), p. 47 | The function that is `1` on the sets containing `Q` and `0` elsewhere | `example_2_6_2_i` |
| p. 47, text | Supermodular functions on `ℝⁿ` need not be continuous | `claim_2_6_no_regularity` |
| p. 47, text | On a finite product of chains it is enough to have supermodularity on the four-element sublattices in which each point differs from the meet in one component | `claim_2_6_four_element` |
| p. 47, text | The pairs in Theorem 2.6.3 are the pairs of distinct increasable covers | `claim_2_6_four_points_iff_covers`; with covers taken in `X` itself it is false: `claim_2_6_covers_in_set_false` |
| Theorem 2.6.3, pp. 47-48 | (Strict) supermodularity on a sublattice of a finite product of chains from the four-point sublattices that fill their box | `theorem_2_6_3`, `theorem_2_6_3_strict`, `theorem_2_6_3_iff`, `theorem_2_6_3_submodular`, `theorem_2_6_3_strictSubmodular` |
| p. 48, text | A real function is concave and convex iff it is affine | `claim_2_6_affine_iff`, `isAffineOn_of_convexOn_concaveOn` (one variable, on a convex set, as used in Lemma 2.6.2); `ℝⁿ`: remark with a reference, not formalised |
| Theorem 2.6.4, pp. 48-49 | On a finite product of chains separable is the same as valuation | `SeparableOn`, `theorem_2_6_4`, `theorem_2_6_4_box`, `SeparableOn.valuationOn` |

### Section 2.6.2 Transformations (pp. 49-58)

| Source | Claim | Lean |
| --- | --- | --- |
| Lemma 2.6.1(a), p. 49 | Positive multiples | `lemma_2_6_1_a`, `lemma_2_6_1_a_submodular` |
| Lemma 2.6.1(b), p. 49 | Sums | `lemma_2_6_1_b`, `lemma_2_6_1_b_submodular`, `supermodularOn_sum`, `submodularOn_sum` |
| Lemma 2.6.1(c), p. 49 | Pointwise limits | `lemma_2_6_1_c`, `lemma_2_6_1_c_submodular`, `supermodularOn_of_tendsto` |
| p. 49, text | The supermodular functions form a closed convex cone | `claim_2_6_closed_convex_cone` |
| p. 49, text | The concave functions on a convex set form a closed convex cone | `claim_2_6_concave_cone` |
| p. 49, text | The same for increasing differences | `lemma_2_6_1_a_increasingDiff`, `lemma_2_6_1_b_increasingDiff`, `lemma_2_6_1_c_increasingDiff`, `lemma_2_6_1_increasingDiffPi` |
| p. 49, text | Parts (a) and (b), but not (c), hold in the strict versions | `lemma_2_6_1_a_strict`, `lemma_2_6_1_b_strict`, `lemma_2_6_1_a_strictIncreasingDiff`, `lemma_2_6_1_b_strictIncreasingDiff`, `claim_2_6_strict_limit_false` |
| Corollary 2.6.2, p. 50 | The expected value of a supermodular function is supermodular | `corollary_2_6_2`, `corollary_2_6_2_submodular`, `supermodularOn_integral`, `increasingDiffOn_integral` |
| p. 50, text | The expected value of a concave function is concave | `claim_2_6_concave_expected_value` |
| Example 2.6.3, p. 50 | The net value `f x + t · x` is supermodular in `(x, t)` | `example_2_6_3`, `example_2_6_3_net_value` |
| p. 50, text | Summary of Lemma 2.6.2: the sign condition; convexity or concavity as a necessary and sufficient condition | `claim_2_6_sign_necessary`, `claim_2_6_same_sign_iff`, `claim_2_6_opposite_sign_iff` |
| Lemma 2.6.2(a), pp. 50-51 | `aᵢ > 0`, `g` convex | `lemma_2_6_2_a`, `lemma_2_6_2_a_nonpos`, `lemma_2_6_2_a_concave`, `convexOn_increment` |
| Lemma 2.6.2(b), pp. 50-51 | `n = 2`, opposite signs, `g` concave | `lemma_2_6_2_b`, `lemma_2_6_2_b_general` |
| Lemma 2.6.2(c), pp. 51-52 | Convexity of `g` is necessary | `lemma_2_6_2_c`, `lemma_2_6_2_c_general`, `lemma_2_6_2_c_neg` |
| Lemma 2.6.2(d), pp. 51-52 | Concavity of `g` is necessary | `lemma_2_6_2_d`, `lemma_2_6_2_d_general` |
| Lemma 2.6.2(e), pp. 51-52 | `n ≥ 3` with both signs: `g` is affine | `lemma_2_6_2_e` |
| p. 52 | Superadditive, subadditive, additive | `SuperadditiveOn`, `SubadditiveOn`, `AdditiveOn`, `subadditiveOn_iff`, `additiveOn_iff` |
| Example 2.6.4, pp. 52-53 | An additive function that is nowhere continuous: neither convex nor concave nor affine, but every `g (∑ aᵢ xᵢ)` is a valuation | `exists_additive_nowhere_continuous`, `example_2_6_4`, `valuationOn_additive_comp` |
| p. 53 | Weak cost complementarity, condition (2.6.1); the remark on `x'' ∨ x'''` and `x'' ∧ x'''` | `WeakCostComplementarity`, `claim_2_6_disjoint_support` |
| p. 53, text | Weak cost complementarity: the form with a single product `i`; decreasing differences; submodularity | `claim_2_6_weakCostComplementarity_iff_unit`, `claim_2_6_weakCostComplementarity_iff_decreasingDiff`, `claim_2_6_weakCostComplementarity_iff_submodular` |
| p. 53, text | Twice differentiable cost function: the mixed second partial derivatives are nonpositive | `claim_2_6_weakCostComplementarity_deriv`, `claim_2_6_weakCostComplementarity_deriv_interior` |
| p. 53 | Cost complementarity; equivalent to submodularity of `c (x + y)` in `(x, y)` | `CostComplementarity`, `CostComplementarity.weak`, `claim_2_6_costComplementarity_iff` |
| p. 53, text | Cost complementarity implies submodularity and, with continuity, concavity in each component | `claim_2_6_costComplementarity_submodular`, `claim_2_6_costComplementarity_concave`, `CostComplementarity.concaveOn_update` |
| p. 53, text | Without continuity concavity fails even for `n = 1` | `lemma_2_6_3_continuity_needed` |
| p. 53, text | Conversely, submodularity and concavity in each component imply cost complementarity | `claim_2_6_costComplementarity_of_concave`, `claim_2_6_costComplementarity_iff_concave` |
| pp. 53-54, text | Twice differentiable cost function: all second partial derivatives are nonpositive | `claim_2_6_costComplementarity_deriv` |
| p. 54 | Economies of scope, supportable cost functions | `EconomiesOfScope`, `Supportable` |
| p. 54, text | With a subadditive cost function the industry is a natural monopoly | `claim_2_6_natural_monopoly` |
| p. 54, text | Subadditivity implies economies of scope; for `c 0 = 0` cost complementarity implies subadditivity and weak cost complementarity implies economies of scope | `claim_2_6_subadditive_economiesOfScope`, `claim_2_6_costComplementarity_subadditive`, `claim_2_6_weakCostComplementarity_economiesOfScope` |
| Lemma 2.6.3, pp. 54-55 | Cost complementarity, continuity and `c 0 ≥ 0` imply supportability | `lemma_2_6_3`, `supportable_of_submodular_concave`, `lemma_2_6_3_instance` |
| p. 54, text | Continuity cannot be left out of Lemma 2.6.3 (remark on Sharkey and Telser) | `lemma_2_6_3_continuity_needed` |
| Lemma 2.6.4, pp. 56-57 | The composition `g (f₁ x, …, f_k x, x)` is supermodular, both versions | `lemma_2_6_4`, `lemma_2_6_4_submodular`, `lemma_2_6_4_one`; inequality (2.6.2) is `increment_le_of_increasingDiff_convex` |
| pp. 55-56, text | An increasing (decreasing) convex function of an increasing supermodular (submodular) function is supermodular | `claim_2_6_convex_comp`, `claim_2_6_convex_comp_submodular`, `claim_2_6_concave_comp` |
| p. 56, text | An increasing convex function of a convex function is convex | `claim_2_6_convex_comp_convex` |
| Corollary 2.6.3, p. 58 | Products of nonnegative increasing (decreasing) supermodular functions | `corollary_2_6_3`, `corollary_2_6_3_decreasing`, `SupermodularOn.mul` |
| Example 2.6.5, p. 58 | `log (x₁ + x₂)` is not supermodular; it is strictly submodular | `example_2_6_5`, `example_2_6_5_deriv` |

### Section 2.6.3 Ordinal Generalizations (pp. 58-64)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 59 | Quasisupermodular functions, the single crossing property, the strict single crossing property | `QuasisupermodularOn`, `SingleCrossingOn`, `StrictSingleCrossingOn`, `StrictSingleCrossingOn.singleCrossingOn`, `StrictIncreasingDiffOn.strictSingleCrossingOn` |
| Lemma 2.6.5(a), p. 60 | Functions on a chain | `lemma_2_6_5_a` |
| Lemma 2.6.5(b), p. 60 | Supermodular implies quasisupermodular | `lemma_2_6_5_b` |
| Lemma 2.6.5(c), p. 60 | Quasisupermodular implies single crossing in both orders | `lemma_2_6_5_c` |
| Lemma 2.6.5(d), p. 60 | The converse for two chains | `lemma_2_6_5_d` |
| Lemma 2.6.5(e), p. 60 | Increasing differences imply single crossing in both orders | `lemma_2_6_5_e`, `IncreasingDiffOn.singleCrossingOn` |
| Lemma 2.6.5(f), p. 60 | Strictly increasing transformations of quasisupermodular functions | `lemma_2_6_5_f` |
| Lemma 2.6.5(g), p. 60 | Strictly increasing transformations of functions with the single crossing property | `lemma_2_6_5_g` |
| p. 60, text | In (f) and (g) the range is a chain | `claim_2_6_chain_range_needed` (this hypothesis cannot be dropped) |
| pp. 59-60, text | Product of `n` chains: single crossing in `(x_I, x_{N \ I})` for all proper nonempty `I` implies quasisupermodularity | `joinComponents`, `claim_2_6_singleCrossing_partition` (with the converse) |
| p. 60, text | Quasisupermodular functions into a chain are quasisupermodular on the dual lattice | `claim_2_6_quasisupermodular_dual` |
| p. 60, text | A strictly increasing function of a supermodular function is quasisupermodular | `claim_2_6_strictMono_comp_supermodular` |
| Example 2.6.6, p. 61 | A quasisupermodular function that is not a strictly increasing transformation of a supermodular function | `milgromShannonExample`, `example_2_6_6_quasisupermodular`, `example_2_6_6`, `example_2_6_6_not_transformation` |
| p. 61, text | It can be represented by a real-valued function | `example_2_6_6_real_valued` |
| p. 61, text | A strictly increasing function on a lattice is quasisupermodular | `claim_2_6_strictMono_quasisupermodular` |
| Example 2.6.7, pp. 61-62 | The identity from `ℝ²` to the lexicographic plane is quasisupermodular and not a strictly increasing transformation of a real function | `example_2_6_7`, `claim_2_6_lex_not_representable` |
| Example 2.6.8, p. 63 | Three chains: single crossing in each pair does not imply quasisupermodularity | `shannonTable`, `example_2_6_8` |
| Example 2.6.9, p. 63 | The single crossing property is not symmetric | `example_2_6_9` |
| Example 2.6.10, p. 63 | Pointwise limits preserve neither property | `limitExample`, `example_2_6_10` |
| p. 62, text | The sum of a quasisupermodular and a linear function need not be quasisupermodular | `claim_2_6_sum_quasisupermodular_false`; for each function that is not supermodular: `theorem_2_6_5` |
| p. 62, text | Uses of the ordinal conditions for sets of maximizers | Announcement of results in Sections 2.7 and 2.8 |
| Theorem 2.6.5, pp. 63-64 | `f x + p · x` quasisupermodular for all `p` iff `f` supermodular | `theorem_2_6_5`, `exists_dot_eq` |
| Theorem 2.6.6, p. 64 | `f x t + p · x` has the single crossing property for all `p` iff `f` has increasing differences | `theorem_2_6_6` |

### Section 2.6.4 Log-Supermodularity (pp. 64-66)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 64 | Log-supermodular, log-submodular | `LogSupermodularOn`, `LogSubmodularOn`, `logSupermodularOn_inv_iff` |
| p. 64, (2.6.3) | The product form of the condition | `claim_2_6_logSupermodular_iff`, `claim_2_6_logSubmodular_iff` |
| p. 64, text | Log-supermodular implies quasisupermodular | `claim_2_6_logSupermodular_quasisupermodular` |
| p. 64, text | Positive functions on a chain | `claim_2_6_log_chain` |
| p. 64, text | Products and positive multiples | `LogSupermodularOn.mul`, `claim_2_6_logSupermodular_prod`, `claim_2_6_logSupermodular_const_mul` |
| pp. 64-65, text | Positive limits | `claim_2_6_logSupermodular_limit` |
| p. 65, text | Sums, and strictly increasing separable functions, need not be log-supermodular | `claim_2_6_logSupermodular_sum_false` |
| p. 65 | Multiplicatively separable; the Cobb-Douglas function | `MultiplicativelySeparableOn`, `multiplicativelySeparableOn_iff_log`, `claim_2_6_cobbDouglas_multiplicativelySeparable`, `claim_2_6_cobbDouglas_log` |
| p. 65, text | Finite product of chains: log-supermodular and log-submodular iff multiplicatively separable | `claim_2_6_multiplicativelySeparable_iff` |
| Lemma 2.6.6(a), p. 65 | Increasing (decreasing) and log-supermodular implies supermodular | `lemma_2_6_6_a` |
| Lemma 2.6.6(b), p. 65 | Increasing (decreasing), positive and submodular implies log-submodular | `lemma_2_6_6_b` |
| Example 2.6.11, pp. 65-66 | The price elasticity `-p ∂log f/∂p` is decreasing in `t` iff `log f` has increasing differences; the two consequences | `priceElasticity`, `example_2_6_11_formula`, `example_2_6_11`, `example_2_6_11_of_logSupermodular`, `example_2_6_11_chain`, `example_2_6_11_instance` |

## Section 2.7.1: sets of maximizers (pp. 66-70)

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 2.7.1, p. 66 | the maximizers of a supermodular function on a lattice form a sublattice | `theorem_2_7_1`, `theorem_2_7_1_univ`; dual `theorem_2_7_1_min` |
| p. 66 | the maxima of a concave function on a convex set form a convex set | `claim_2_7_concave_argmax_convex` |
| p. 66 | Ore's proof for maximal deficiencies in a network | not formalised: a reference to the literature |
| p. 66 | selecting the greatest or least optimal solution | `corollary_2_7_1_a_greatest_least`, `corollary_2_7_1_b_greatest_least`; the use in Theorem 2.8.3 is in Section 2.8 |
| Corollary 2.7.1(a), p. 67 | finite domain: the maximizers form a nonempty subcomplete sublattice | `corollary_2_7_1_a`, `maximizers_nonempty_of_finite` |
| Corollary 2.7.1(b), p. 67 | compact domain in `ℝⁿ`, upper semicontinuous objective: nonempty, compact and subcomplete | `corollary_2_7_1_b` |
| Corollary 2.7.1, last statement, p. 67 | a greatest and a least maximizer | `corollary_2_7_1_a_greatest_least`, `corollary_2_7_1_b_greatest_least` |
| Theorem 2.7.2, p. 67 | the maximizers of a quasisupermodular function into a chain form a sublattice | `theorem_2_7_2` |
| Theorem 2.7.3, first statement, p. 67 | supermodular if all linear perturbations have sublattices of maximizers on all sublattices | `theorem_2_7_3` |
| Theorem 2.7.3, second statement, pp. 67-68 | a non-supermodular function has a perturbation with exactly two unordered maximizers on four points | `theorem_2_7_3_moreover`, `converses_argmax_four`, `converses_four_isSublattice`, `converses_pair_not_isSublattice` |
| p. 67 | Theorems 2.7.3 and 2.7.4 characterize supermodular functions | `theorem_2_7_3_iff`, `theorem_2_7_4_iff` |
| p. 67 | linear perturbations are among the separable ones | `claim_2_7_linear_separable` |
| Theorem 2.7.4, p. 68 | supermodular if all separable perturbations have sublattices of maximizers on the whole domain | `theorem_2_7_4`, `converses_exists_pair` |
| Theorem 2.7.5, p. 69 | the maximizers of a strictly supermodular function form a chain | `theorem_2_7_5`; dual `theorem_2_7_5_min` |
| p. 69 | a strictly concave function on a convex set has at most one maximizer | `claim_2_7_strictConcave_argmax_subsingleton` |

## Section 2.7.2: preservation of supermodularity (pp. 70-74)

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 2.7.6, p. 70 | the finite supremum of a supermodular function over sections is supermodular on the projection | `partialSup`, `theorem_2_7_6`, `theorem_2_7_6_isLUB`, `preservation_map` |
| Theorem 2.7.6, special cases | attained maxima, finite sections, a fixed feasible set | `theorem_2_7_6_max`, `theorem_2_7_6_finite`, `theorem_2_7_6_prod`, `theorem_2_7_6_finset` |
| Theorem 2.7.6, dual | minimizing a submodular function | `partialInf`, `theorem_2_7_6_min`, `theorem_2_7_6_min_isGLB` |
| p. 70 | concavity is preserved under maximization | `claim_2_7_concave_partialSup` |
| p. 70 | complementary products remain complementary after optimizing over some of them | `example_2_7_1` |
| p. 70 | validity of simplified models | not formalised: verbal remark; its content is `example_2_7_1` |
| Theorem 2.7.7, p. 71 | the attained maximum of a strictly supermodular function is strictly supermodular | `theorem_2_7_7`, `theorem_2_7_7_partialSup`, `preservation_map_strict`; dual `theorem_2_7_7_min` |
| Example 2.7.1, p. 71 | the consumption model of Example 2.1.1 | `optimizedUtility`, `example_2_7_1`, `complementary_increasingDiff` |
| Corollary 2.7.2, p. 71 | supermodularity in the coordinates that are not optimized | `corollary_2_7_2` |
| Example 2.7.2, p. 72 | `f(x) + t · x` is supermodular in `(x, t)`, and its supremum is supermodular in `t` | `example_2_7_2_joint`, `example_2_7_2_supermodular` |
| Example 2.7.2, p. 72 | the optimal net value is convex in prices | `example_2_7_2_convex` |
| Example 2.7.2, p. 72 | the gain from a price reduction is decreasing in the initial prices | `example_2_7_2` |
| Corollary 2.7.3, p. 72 | the optimal net value is supermodular in prices | `netValue`, `corollary_2_7_3` |
| Example 2.7.3, p. 72 | the pairs `(x, I)` form a sublattice | `example_2_7_3_sublattice` |
| Example 2.7.3, p. 72 | the value of one more product increases with the set of available products | `example_2_7_3` |
| Corollary 2.7.4, p. 73 | optimal utility is supermodular in the set of available products | `availableUtility`, `corollary_2_7_4`, `corollary_2_7_4_finset` |
| p. 73 | extension of a function from a subset | Mathlib `Set.EqOn` |
| Theorem 2.7.8, p. 73 | supermodular extension to `ℝⁿ`, finite or continuously differentiable case | `theorem_2_7_8`, `theorem_2_7_8_of_penalty`, `theorem_2_7_8_lipschitz`, `extension_of_penalty` |
| (2.7.5), p. 73 | the penalty inequality holds for some `γ` | `extension_exists_penalty_finite`; differentiable case in the proof of `theorem_2_7_8` |
| p. 73 | the corresponding extension result for concave functions | `claim_2_7_concave_extension` |
| p. 73 | further extension conditions in Topkis [1978] | not formalised: no statement is given |
| Example 2.7.4, p. 73 | from the edges of an acyclic network to the edges of the full network | `acyclicEdges`, `fullEdges`, `example_2_7_4`, `example_2_7_4_fin`, `extension_two_chains` |
| Theorem 2.7.9, pp. 73-74 | each nonempty compact sublattice of `ℝⁿ` is the set of maximizers of a supermodular function on `ℝⁿ` | `theorem_2_7_9`, `theorem_2_7_9_closed`, `l1Dist`, `extension_l1_supermodular` |
| p. 74 | the version for finite lattices | not formalised here: a pointer to Theorem 3.7.7 |

There are no computational-complexity or algorithm-correctness claims on pp. 66-74.
