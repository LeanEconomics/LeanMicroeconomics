# Source map: Lattices, the induced set order and fixed points (Sections 2.2-2.5)

Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998), Sections 2.2-2.5 (pp. 11-42). Lean names are relative to `Topkis.Lattices`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 2.2.1: definitions, notation and basic properties (pp. 11-17)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 11 | strict order | `claim_2_2_lt_iff` |
| p. 11 | partially ordered set; the dual is one | Mathlib `PartialOrder`, `claim_2_2_dual` |
| p. 11 | covers | `claim_2_2_covers_iff` |
| p. 11 | ordered and unordered pairs, chains | `claim_2_2_chain_iff` |
| Example 2.2.1(a), p. 12 | the real line | `example_2_2_1_a` |
| Example 2.2.1(b), p. 12 | `ℝⁿ` | `example_2_2_1_b` |
| Example 2.2.1(c), p. 12 | direct products | `example_2_2_1_c` |
| Example 2.2.1(d), p. 12 | power sets and indicator vectors | `indicatorVector`, `example_2_2_1_d` |
| Example 2.2.1(e), p. 12 | lexicographic order on `ℝⁿ`, a chain | `LexLE`, `lexLE_iff_toLex_le`, `example_2_2_1_e` |
| p. 12 | conventions on the order of a subset | conventions, followed throughout |
| pp. 12-13 | bounds, greatest and least elements, suprema | Mathlib `IsGreatest`, `IsLeast`, `IsLUB`, `IsGLB` |
| p. 13 | maximal and minimal elements | `claim_2_2_maximal_iff` |
| p. 13 | a greatest element is maximal | `claim_2_2_greatest_maximal` |
| p. 13 | at most one greatest element | `claim_2_2_greatest_unique` |
| p. 13 | any number of maximal elements | `claim_2_2_any_number_of_maximal` |
| p. 13 | distinct maximal elements are unordered | `claim_2_2_maximal_unordered` |
| Example 2.2.2, p. 13 | the supremum depends on the underlying set | `example_2_2_2` |
| Example 2.2.3(a), p. 13 | the real line is a lattice | `example_2_2_3_a` |
| Example 2.2.3(b), p. 13 | any chain is a lattice | `example_2_2_3_b` |
| Example 2.2.3(c), p. 13 | `ℝⁿ` is a lattice | `example_2_2_3_c` |
| Example 2.2.3(d), p. 13 | direct products of lattices | `example_2_2_3_d`, `example_2_2_3_d_apply` |
| Example 2.2.3(e), p. 13 | power sets are lattices | `example_2_2_3_e` |
| p. 13 | sublattices | Mathlib `IsSublattice`, `claim_2_2_isSublattice_iff` |
| p. 13 | a sublattice is a lattice with the same operations | `claim_2_2_sublattice_is_lattice` |
| pp. 13-14 | a sublattice of a sublattice is a sublattice | `claim_2_2_sublattice_trans` |
| Example 2.2.4, p. 14 | a lattice in the plane that is not a sublattice | `fourPoints`, `fourPoints_mem`, `example_2_2_4` |
| Example 2.2.5(a), p. 14 | subsets of the real line | `example_2_2_5_a` |
| Example 2.2.5(b), p. 14 | subsets of a chain | `example_2_2_5_b` |
| Example 2.2.5(c), p. 14 | sublattices of `ℝⁿ` | `example_2_2_5_c` |
| Example 2.2.5(d), p. 14 | direct products of sublattices | `example_2_2_5_d` |
| Example 2.2.5(e), p. 14 | closed intervals | `example_2_2_5_e` |
| p. 14 | the closure of a sublattice is a sublattice | `claim_2_2_closure`, `continuousSup_continuousInf_pi`, `claim_2_2_closure_real` |
| Example 2.2.6, p. 14 | the budget set is not a sublattice for `n ≥ 2` | `budgetSet`, `example_2_2_6_unit_vectors`, `example_2_2_6_not_sublattice` |
| Example 2.2.6, pp. 14-15 | the transformed set is a sublattice | `cumulativeBudgetSet`, `example_2_2_6_sublattice` |
| Example 2.2.6, p. 15 | one-to-one correspondence by partial sums | `partialSums`, `partialSums_eq_add`, `partialSums_pred`, `example_2_2_6_bijection` |
| p. 15 | increasing, decreasing, strictly increasing functions | `claim_2_2_increasing` |
| p. 15 | "nondecreasing" is weaker than "increasing" | `claim_2_2_nondecreasing_not_increasing` |
| p. 15 | level sets | `levelSet` |
| p. 15 | generalized indicator functions | `IsGeneralizedIndicator`, `isGeneralizedIndicator_ite`, `claim_2_2_indicator` |
| p. 15 | their level sets | `claim_2_2_generalizedIndicator_levelSets`, `claim_2_2_generalizedIndicator_levelSets_printed_false` |
| p. 15 | increasing sets | `claim_2_2_increasing_set_iff`, `claim_2_2_increasing_set_indicator` |
| p. 16 | a maximal element of a lattice is greatest | `claim_2_2_maximal_is_greatest` |
| p. 16 | finite partially ordered sets have maximal elements | `claim_2_2_finite_maximal` |
| p. 16 | compact subsets of `ℝⁿ` have maximal elements | `claim_2_2_compact_maximal_of_strictMono`, `claim_2_2_compact_maximal` |
| p. 16 | sublattices without a greatest element | `claim_2_2_no_greatest` |
| Lemma 2.2.1, p. 16 | finite subsets of a sublattice | `lemma_2_2_1`, `lemma_2_2_1_greatest` |
| p. 16 | sections and projections | `sectionAt`, `claim_2_2_projection_eq` |
| p. 16 | the parallel facts for convex sets | `claim_2_2_convex_analogues` |
| Lemma 2.2.2, p. 17 | intersections of sublattices | `lemma_2_2_2` |
| Lemma 2.2.3(a), p. 17 | sections of sublattices | `lemma_2_2_3_a`, `lemma_2_2_3_a_fst` |
| Lemma 2.2.3(b), p. 17 | projections of sublattices | `lemma_2_2_3_b`, `lemma_2_2_3_b_fst`, `isSublattice_image_eval`, `isSublattice_image_pair` |

## Section 2.2.2: sublattice structure (pp. 17-28)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 18 | bivariate sets and generators | `bivariateSet`, `IsBivariateSet` |
| p. 18 | a bivariate set is a sublattice exactly when its generator is | `claim_2_2_bivariate_sublattice_iff`, `isSublattice_bivariateSet`, `exists_apply_eq_pair` |
| Lemma 2.2.4, p. 18 | sublattices as intersections of `n(n-1)/2` bivariate sublattices | `lemma_2_2_4`, `lemma_2_2_4_projections`, `mem_iff_forall_pair`, `mem_of_forall_pair` |
| pp. 18-24 | numbers of unordered and ordered pairs | `card_unordered_pairs`, `card_ordered_pairs`, `out_fst_ne_out_snd`, `forall_unordered_pairs_iff` |
| pp. 18-19 | bimonotone hulls | `bimonotoneHull₁`, `bimonotoneHull₂`, `mem_bimonotoneHull₁`, `mem_bimonotoneHull₂`, `subset_bimonotoneHull` |
| pp. 19-20 | hulls and bimonotone sets that are not sublattices | `claim_2_2_hull_not_sublattice` |
| Lemma 2.2.5(a), p. 19 | hulls of a sublattice are sublattices | `lemma_2_2_5_a` |
| Lemma 2.2.5(b), p. 19 | sections of a sublattice | `lemma_2_2_5_b`, `lemma_2_2_5_b_interval` |
| Lemma 2.2.5(c), p. 19 | a sublattice from its hulls and projections | `lemma_2_2_5_c` |
| p. 20 | bimonotone sets; they equal one of their hulls | `IsBimonotone`, `claim_2_2_bimonotone_iff_hull` |
| p. 20 | hulls are bimonotone | `claim_2_2_hull_bimonotone` |
| p. 20 | a bimonotone set containing `S` contains a hull of `S` | `claim_2_2_hull_minimal` |
| p. 20 | bimonotone sets and hulls in products of two chains | `claim_2_2_bimonotone_chains`, `claim_2_2_hull_chains` |
| p. 20 | bimonotone subsets of a finite product | `IsBimonotoneSet`, `isBimonotoneSet_iff`, `IsBimonotoneSet.isSublattice` |
| Theorem 2.2.1, pp. 20-21 | sublattices as intersections of `n(n-1)` bimonotone sublattices and a direct product | `theorem_2_2_1`, `theorem_2_2_1_hulls`, `theorem_2_2_1_chains`, `mem_iff_forall_hull`, `pairHull`, `mem_pairHull`, `pairHull_spec` |
| p. 21 | constraint sets as level sets | `claim_2_2_levelSet_of_set` |
| p. 21 | sublattice-generating functions | `IsSublatticeGenerating`, `isSublatticeGenerating_iff_min_le`, `isSublatticeGenerating_iff_lt` |
| p. 21 | generalized indicator functions of sublattices | `claim_2_2_generalizedIndicator_sublattice` |
| Lemma 2.2.6(a), p. 22 | pointwise infima | `IsPointwiseInf`, `IsPointwiseInf.levelSet_eq`, `lemma_2_2_6_a` |
| Lemma 2.2.6(b), p. 22 | infima of generalized indicator functions | `lemma_2_2_6_b`, `lemma_2_2_6_b_necessity` |
| p. 23 | univariate and bivariate functions | `IsUnivariate`, `IsBivariate`, `claim_2_2_dependsOn_iff` |
| p. 23 | bimonotone functions | `IsBimonotoneIn`, `IsBimonotoneFun`, `claim_2_2_bimonotone_fun_iff`, `IsBimonotoneFun.isBivariate` |
| p. 23 | indicators of bivariate and bimonotone sets, level sets | `claim_2_2_indicator_bivariate`, `claim_2_2_indicator_bimonotone`, `claim_2_2_levelSet_bimonotone` |
| p. 23 | sublattice-generating functions on products of chains | `claim_2_2_generating_chains` |
| Theorem 2.2.2(a), p. 23 | `n(n-1)/2` bivariate functions | `theorem_2_2_2_a`, `theorem_2_2_2_a_explicit`, `exists_envelope`, `exists_isLUB_of_exists_isGLB` |
| Theorem 2.2.2(b), p. 23 | `n(n-1)` bimonotone and `n` univariate functions | `theorem_2_2_2_b`, `theorem_2_2_2_b_explicit` |
| Theorem 2.2.2(c), p. 24 | univariate functions on chains | `theorem_2_2_2_c` |
| Theorem 2.2.2(d), p. 24 | bimonotone functions on chains | `theorem_2_2_2_d` |
| Theorem 2.2.2(e), p. 24 | their pointwise infima | `theorem_2_2_2_e` |
| Theorem 2.2.2(f), p. 24 | the converse for functions bounded above | `theorem_2_2_2_f` |
| p. 25 | separable functions | `IsSeparable`, `separable_sum_update_pair` |
| Lemma 2.2.7, p. 25 | separable sublattice-generating functions | `lemma_2_2_7`, `separable_pair_opposite` |
| Example 2.2.7(a), p. 25 | systems of bimonotone constraints | `IsBimonotoneTwo`, `example_2_2_7_a`, `example_2_2_7_a_chains` |
| Example 2.2.7(a), pp. 25-26 | representation by `n²` functions | `example_2_2_7_a_converse`, `example_2_2_7_a_system`, `real_exists_isGLB` |
| Example 2.2.7(b), p. 26 | systems of linear inequalities | `example_2_2_7_b`, `system_isSublattice_iff`, `linear_isSublatticeGenerating_iff` |
| Example 2.2.7(b), p. 26 | duals of transportation problems as special cases | not formalised here: a pointer to Section 3.4 |
| Example 2.2.7(c), p. 26 | selecting activities | `example_2_2_7_c` |
| Example 2.2.7(d), p. 26 | edges of an acyclic network | `example_2_2_7_d` |
| p. 27 | increasable sets, corresponding vectors, increasable covers | `CorrespondsTo`, `IsIncreasable`, `IsIncreasableCover`, `claim_2_2_increasableCover_iff_covBy` |
| p. 27 | working lemmas on covers | `IsIncreasableCover.eq_of_subset`, `CorrespondsTo.apply_eq`, `correspondsTo_setOf_lt`, `isIncreasable_empty`, `exists_increasableCover_subset`, `IsIncreasableCover.eq_singleton`, `isIncreasableCover_singleton`, `isIncreasable_singleton` |
| p. 27 | increasable sets are closed under union and intersection | `claim_2_2_increasable_sublattice` |
| p. 27 | a corresponding vector need not cover; many correspond | `claim_2_2_corresponds_not_covBy` |
| p. 27 | covers when `S` is the whole product, and `ℝⁿ` | `claim_2_2_cover_univ`, `claim_2_2_cover_real` |
| p. 27 | covers when `S` is bivariate | `claim_2_2_cover_bivariate` |
| p. 27 | the example `x₁ = x₂` | `claim_2_2_cover_equal_components` |
| p. 27 | covers differ between points | `quadrantAndDiagonal`, `claim_2_2_cover_depends_on_point` |
| Theorem 2.2.3(a), p. 27 | distinct increasable covers are disjoint | `theorem_2_2_3_a` |
| Theorem 2.2.3(b), p. 27 | the four points between two covers | `theorem_2_2_3_b` |
| Theorem 2.2.3(c), p. 28 | existence of such a pair below two unordered points | `theorem_2_2_3_c` |

## Section 2.3 Completeness and topological properties (pp. 29-32)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 29, definition | complete lattice: each nonempty subset has a supremum and an infimum | `IsCompleteLatticeOn`, `completeness_univ_iff`, `completeness_on_iff_subtype`, `claim_2_3_complete_iff_completeLattice` |
| p. 29, text | a finite lattice is complete | `claim_2_3_finite_complete` |
| p. 29, text | a nonempty complete lattice has a greatest and a least element | `claim_2_3_complete_greatest_least`, `IsCompleteLatticeOn.exists_isGreatest`, `IsCompleteLatticeOn.exists_isLeast` |
| p. 29, definition | subcomplete sublattice | `IsSubcomplete` |
| p. 29, text | a finite sublattice is subcomplete; every sublattice of a finite lattice is subcomplete | `claim_2_3_finite_subcomplete`, `claim_2_3_sublattice_of_finite` |
| p. 29, text | closed intervals of a complete lattice are subcomplete, with the same suprema and infima | `claim_2_3_closed_interval`, `claim_2_3_sup_eq`, `claim_2_3_inf_eq`; empty subset: `claim_2_3_closed_interval_empty_printed_false` |
| p. 29, text | in a subcomplete sublattice suprema and infima agree with those of the lattice; it is a complete lattice; it has a greatest and a least element if nonempty | `claim_2_3_sup_eq`, `claim_2_3_inf_eq`, `claim_2_3_subcomplete_complete`, `IsSubcomplete.exists_isGreatest`, `IsSubcomplete.exists_isLeast` |
| p. 29, text | `[0,1) ∪ {2}` is complete but not subcomplete in `[0,2]` | `claim_2_3_complete_not_subcomplete` |
| p. 29, definition | interval topology and its closed sets | `intervalTopology`, `IsClosedInterval`, `claim_2_3_interval_topology_closed` |
| p. 29, text (Frink 1942) | a complete lattice is compact in its interval topology | `claim_2_3_frink` |
| p. 29, text (Birkhoff 1967) | a lattice compact in its interval topology is complete | `claim_2_3_birkhoff` |
| p. 29, text | join, meet, supremum and infimum need not have the convenient forms in a lattice contained in `R^n` | not formalised here: refers back to Examples 2.2.2 and 2.2.4 |
| p. 29, text | `[0,1) ∪ {2}` is complete and compact in its interval topology | `claim_2_3_gap_complete`, `claim_2_3_gap_compact` |
| pp. 29-30, text | sets closed in the interval topology of `X ⊆ R^n` are relatively closed | `claim_2_3_interval_closed_relatively_closed` |
| p. 30, text | the inclusion can be strict: `[0,1)` in `[0,1) ∪ {2}` | `claim_2_3_gap_relatively_closed` |
| Theorem 2.3.1 | a sublattice of `R^n` is subcomplete iff compact | `theorem_2_3_1`, `theorem_2_3_1_chain` |
| p. 30, text | suprema and infima in a compact sublattice of `R^n` | `claim_2_3_compact_sup_inf_eq` |
| Corollary 2.3.1 | a nonempty closed sublattice of `R^n` bounded above (below) has a greatest (least) element | `corollary_2_3_1_greatest`, `corollary_2_3_1_least` |
| Corollary 2.3.2 | a nonempty compact sublattice of `R^n` has a greatest and a least element | `corollary_2_3_2` |
| p. 31, definition | relative topology | Mathlib's subspace topology and `IsCompact` |
| p. 31, text (Topkis 1977) | with the interval topology, a sublattice is subcomplete iff compact | `claim_2_3_interval_subcomplete_iff_compact` |
| p. 31, definition | product topology and its closed sets | `claim_2_3_product_topology_closed` |
| p. 31, text (Frink 1942) | with greatest and least elements the interval topology of a product is the product of the interval topologies | `claim_2_3_frink_product` |
| p. 31, text | in general a set closed in the interval topology of the product is closed in the product topology | `claim_2_3_interval_closed_product_closed` |
| p. 31, text | the interval topology of `R^1` is the usual topology | `claim_2_3_interval_topology_chain` |
| p. 31, text | the half-plane `x_1 ≥ 0` is closed in the product topology but not in the interval topology of `R^2` | `claim_2_3_half_plane` |
| p. 31, text (Topkis 1977) | a sublattice of a product is subcomplete iff compact in the product of the interval topologies | `claim_2_3_product_subcomplete_iff_compact` |
| pp. 31-32, text | later results extend to other topological spaces | in part: `topology_isSubcomplete_of_isCompact`, `theorem_2_4_3_compact_general`; the rest is a remark without a precise statement |

## Section 2.4 Induced set ordering (pp. 32-38)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 32, definition | induced set order | `InducedLE` |
| p. 32, text | one-point sets are ordered as their elements | `claim_2_4_singleton` |
| p. 32, text | the order by existence of ordered selections is weaker | `claim_2_4_exists_ordered_selection`, `claim_2_4_selection_orders_strict` |
| p. 32, text | the order by all selections being ordered is stronger | `claim_2_4_all_selections_ordered`, `claim_2_4_selection_orders_strict` |
| Lemma 2.4.1 | antisymmetric and transitive on nonempty subsets | `lemma_2_4_1_antisymm`, `lemma_2_4_1_trans` |
| p. 33, text | both properties fail when the empty set is included | `claim_2_4_not_antisymm`, `claim_2_4_not_transitive` |
| p. 33, text | reflexive exactly on the nonempty sublattices | `claim_2_4_reflexive_iff`, `inducedLE_self_iff` |
| Theorem 2.4.1 | the nonempty sublattices are partially ordered, and are the largest such collection | `theorem_2_4_1`, `nonemptySublattices`, `inducedPartialOrder` |
| p. 33, definition | increasing (decreasing) correspondence | `IncreasingCorrOn`, `DecreasingCorrOn`, `claim_2_4_increasing_iff_monotone`, `induced_decreasing_iff` |
| p. 33, definition | increasing optimal solutions | not formalised here: optimisation problems start in Section 2.8 |
| Theorem 2.4.2 | intersections of increasing correspondences | `theorem_2_4_2`, `theorem_2_4_2_inter` |
| p. 34, text | `[x, ∞)` and `(-∞, x]` are increasing in `x` | `claim_2_4_Ici_increasing`, `claim_2_4_Iic_increasing` |
| Example 2.4.1 (a), (b), (c) | intersections of a sublattice with closed intervals | `example_2_4_1_a`, `example_2_4_1_b`, `example_2_4_1_c` |
| Example 2.4.2 | direct products of increasing correspondences | `example_2_4_2` |
| p. 35, definition | selection, increasing selection | `IsSelectionOn` with `MonotoneOn` |
| Lemma 2.4.2 | suprema and infima are ordered | `lemma_2_4_2_sup`, `lemma_2_4_2_inf` |
| Theorem 2.4.3 | greatest and least elements are increasing selections; finite values; compact values in `R^n` | `theorem_2_4_3_greatest`, `theorem_2_4_3_least`, `theorem_2_4_3_finite`, `theorem_2_4_3_compact`; also `theorem_2_4_3_subcomplete`, `theorem_2_4_3_compact_general` |
| Theorem 2.4.4 | an increasing selection from any selection, for a finite lattice or finitely many parameters | `theorem_2_4_4_sup`, `theorem_2_4_4_inf` |
| p. 36, text | for a chain of parameters: increasing iff the values are the sections of a sublattice | `claim_2_4_increasing_iff_sections` |
| Theorem 2.4.5 (a), (b) | sections of a sublattice; graph of an increasing correspondence | `theorem_2_4_5_a`, `theorem_2_4_5_b` |
| Example 2.4.3 | part (b) fails when the parameters are not a chain | `example_2_4_3`, `example243Set` |
| Lemma 2.4.3 | the union of the values is a sublattice | `lemma_2_4_3` |
| Theorem 2.4.6 | `S_t = X' ∩ [x'_t, x''_t]` with `X'` the union of the values | `theorem_2_4_6` |
| p. 38, definition | weak induced set order | `WeakInducedLE`, `claim_2_4_weak_iff` |
| p. 38, text | the induced set order is stronger than the weak one | `claim_2_4_induced_weak`, `claim_2_4_weak_not_induced` |
| p. 38, text | the weak order is reflexive and transitive but not antisymmetric | `claim_2_4_weak_refl`, `claim_2_4_weak_trans`, `claim_2_4_weak_not_antisymm` |
| Theorem 2.4.7 | the induced set order from the weak order on intervals | `theorem_2_4_7`, `theorem_2_4_7_iff` |

## Section 2.5 Fixed points (pp. 38-42)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 38-39, definition | fixed points of a function and of a correspondence | `claim_2_5_fixed_point_singleton` |
| p. 39, text (Davis 1955) | if every increasing function from a lattice into itself has a fixed point, the lattice is complete | `claim_2_5_davis`, `claim_2_5_davis_iff` |
| p. 39, text | fixed points and equilibria of noncooperative games | not formalised here: Chapter 4 |
| Theorem 2.5.1 (a) | greatest and least fixed points with their formulas (Zhou 1994) | `theorem_2_5_1_a`, `theorem_2_5_1_a_greatest_on`, `theorem_2_5_1_a_least_on` |
| Theorem 2.5.1 (b) | the fixed points are a nonempty complete lattice (Zhou 1994) | `theorem_2_5_1_b`, `theorem_2_5_1_b_on` |
| p. 40, text | the intersection of a subcomplete sublattice and a closed interval is subcomplete | `claim_2_5_inter_Ici`, `claim_2_5_inter_Iic`, `claim_2_5_inter_Icc` |
| Corollary 2.5.1 (a), (b) | Tarski's theorem | `corollary_2_5_1_a`, `corollary_2_5_1_b`, `corollary_2_5_1_a_on`, `corollary_2_5_1_b_on` |
| Example 2.5.1 | the fixed points need not be a sublattice | `example_2_5_1`, `example251Fun` |
| Theorem 2.5.2 (a), (b), (c) | greatest and least fixed points increase, or strictly increase, with a parameter | `theorem_2_5_2`, `theorem_2_5_2_a_on`, `theorem_2_5_2_b_greatest_on`, `theorem_2_5_2_b_least_on`, `theorem_2_5_2_c_on` |
| Corollary 2.5.2 (a), (b), (c) | the same for functions (Milgrom and Roberts 1994) | `corollary_2_5_2`, `corollary_2_5_2_on` |
