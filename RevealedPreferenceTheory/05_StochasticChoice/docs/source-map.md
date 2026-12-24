# Source map: Stochastic choice (Chapter 7)

Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016), Chapter 7 (pp. 95-113). Lean names are relative to `CE.StochasticChoice`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 7.1 Stochastic rationality (pp. 95-98)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 95-96 | interpretations of random choice (population, individual randomisation) | not formalised: verbal |
| p. 95 | system of choice probabilities | `ChoiceProbabilities` |
| p. 96 | strict preferences, identified with one-to-one utilities `X → {1, …, #X}` | `StrictUtility`, `claim_7_1_strict_preferences`, `claim_7_1_strict_preferences_converse`, `claim_7_1_utilities_one_to_n` |
| p. 96 | exactly one alternative is best in a nonempty set | `existsUnique_best`, `sum_best_indicator` |
| p. 96 | distributions over strict preferences, existence | `IsPreferenceDistribution`, `uniform_isPreferenceDistribution` |
| p. 96 | rationalizable systems, both forms of the display | `Rationalizes`, `ChoiceProbabilities.Rationalizable`, `rationalizes_iff_indicator`, `inducedSystem`, `inducedSystem_rationalizes` |
| p. 96 | rationalizability is random utility | `claim_7_2_random_utility_iff` |
| p. 96 | Observation 7.1 | `observation_7_1`, `observation_7_1_budgets` |
| p. 96 | regularity | `ChoiceProbabilities.Regular` |
| p. 96 | regularity is too weak to characterise rationalizability | `claim_7_1_regular_not_rationalizable`, `regularExample` |
| pp. 96-97 | axiom of revealed stochastic preference | `RevealedStochasticPreference`, `RevealedStochasticPreference.exists_preference` |
| p. 97 | the axiom holds iff a finite system of linear inequalities has a solution | `claim_7_1_axiom_iff_linear_system`, `rationalizes_iff_linear_system` |
| p. 97 | there is an algorithm that decides the axiom in finitely many steps (algorithm claim) | not formalised as a statement on algorithms; the finite system and the finite test of Theorem 7.2 (III) are proved |
| p. 97 | Block-Marschak polynomials | `blockMarschak`, `blockMarschak_eq_sum_powerset` |
| p. 97 | `K_{x,{y}} = P_{X \ {y}}(x) - P_X(x)`, and it is nonnegative for rationalizable systems | `claim_7_1_blockMarschak_singleton`, `claim_7_1_blockMarschak_singleton_nonneg` |
| p. 97 | Theorem 7.2 | `theorem_7_2`, `theorem_7_2_I_II`, `theorem_7_2_I_III` |
| p. 98 | the sets `M_{x,C}` and upper contour sets | `rankedAfter`, `mem_rankedAfter_iff`, `best_compl_iff` |
| p. 98 | Proposition 7.3 | `proposition_7_3` |
| p. 98 | equation (7.1) | `equation_7_1`, `sum_best_eq_sum_rankedAfter` |
| p. 98 | Möbius inversion, inclusion-exclusion | `moebius_sum`, `moebius_insert`, `sum_blockMarschak` |

## 7.1.1 Proof of Theorem 7.2 (pp. 98-103)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 98 | Lemma 7.4 (I) | `lemma_7_4_I` |
| p. 98 | Lemma 7.4 (II), false for `A = ∅` and `A = X` | `lemma_7_4_II`, `lemma_7_4_II_printed_false`, `lemma_7_4_II_empty`, `lemma_7_4_II_univ` |
| p. 99 | step 1: d-sequences and cylinders | `cylinder`, `dSequences`, `mem_dSequences`, `mem_cylinder_cons` |
| pp. 99-100 | step 2: the function on cylinders, (7.2), (7.3), (7.4) | `equation_7_2`, `equation_7_3`, `equation_7_4`, `falmagneStep`, `falmagneDistribution` |
| p. 100 | equations (7.5), (7.6), (7.7) | `equation_7_5_to_7_7`, `sum_upperEvent_eq_sum_rankedAfter` |
| pp. 100-101 | steps 2a and 2b, `ν = ν*` on cylinders | `sum_cylinder_pathDistribution`, `pathDistribution_flow`, `falmagneDistribution_flow` |
| p. 101 | step 3: complete d-sequences give single preferences; `ν` is a distribution | `cylinder_eq_singleton`, `pathDistribution_isPreferenceDistribution` |
| p. 101 | (III) implies (I) | `theorem_7_2_III_I` |
| p. 101 | footnote 2 | `footnote_2`, `footnote_2_binomial` |
| p. 101 | (I) implies (II) | `revealedStochasticPreference_of_rationalizable` |
| pp. 101-102 | the matrix `W`, the vector `p`, the system `p = W ν` | `choiceMatrix`, `choiceVector`, `rationalizes_iff_linear_system` |
| p. 102 | Farkas' lemma, (7.8) and (7.9) | `equation_7_8_7_9` |
| pp. 102-103 | (7.10) and the elimination of `θ` | `equation_7_10` |
| p. 102 | natural weights give a violation of the axiom | `claim_7_1_violation` |
| pp. 102-103 | weights can be taken to be nonnegative integers | `claim_7_1_natural_weights` |
| p. 103 | removal of one negative weight | `claim_7_1_remove_negative`, `sum_add_budget_constant` |
| p. 103 | Remark 7.5, arbitrary families of budgets | `remark_7_5`, `BudgetData`, `BudgetData.Rationalizable` |

## 7.2 Luce's model (pp. 103-105)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 103 | LIIA, and its form with ratios | `ChoiceProbabilities.LIIA`, `claim_7_2_liia_iff_ratio` |
| pp. 103-104 | the car and the two buses | `claim_7_2_bus`, `claim_7_2_bus_second_bus_needed`, `claim_7_2_bus_rationalizable` |
| p. 104 | `1 = P_A(y) ∑ q_{x,y} / q_{y,x}` | `claim_7_2_sum_ratio` |
| p. 104 | `q_{x,y} / q_{y,x} = u(x) / u(y)` | `claim_7_2_ratio_eq_index` |
| p. 104 | equation (7.11) | `equation_7_11` |
| p. 104 | Luce model | `LuceIndex`, `LuceModel`, `luceSystem`, `luceSystem_index`, `luce_index_pos` |
| pp. 103-104 | Luce model iff LIIA and positive probabilities; positivity is needed | `claim_7_2_luce_iff_liia`, `claim_7_2_positivity_needed` |
| p. 104 | `≽*` is a preference relation represented by `u` | `StochasticallyPreferred`, `claim_7_2_index_represents`, `claim_7_2_preference_relation` |
| p. 104 | utility intensities: higher utility, higher probability; uniqueness of the index | `claim_7_2_intensity`, `claim_7_2_index_unique` |
| p. 104 | test with `u = P_X` | `claim_7_2_test` |
| p. 104 | Theorem 7.6 | `theorem_7_6`, `theorem_7_6_distribution` |
| pp. 104-105 | random utilities without ties are equivalent to a distribution over strict preferences | `claim_7_2_random_utility`, `claim_7_2_random_utility_iff`, `claim_7_2_finite_random_utility` |
| pp. 104-105 | Halmos' example | `claim_7_2_halmos`, `halmosTable`, `halmosProb`, `sum_halmosProb` |

## 7.2.1 Proof of Theorem 7.6 (pp. 105-106)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 105 | the alternative `x_j^π` with the `j`-th highest value | `rankedAt`, `rankedAt_value` |
| p. 105 | repeated draws; probability that `x` is drawn before the rest of `A`; footnote 3 | `footnote_3`, `exists_draw_distribution` |
| p. 105 | the events `C(π)` and their probability as a sum over the numbers of the draws | `drawEvent`, `drawPrefix_step`, `hasSum_drawPrefix`, `claim_7_2_drawEvent` |
| p. 105 | the events `C(π)` form a partition (up to probability zero) | `claim_7_2_drawEvent_partition`, `claim_7_2_drawEvent_not_cover` |
| p. 106 | the multiple geometric series | `claim_7_2_series` |
| p. 106 | the product formula for `ν(π)` and the steps that lead to it | `claim_7_2_product_formula`, `claim_7_2_product_steps`, `luceDistribution` |
| p. 106 | `ν` rationalizes the system | `theorem_7_6_distribution`, `theorem_7_6_draws` |

## 7.2.2 Luce's model and the logit model (pp. 106-109)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 106 | logistic form of `q_{x,y}`; the logistic distribution function | `claim_7_2_logistic`, `claim_7_2_logistic_is_cdf` |
| p. 106 | equation (7.12) | `equation_7_12` |
| p. 106 | choice probabilities with independent shocks | `iid_probability`, `weak_choice_eq_integral`, `strict_choice_eq_integral`, `canonical_shocks` |
| p. 106 | with Gumbel shocks `q_{x,y}` is a value of the logistic distribution function | `claim_7_2_gumbel_difference` |
| p. 107 | `G(a) = exp(-exp(-a))` is a distribution function | `claim_7_2_gumbel_is_cdf`, `gumbelMeasure`, `cdf_gumbel`, `eq_gumbel_of_cdf` |
| p. 107 | Proposition 7.7, footnote 4 | `proposition_7_7`, `proposition_7_7_exists`, `gumbel_choice_probability` |
| p. 107 | `e^{-ε}` is exponentially distributed | `claim_7_2_exp_neg_gumbel` |
| p. 107 | systems generated from `v` and `G`, `X` possibly infinite | `GeneratedFrom`, `GeneratedFrom.weak`, `GeneratedFrom.integral` |
| p. 108 | translation complete distributions | `TranslationComplete`, `TranslationCompleteAE`, `TranslationCompleteAE.translationComplete` |
| p. 108 | many common distributions are translation complete | proved for the Gumbel distributions: `gumbel_translationComplete`, `gumbel_translationCompleteAE`; otherwise not formalised: no precise statement |
| p. 108 | Proposition 7.8 | `proposition_7_8`, `proposition_7_8_ae`, `proposition_7_8_iff` |
| p. 108 | the hypotheses of Proposition 7.8 can be satisfied | `proposition_7_8_instance`, `gumbel_generates` |
| p. 108 | the limit `δᵢ → 0` | `integral_cdf_pow` |
| p. 108 | `G(t)^K = G(t - log K)` | `cdf_functional_equation` |
| pp. 108-109 | solution of the functional equation, `0 < G(0) < 1` | `cdf_eq_of_functional_equation`, `cdf_zero_mem_Ioo` |

## 7.4 Chapter references on Sections 7.1 and 7.2 (pp. 112-113)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 112 | nonnegative Block-Marschak polynomials are necessary for rationalizability (Block and Marschak) | `theorem_7_2_I_III` |
| p. 113 | there are rationalizable systems that do not conform to Luce's model | `claim_7_2_halmos` |
| pp. 112-113 | attributions, experiments, surveyed models | not formalised: historical or without a precise statement |

## 7.3 Random expected utility (pp. 109-112)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 109 | lotteries over a finite set `Y` of prizes; mixtures of lotteries and of finite sets | `Lottery`, `mix`, `mixSet`, `mem_mixSet`, `mix_dot`, `compactSpace_lottery` |
| p. 109 | utility vectors `u`, `x` weakly preferred to `y` iff `u · x ≥ u · y`; scale and translation of `u` do not matter | `optSet`, `cell`, `claim_7_3_scale_translation` |
| p. 109 | `P_A` is a Borel probability measure on `X` with `P_A(A) = 1` | `choiceMeasure`, `choiceProb`, `claim_7_3_borel_measure`, `integral_choiceMeasure` |
| p. 109 | expected-utility rationalizable, as printed: countably additive `μ` on the σ-algebra generated by the sets `N(A, x)`, regular | `optSigma`, `CountablyRationalizes`, `CountablyRationalizable`, `countablyRationalizable_of_borel` |
| p. 109 | the same with a finitely additive probability on the algebra generated by the sets `N(A, x)` | `IsFinAddProb`, `optAlgebra`, `uniqueMax`, `uniqueMax_mem`, `FinAddRationalizes`, `FinAddRationalizable`, `CountablyRationalizes.finAdd` |
| p. 109 | regular: with probability one there is a unique maximizer; this follows from `P_A(x) = μ(N(A, x))` | `claim_7_3_regular_automatic`, `FinAddRationalizes.cell_eq` |
| p. 109 | concrete rationalizable systems | `ofProb`, `ofProb_rationalizes`, `claim_7_3_uniform_instance`, `lexRule_rationalizes` |
| p. 109 | monotonic systems; a rationalizable system is monotonic | `ChoiceProbabilities.Regular`, `FinAddRationalizes.monotone` |
| p. 109 | linear systems | `LinearRule` |
| p. 109, footnote 5 | expected-utility preferences satisfy independence | `claim_7_3_independence` |
| p. 110 | convex hull, extreme points, extreme systems | `hull`, `ExtremeRule`, `ExtremeRule.eq_zero`, `extreme_iff_cell_nonempty` |
| p. 110 | mixture continuous systems: weak continuity on `[0, 1]` | `MixtureContinuous`, `claim_7_3_mixtureContinuous_iff` |
| p. 110 | on the open interval `(0, 1)` continuity follows from the other axioms | `claim_7_3_open_interval_automatic` |
| Theorem 7.9, p. 110 | rationalizable iff monotone, linear, extreme and mixture continuous (finitely additive probability) | `theorem_7_9`, `theorem_7_9_sufficiency`, `rationalizingProb`, `FinAddRationalizes.monotone`, `FinAddRationalizes.linear`, `FinAddRationalizes.extreme`, `FinAddRationalizes.mixtureContinuous` |
| Theorem 7.9, p. 110 | as printed, with a countably additive probability: necessity true, sufficiency false | `theorem_7_9_countable_necessity`, `theorem_7_9_printed_false`, `lexThree`, `lexThree_axioms`, `lexThree_not_countably` |
| Theorem 7.9, p. 110 | mixture continuity on the open interval only: false | `theorem_7_9_open_interval_false`, `coinRule`, `coinRule_not_rationalizable` |
| Supplement to 7.9 | the finitely additive probability is unique on the algebra | `theorem_7_9_unique` |
| Supplement to 7.9 | countably additive probabilities: replace mixture continuity by continuity in the choice set | `SetContinuous`, `SetContinuous.mixtureContinuous`, `theorem_7_9_countably_additive`, `claim_7_3_lex_not_setContinuous`, `claim_7_3_setContinuous_instance` |
| Supplement to 7.9 | one prize | `claim_7_3_one_prize` |
| p. 110 | the set `N(A, x)`; `P_A(x) = μ(N(A, x))` | `normalCone`, `optSet_eq_normalCone`, `FinAddRationalizes` |
| p. 110 | with `n + 1` prizes the simplex lies in an `n`-dimensional hyperplane | `zeroSum`, `claim_7_3_hyperplane_dimension` |
| p. 110 | linearity extends `P` to all finite subsets of the hyperplane (details omitted in the book) | `claim_7_3_extension` |
| p. 110 | linearity in `ℝⁿ` recast as `P_A(x) = P_{A+{y}}(x + y)` (incomplete as printed) | `LinearVec`, `TranslationInvariant`, `ScaleInvariant`, `claim_7_3_linear_iff`, `claim_7_3_linear_recast_printed_false` |
| p. 110 | `N(A, x)` is a convex cone, contains `0`, and is polyhedral | `claim_7_3_convex_cone`, `IsPolyhedralCone`, `claim_7_3_polyhedral` |
| p. 110, Figure 7.1 | every pointed cone is some `N(A, x)` (needs polyhedral) | `claim_7_3_cone_representation`, `claim_7_3_pointed_cone_printed_false`, `claim_7_3_closed_cone_printed_false` |
| p. 110 | `N(A, x) = N(A - {x}, 0)` | `claim_7_3_translate` |
| pp. 110-111 | `pos(A) = N(K, 0)` for `K = N(A, 0)`; `λA' ⊆ conv(A)` for some `λ > 0` | `posHull`, `claim_7_3_pos_eq`, `claim_7_3_scale_into_hull` |
| pp. 110-111 | `μ` is well defined: `N(A, x) = N(A', x')` implies `P_A(x) = P_{A'}(x')` (uses extremeness) | `claim_7_3_wellDefined`, `prob_le_of_optSet_subset`, `claim_7_3_wellDefined_needs_extreme` |
| p. 111, footnote 7 | cones with disjoint interiors have an intersection of probability zero | `claim_7_3_intersection_null` |
| pp. 111-112, Figure 7.2 | `μ` is additive on the cones | `claim_7_3_additive`, `sum_mix_half` |
| p. 112 | `P_{A_λ}(y_λ) = P_{A'}(y)` for `A_λ = (1 - 2λ)A + λA' + λA''` | `claim_7_3_sketch_vertex` |
| p. 112 | `N(∑ βᵢ Dᵢ, ∑ βᵢ yᵢ)` is independent of the weights `βᵢ > 0` | `weightedSum`, `claim_7_3_weighted_eq_inter`, `claim_7_3_weights_invariant` |
| p. 112 | extension of `μ` from the cones to a probability | `exists_decides`, `mass`, `mass_eq_mass`, `theorem_7_9_sufficiency` |

## 7.4 Chapter references (pp. 112-113), items on Section 7.3

| Source | Claim | Lean |
| --- | --- | --- |
| p. 113 | Theorem 7.9 is due to Gul and Pesendorfer (2006) | not formalised: bibliographical |
| p. 113 | Machina (1985): choice probabilities from maximizing a convex preference over lotteries on the choice set | not formalised: a suggestion without a precise statement |
