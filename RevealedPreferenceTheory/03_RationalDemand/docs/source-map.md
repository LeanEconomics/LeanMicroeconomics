# Source map: Rational demand (Chapter 3)

Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016), Chapter 3 (pp. 34-56). Lean names are relative to `CE.RationalDemand`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 3.1 Weak rationalization (pp. 34-42)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 34 | consumption space | `IsConsumptionSpace`, `isConsumptionSpace_nonneg` |
| p. 34 | demand correspondence | `demand` |
| p. 35 | demand function | `IsDemandFunction`, `isDemandFunction_one_good` |
| p. 35 | consumption dataset | `Dataset` |
| p. 35 | with unspent, unobserved income every dataset is rationalizable | `Dataset.withMoney`, `isConsumptionSpace_withMoney`, `claim_3_1_unspent_income` |
| p. 35 | income equals expenditure is implied by local nonsatiation | `claim_3_1_income_exhausted`, `exists_affordable_better` |
| p. 35 | weak rationalization, and its form through the demand correspondence | `Dataset.WeaklyRationalizes`, `Dataset.claim_3_1_rationalizes_iff_demand` |
| p. 35 | weak rationalization by a utility | `Dataset.UtilityRationalizes`, `Dataset.claim_3_1_utilityRationalizes_iff` |
| p. 35 | without restrictions every dataset is weakly rationalizable | `Dataset.claim_3_1_indifference` |
| Figure 3.1, pp. 35-36 | the data violate WARP, force indifference, and refute monotonic preferences | `figure_3_1`, `figure_3_1_strict`, `claim_3_1_figure` |
| pp. 35-36 | WARP, for observations and for bundles | `Dataset.WARP`, `Dataset.claim_3_1_warp_iff`, `Dataset.warp_iff_matrixWARP` |
| p. 36 | revealed preference pair; it is an order pair | `Dataset.Revealed`, `Dataset.StrictlyRevealed`, `Dataset.revealed_isOrderPair` |
| p. 36 | the strict relation is in general not the strict part, and the relations are incomplete | `claim_3_1_not_strictPart` |
| p. 36 | the dataset as a choice function of Chapter 2 | `Dataset.budget`, `Dataset.toChoice`, `Dataset.claim_3_1_weaklyRationalizes_iff` |
| p. 36 | the revealed preference pairs coincide | `Dataset.claim_3_1_revealed_iff`, `Dataset.claim_3_1_strictlyRevealed_iff`, `Dataset.claim_3_1_strictlyRevealed_iff_strong` |
| p. 36 | WARP is equivalent to the axiom of Chapter 2 (true for the pair of §2.3, false for the axiom of p. 19) | `Dataset.claim_3_1_warp_iff_section_2_3`, `Dataset.claim_3_1_warp_of_weakAxiom`, `Dataset.claim_3_1_weakAxiom_printed_false` |
| p. 36 | WARP is necessary for rationalization by a monotonic preference, not sufficient | `claim_3_1_warp_necessary`, `claim_3_1_warp_not_sufficient` |
| p. 37 | GARP; it implies WARP and asymmetry of the strict relation | `Dataset.GARP`, `Dataset.GARP.warp`, `Dataset.claim_3_1_strict_asymm` |
| p. 37 | GARP through the indirect revealed preference relation | `Dataset.claim_3_1_garp_iff_transGen` |
| p. 37 | GARP through sequences of data points | `Dataset.claim_3_1_garp_iff_seq`, `matrixGARP_iff_seq` |
| Theorem 3.1, p. 37 | monotonic weak rationalization iff GARP | `theorem_3_1`, `theorem_3_1_needs_goods` |
| p. 37 | the conditions of Theorem 2.19: comprehensive budgets, form of the strict relation | `Dataset.claim_3_1_comprehensive`, `Dataset.claim_3_1_strictlyRevealed_iff`, `Dataset.claim_3_1_strictlyRevealed_iff_strong`, `exists_monotonic_extension_iff` |
| Remark 3.2, p. 37 | monotonic, strictly monotonic and locally nonsatiated rationalizations are observationally equivalent | `remark_3_2`, `remark_3_2_strictlyMonotonic`, `Dataset.garp_of_locallyNonsatiated` |
| Remark 3.3, pp. 37-38 | the printed data on the integer bundles; Theorem 3.1 fails there | `integerBundles`, `not_isConsumptionSpace_integerBundles`, `remark_3_3_data`, `remark_3_3` |
| Remark 3.3, p. 37 | the modification of Theorem 3.1 for any set of bundles | `strictlyMonotonic_rationalizable_iff` |
| Theorem 3.4, p. 38 | with two goods GARP iff WARP | `theorem_3_4`, `garp_of_warp_two_goods`, `two_goods_collinear`, `MatrixCycle.chord` |
| Remark 3.5, p. 39 | with three or more goods, for every `k` data with a cycle of length `k` and none shorter | `remark_3_5`, `longCycleData`, `longCycleData_cycle`, `longCycleData_no_short` |
| p. 39 | the construction by a regular polygon and separating prices | replaced by explicit bundles on a parabola and explicit prices: `parabolaBundle`, `parabolaPrice`, `parabola_compare` |
| Afriat's Theorem, p. 40 | equivalence of (I)-(IV) | `afriat_theorem`, `afriatNumbers_excess_iff`, `afriat_theorem_needs_goods` |
| Remark 3.6, p. 40 | the smaller system of inequalities | `remark_3_6`, `remark_3_6_solutions_differ`, `afriatNumbers_iff_reduced` |
| p. 40 | the first-order condition with a Lagrange multiplier | `claim_3_1_first_order` |
| p. 40 | the Afriat inequalities from the first-order condition and concavity | `claim_3_1_first_order_afriat`, `claim_3_1_first_order_instance` |
| p. 41 | Afriat's utility function | `minUtility`, `afriatUtility`, `afriatUtility_spec` |
| Figure 3.3, p. 41 | data satisfying WARP and the utility function | `figure_3_3`, `claim_3_1_figure_3_3` |
| p. 41 | `lam k * p k` is a supergradient of the utility | `afriatUtility_spec` |
| p. 41 | stringing together Afriat inequalities along a cycle | `claim_3_1_string_inequalities` |
| p. 41 | the correspondence `ρ` is cyclically monotone; GARP as ordinal cyclic monotonicity | `multiplierCorr`, `claim_3_1_cyclicallyMonotone_iff`, `claim_3_1_garp_iff_cyclicallyMonotone` |
| p. 41 | a rationalizing utility by Theorem 1.9 and Corollary 1.10 | `claim_3_1_utility_of_cyclicallyMonotone` |
| Remark 3.7, p. 42 | monotonicity of `ρ` for some `lam > 0` is not equivalent to WARP: printed data | `remark_3_7`, `remark_3_7_warp`, `no_monotone_multipliers` |
| Remark 3.7, p. 42 | prices can be chosen strictly positive | `remark_3_7_positive` |

## 3.1.1 Proof of Afriat's Theorem (pp. 42-44)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 42 | the values `U` can be made positive by adding a constant | `exists_afriatNumbers_of_ineq` |
| pp. 42-43 | the matrix `B`; its rows give the Afriat inequalities | `afriatRow`, `multRow`, `afriat_rows_iff` |
| (3.1), (3.2), p. 43 | no solution iff there are weights | `AfriatMultipliers`, `multipliers_iff_rows`, `afriat_alternative` |
| (3.3), p. 43 | a positive weight is followed by another one along the revealed preference relation | `AfriatMultipliers.start`, `AfriatMultipliers.step` |
| p. 44 | subtracting a cycle of equalities | `AfriatMultipliers.cancel` |
| pp. 43-44 | the choice of weights with the minimum number of zeros (should be maximum) | `zeroCount`, `claim_3_1_1_maximum_zeros`, `claim_3_1_1_minimum_zeros_printed_false`, `AfriatMultipliers.exists_max` |
| pp. 43-44 | the weights yield a violation of GARP; (II) implies (III) | `AfriatMultipliers.not_matrixGARP`, `not_matrixGARP_iff_multipliers`, `MatrixGARP.exists_afriatNumbers_by_duality` |
| p. 44 | (III) implies (IV) | `afriatUtility_spec`, `minUtility_eq`, `minUtility_le_of_affordable` |

## 3.1.2 Constructive proof of Afriat's Theorem (pp. 44-45)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 45, footnote 4 | the ordered partition exists and is easily constructed | `IsRanking`, `exists_ranking`, `isRanking_instance` |
| p. 45 | the two aspects of the partition | `IsRanking.aspects` |
| (3.4)-(3.6), p. 45 | every choice allowed by the recursion solves the inequalities | `afriat_recursion_solves` |
| (3.4)-(3.5), p. 45 | algorithm correctness: the recursion, run through at most `K` levels, produces a solution | `stepValue`, `afriatStep`, `afriatRun`, `afriat_algorithm` |
| pp. 44-45 | (II) iff (III) for a general matrix over an ordered field | `MatrixGARP`, `AfriatNumbers`, `matrixGARP_iff_afriatNumbers`, `matrixGARP_of_reduced`, `afriatNumbers_instance` |
| p. 45, footnote 3 | algorithm claim: "linear programming methods, applied to the linear system in the proof in 3.1.1, can also be used to construct a solution" | not formalised: no algorithm is specified; the linear system is `afriat_rows_iff` |

## 3.1.3 General budget sets (pp. 46-47)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 46 | datasets with general budget sets, revealed preference, GARP, WARP | `GeneralDataset`, `GeneralDataset.budget`, `GeneralDataset.Revealed`, `GeneralDataset.StrictlyRevealed`, `GeneralDataset.GARP`, `GeneralDataset.WARP` |
| Supplement to p. 46 | the strict relation depends only on the budget sets | `GeneralDataset.claim_3_1_3_strict_iff` |
| p. 46 | the earlier datasets are a special case | `Dataset.toGeneral`, `claim_3_1_3_linear` |
| p. 46 | the points `(0,3)`, `(2,2)`, `(3,0)`: no hull of a pair contains the third | `pairHull`, `pairHull_iff`, `claim_3_1_3_third_point` |
| p. 46 | WARP and GARP are not equivalent for `n = 2` | `hullData`, `claim_3_1_3_warp_not_garp`, `claim_3_1_3_three_points` |
| Theorem 3.8, p. 46 | equivalence of (I)-(IV) (Forges-Minelli) | `theorem_3_8`, `GeneralDataset.garp_of_locallyNonsatiated`, `GeneralDataset.garp_iff_matrixGARP` |
| Theorem 3.8, p. 46 | concave functions `g k` | `theorem_3_8_concave` |
| p. 47 | the proof by the Theorem of the Alternative | `afriat_alternative`, `AfriatMultipliers.not_matrixGARP` with `a k l = g k (x l)` |
| p. 47 | the utility function | `GeneralDataset.claim_3_1_3_utility` |

## 3.2 Strong rationalization (pp. 47-50)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 47 | strong rationalization, by a preference and by a utility | `Dataset.StronglyRationalizes`, `Dataset.StronglyRationalizable`, `Dataset.UtilityStronglyRationalizes`, `Dataset.UtilityStronglyRationalizes.preference` |
| p. 47 | consistent with §2.1 when choice is single-valued | `strongChoice`, `claim_3_2_consistent_with_2_1` |
| p. 47 | strong rationalization extends the data to a demand function | `claim_3_2_demand_singleton` |
| p. 47 | equal prices, different bundles of the same cost: weakly but not strongly rationalizable | `claim_3_2_weak_not_strong` |
| p. 48 | strong revealed preference pair; it is an order pair | `Dataset.StrongStrict`, `Dataset.strong_isOrderPair` |
| p. 48 | SARP; it implies GARP | `Dataset.SARP`, `Dataset.SARP.garp` |
| Theorem 3.9, p. 48 | strongly rationalizable iff SARP | `theorem_3_9` |
| Remark 3.10, p. 48 | the rationalization can be strictly monotonic | `remark_3_10` |
| Lemma 3.11, p. 48 | adding the vector order keeps the pair acyclic (proof omitted in the book) | `lemma_3_11` |
| p. 48 | strict (quasi)concavity makes demand single-valued | `claim_3_2_strictQuasiconcave_single`, `claim_3_2_strictQuasiconcave_strong`, `strong_strictQuasiconcaveOn` |
| Theorem 3.12, p. 48 | equivalence of (I)-(IV) (Matzkin-Richter) | `theorem_3_12`, `theorem_3_12_whole_space` |
| p. 49 | the strict Afriat inequalities have a solution | `strong_afriat_numbers`, `strong_matrix_iff` |
| p. 49 | the utility as a minimum of strictly concave functions | `strong_utility_of_numbers`, `strongPert` |
| footnote 5, p. 49 | the example of the function `h` | `claim_3_2_footnote_5` |

## 3.2.1 Smooth utility (p. 50)

| Source | Claim | Lean |
| --- | --- | --- |
| Figure 3.4(a), p. 50 | a rationalizing utility needs a kink | `smoothKinkData`, `claim_3_2_1_kink` |
| Theorem 3.13, p. 50 | smooth rationalization, as printed (false) | `theorem_3_13_printed_false`, `theorem_3_13_printed_false_boundary` |
| Theorem 3.13, p. 50 | corrected: equal bundles have proportional prices (Chiappori-Rochet) | `theorem_3_13`, `theorem_3_13_sufficiency`, `theorem_3_13_necessity` |
| Theorem 3.13, p. 50 | with the printed condition: incomes equal to one; the "if" part in general | `theorem_3_13_normalized`, `theorem_3_13_if` |
| p. 50 | data that satisfy the hypotheses of Theorems 3.12 and 3.13 | `smooth_instance` |

## 3.2.2 General budget sets (pp. 50-51)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 50 | data with general budget sets, (I)-(III) | `StrongBudgetData` |
| Figure 3.4(b), pp. 50-51 | a quantity discount satisfies (I)-(III) | `claim_3_2_2_quantity_discount` |
| p. 51 | budgets given by functions `g k`: convex as printed (false), concave (true) | `claim_3_2_2_convex_printed_false`, `claim_3_2_2_budget_functions` |
| p. 51 | the comparison with §3.1.3 | verbal |
| p. 51 | revealed preference pair and SARP | `StrongBudgetData.Revealed`, `StrongBudgetData.StrongStrict`, `StrongBudgetData.SARP` |
| Theorem 3.14, p. 51 | as printed, for convex and bounded `X` (false) | `theorem_3_14_printed_false` |
| Theorem 3.14, p. 51 | for a product of intervals (Matzkin; the book has no proof) | `theorem_3_14`, `theorem_3_14_bounded`, `theorem_3_14_sufficiency`, `strong_budget_function` |
| Theorem 3.14, p. 51 | data that satisfy the hypotheses | `strong_budget_instance` |

## 3.2.3 Partially observed prices and consumption (pp. 51-53)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 51 | partially observed prices; completion; the data of `K_x` | `PartialPriceData`, `PartialPriceData.complete`, `PartialPriceData.slice` |
| Theorem 3.15, p. 51 | as printed, for strictly positive vectors only (false) | `theorem_3_15_printed_false` |
| Theorem 3.15, p. 51 | for all nonnegative vectors (Varian) | `theorem_3_15`, `partial_slice_garp`, `partial_prices_exist` |
| p. 52 | no conditions when the bundles of goods without prices are distinct | `claim_3_2_3_distinct` |
| p. 52 | partially observed consumption; completion | `PartialConsumptionData`, `PartialConsumptionData.complete` |
| Theorem 3.16, p. 52 | no empirical content with an unobserved good (Varian) | `theorem_3_16` |
| p. 53 | proof: the expenditure order of the constructed data | `claim_3_2_3_nested` |
| p. 53 | the results break down when wealth is observed | `claim_3_2_3_wealth_prices`, `claim_3_2_3_wealth_consumption` |
| p. 53 | the empirical content with observed wealth | not formalised: stated as an open question in the book |
| p. 53 | separability in empirical work | verbal; separability is treated in §4.2.2 |

## 3.3 Revealed preference graphs (pp. 53-54)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 53 | revealed preference graph | `Dataset.GraphWeak`, `Dataset.GraphStrict` |
| Theorem 3.17, p. 53 | every order pair with reflexive and irreflexive members is a graph; converse | `theorem_3_17`, `claim_3_3_graph_orderPair` |
| p. 54 | which order pairs are graphs for a fixed `X` | not formalised: stated as an open question in the book |
| Theorem 3.18, p. 54 | as printed, for any `X` (false) | `theorem_3_18_printed_false` |
| Theorem 3.18, p. 54 | for the nonnegative orthant, and for any `X` with an interior point | `theorem_3_18`, `theorem_3_18_interior` |
| p. 54 | proof of (I): the unit sphere; other sets with unique maximisers | `claim_3_3_sphere`, `claim_3_3_unique_maximizers` |
| p. 54 | proof of (II): the set `∏ xᵢ ≥ 1`; other sets | `claim_3_3_product`, `claim_3_3_unique_minimizers` |
| p. 54 | pairwise non-collinear prices exist | `graph_noncollinear_prices` |

## 3.4 Chapter references (pp. 54-56)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 55 | Samuelson's axiom, that the strong pair is quasi-acyclic; it is equivalent to SARP | `claim_3_4_samuelson` |
| p. 55 | Gale: a continuous, almost everywhere differentiable demand function with WARP and without GARP | the function is not given; an example of our own is `CE.CitedResults.claim_3_4_gale` in `../11_CitedResults` |
| p. 55 | Kamiya: three goods, no cycles of length two or three, not rationalizable | `claim_3_4_kamiya` (other data than Kamiya's, which are not given) |
| p. 55 | Shafer: for three goods cycles of all lengths must be excluded | `claim_3_4_all_lengths` for finite data; for demand functions `CE.CitedResults.claim_3_4_shafer` in `../11_CitedResults` |
| p. 56 | Reny: for infinite data GARP iff a quasiconcave rationalization | `claim_3_4_reny`, `strong_reny_sufficiency` |
| p. 56 | the version of Afriat's Theorem for finite data that follows | `claim_3_4_reny` |
| p. 56 | an infinite dataset with GARP and without a concave rationalization | `claim_3_4_infinite_not_concave` |
| p. 56 | Sondermann: upper semicontinuous representation | not formalised: the condition is not stated |
| p. 56 | John: multipliers that make the data monotone, nontransitive preferences | not formalised: the conditions are not stated |
| p. 56 | Yatchew: finite unions of polyhedra | not formalised: the conditions are not stated |
| p. 56 | Forges-Minelli: quasiconvex differentiable `g k`, a concave rationalization if there is one; false as printed | `claim_3_4_concave_printed_false` |
| p. 56 | the same, corrected: a concave utility rationalizes the data iff it rationalizes the linearized data | `claim_3_4_linearized`, `claim_3_4_concave_iff_linearized` |
| p. 56 | Cherchye, Demuynck and De Rock: quasiconcave rationalization on general budgets | not formalised: the characterization is not stated |
| pp. 54-56 | other historical remarks, attributions, stochastic choice | verbal |
