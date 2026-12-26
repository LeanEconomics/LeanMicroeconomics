# Source map: Topics in demand, violations of rationality, production (Chapters 4-6)

Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016), Chapters 4-6 (pp. 57-94). Lean names are relative to `CE.DemandProduction`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 4.1 Discrete goods: supermodular and submodular rationalizations (pp. 57-59)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 57 | supermodular and submodular functions | not redefined: `SupermodularOn`, `SubmodularOn` of the Topkis project `02_SupermodularFunctions` |
| Figure 4.1, pp. 57-58 | meaning of super- and submodularity through increments | `claim_4_1_increments` |
| p. 57 | concavity is not defined for discrete goods; complements and substitutes | not formalised: verbal |
| p. 58 | discrete dataset | `DiscreteDataset` |
| p. 58 | strong revealed preference pair, SARP | `DiscreteDataset.Revealed`, `DiscreteDataset.StrictlyRevealed`, `DiscreteDataset.SARP`, `DiscreteDataset.revealed_isOrderPair` |
| p. 58 | strong rationalization by a preference and by a utility | `DiscreteDataset.StronglyRationalizes`, `DiscreteDataset.UtilityStronglyRationalizes` |
| p. 58 | Theorem 3.9 (with Remark 3.10) is valid for discrete data | `DiscreteDataset.claim_4_1_theorem_3_9`, `DiscreteDataset.SARP.acyclic_with_order` |
| Theorem 4.1, pp. 58-59 | equivalence of (I)-(IV), `X` finite or infinite | `theorem_4_1`, `theorem_4_1_lattice`, `theorem_4_1_instance` |
| p. 59 | the integer-valued utility `g` | `DiscreteDataset.SARP.exists_level` |
| p. 59 | `2 ^ g` is supermodular | `claim_4_1_supermodular_transform` |
| pp. 59, 69 | Rader's transformation is submodular | `raderUtility`, `raderUtility_eq`, `claim_4_3_rader_submodular` |

## 4.2.1 Homotheticity (pp. 60-63)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 60 | cone, homothetic preference, homothetic utility | `IsCone`, `HomotheticPref`, `HomotheticUtility`, `homotheticUtility_of_homogeneous` |
| Figure 4.2, p. 60 | data that satisfy GARP without a homothetic rationalization; the projected data violate WARP | `figure_4_2`, `figure_4_2_projected`, `claim_4_2_figure` |
| p. 60 | supporting hyperplanes of upper contour sets at `θ x` | `claim_4_2_supporting` |
| p. 61 | the necessary condition for two observations | `claim_4_2_two_observations` |
| p. 61 | normalization of prices | `normalizedDataset`, `claim_4_2_normalization` |
| p. 61 | HARP | `HARP`, `GeneralHARP`, `generalHARP_iff_harp` |
| p. 61 | HARP is stronger than GARP | `claim_4_2_harp_garp`, `claim_4_2_figure` |
| p. 61 | homothetic revealed preference pair and its meaning | `HomotheticRevealed`, `HomotheticStrictlyRevealed`, `homotheticRevealed_isOrderPair`, `claim_4_2_homotheticRevealed` |
| Theorem 4.2, pp. 61-62 | equivalence of (I)-(V) (Varian) | `theorem_4_2`, `theorem_4_2_utility`, `theorem_4_2_instance` |
| p. 62, proof | chain of comparisons along a sequence | `homotheticRevealed_acyclic`, `generalHARP_of_acyclic` |
| p. 62, proof | the numbers `U` as infima over sequences | `exists_potential_of_cycles`, `GeneralHARP.exists_numbers` |
| p. 63, proof | the utility function | `claim_4_2_utility`, `exists_homothetic_utility` |
| Remark 4.3, p. 63 | zero bundles and arbitrary incomes | `remark_4_3` (corrected), `remark_4_3_printed_false`, `remark_4_3_axiom_printed_false` |

## 4.2.2 Separability (pp. 63-65)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 63 | the role of separability in applied work | not formalised: verbal |
| p. 64 | separable preference, separable utility | `productSpace`, `SeparableInFirst`, `UtilitySeparableInFirst`, `claim_4_2_separable_iff`, `utilitySeparableInFirst_instance` |
| p. 64 | the consumer's problem has a subproblem for the goods in `X₁` | `claim_4_2_subproblem` |
| (4.1), (4.2), p. 64 | the inequalities | `SeparableNumbers` |
| Theorem 4.4, p. 64 | equivalence of (I)-(III) (Varian), corrected | `theorem_4_4`, `SeparableRationalizes`, `secondData`, `macroData`, `theorem_4_4_instance` |
| Theorem 4.4, p. 64 | false as printed | `theorem_4_4_printed_false` |
| Theorem 4.4 (III), p. 64 | a utility as in (III) is concave | `SeparableRationalizes.concave` |
| Theorem 4.4 (III), p. 64 | (III) with only `u` concave, and no concavity of the aggregator, implies (I) | `CE.CitedResults.theorem_4_4_concave_utility` in `../11_CitedResults`; `separableSecond_subutility` (the subutility can be taken concave) |
| p. 64 | concavity does not come for free, in contrast with Afriat's theorem | `claim_4_3_quah` |
| p. 64 | additively separable preference and rationalization | `additiveUtility`, `AdditivelySeparable`, `AdditivelyRationalizes`, `claim_4_2_additive_preference` |
| Proposition 4.5, p. 65 | one observation: additive separability iff cyclic monotonicity | `proposition_4_5`, `cyclicallyMonotone_of_additive` |
| p. 65 | general utility maximization is not testable with one observation | `claim_4_2_one_observation` |
| p. 65 | additive separability is testable with one observation | `claim_4_2_additive_testable` |

## 4.2.3 Quasilinear utility (pp. 65-66)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 65 | maximization of `u x + y` on a budget and of `u x - p · x` | `claim_4_2_quasilinear_budget` |
| p. 65 | quasilinear rationalizable | `QuasilinearRationalizes`, `QuasilinearRationalizable` |
| Theorem 4.6, p. 65 | equivalence of (I)-(IV) | `theorem_4_6`, `observedPrices`, `observedPrices_cyclicallyMonotone_iff`, `theorem_4_6_instance` |
| p. 66, proof | the utility as an infimum over sequences | `quasilinearSum`, `theorem_4_6_potential`, `theorem_4_6_potential_printed_false` |
| Remark 4.7, p. 66 | positive income and numeraire consumption | `remark_4_7`, `quasilinearRationalizes_of_constrained`, `remark_4_7_needs_positive` |
| p. 66 | the first-order condition `∇u(x) = p` | `claim_4_2_quasilinear_gradient` |
| p. 66 | comparison with Afriat's theorem: the multiplier is one | `observedPrices_eq` with `claim_3_1_cyclicallyMonotone_iff` of `03_RationalDemand` |

## 4.3 Chapter references, for Sections 4.1 to 4.2.3 (pp. 69-70)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 69 | Rader's construction yields a submodular utility (Shirai) | `claim_4_3_rader_submodular` |
| p. 69 | equivalence of (III) and (I) in Section 4.2.1 (Afriat, Diewert) | `theorem_4_2` |
| p. 69 | Knoblauch's method for predicting responses to price changes under homotheticity | not formalised: no precise statement |
| pp. 69-70 | data with a separable but without a concave separable rationalization (Quah) | `claim_4_3_quah`: a new example; excludes a concave aggregator with a concave subutility |
| p. 70 | testing separability requires verifying that the data satisfy some finite set of configurations (Quah) | not formalised: the configurations are not stated |
| p. 70 | computational-complexity claim: "testing for separability in Varian's concave setting is computationally hard" (Cherchye, Demuynck, Hjertstrand and De Rock) | not formalised: complexity |
| p. 70 | computational approach to the inequalities in Theorem 4.4 (same authors) | not formalised: no algorithm is specified |
| p. 70 | computational-complexity claim: the nonconcave case is also computationally hard, even with 9 goods (Echenique) | not formalised: complexity |
| p. 70 | Browning's test with a single observation | `proposition_4_5` |
| p. 70 | time separability with multiple observations (Echenique, Imai and Saito) | not formalised: no statement given |
| p. 70 | quasilinear utility (Brown and Calsamiglia) | `theorem_4_6` |

## 4.2.4 Gross complements and substitutes (pp. 66-69)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 66 | gross complements; at all incomes and at income one | `GrossComplements`, `claim_4_2_4_complements_income` |
| pp. 66-67 | rational demand function, by a locally nonsatiated and by a monotonic preference: the two definitions agree | `GeneratesDemand`, `RationalDemand`, `GeneratesIncomeDemand`, `claim_4_2_4_rational_iff` |
| p. 67 | gross substitutes; at all incomes and at income one | `GrossSubstitutes`, `claim_4_2_4_substitutes_income` |
| p. 67 | a rational demand function is homogeneous | `claim_4_2_4_homogeneous` |
| p. 67 | the normalisation `m = 1` loses no generality | `claim_4_2_4_normalization` |
| Supplement to p. 67 | with two goods the weak axiom characterises rational demand functions | `gross_rational_iff_weakAxiom`, `sarp_of_strictWarp_two_goods` |
| Figure 4.3(a)-(b), p. 67 | first necessary condition: the maximum of two demands is affordable in every larger budget | `claim_4_2_4_larger_budget`, `figure_4_3_a`, `claim_4_2_4_figure_4_3_a` |
| Figure 4.3(c)-(d), p. 67 | second necessary condition: no opposite changes in demand | `claim_4_2_4_no_opposite_changes`, `figure_4_3_c`, `claim_4_2_4_figure_4_3_c` |
| p. 67 | the second condition strengthens WARP | `claim_4_2_4_strengthens_warp` |
| Theorem 4.8, p. 68 | gross complements: necessity and sufficiency of the two conditions (Chambers, Echenique and Shmaya; no proof in the book) | `theorem_4_8`, `theorem_4_8_necessity`, `theorem_4_8_sufficiency`, `theorem_4_8_instance` |
| Supplement to 4.8 | compatible observations extend to one more price and to all prices | `GrossCompat`, `gross_extend`, `gross_exists_demand` |
| p. 68 | data that satisfy the axioms of revealed preference extend to a rational demand function | `claim_4_2_4_extension` |
| Figure 4.4, pp. 68-69 | the demand at the dotted prices lies on two segments | `claim_4_2_4_segments` |
| Figure 4.4, pp. 68-69 | data with WARP and no demand function with gross substitutes | `figure_4_4`, `claim_4_2_4_figure_4_4` |
| Theorem 4.9, p. 69 | gross substitutes: necessity and sufficiency, with a smooth demand function (no proof in the book) | `theorem_4_9`, `theorem_4_9_necessity`, `theorem_4_9_sufficiency`, `theorem_4_9_instance` |
| p. 69 | smoothness comes for free | `claim_4_2_4_smooth_free`, `gross_smooth_share` |
| Supplement to 4.9 | gross substitutes and the budget identity imply rationality | `gross_substitutes_rational`, `gross_substitutes_iff_share` |

## 5 Introduction (pp. 71-72)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 71, 74 | nested budgets cannot violate GARP, as printed (false) | `claim_5_2_nested_printed_false` |
| pp. 71, 74, Figure 5.3(a) | nested budgets whose budget lines do not meet; nested budgets and strictly positive bundles | `StrictlyInside`, `claim_5_2_nested`, `claim_5_2_nested_instance`, `claim_5_2_nested_interior` |
| pp. 72, 74 | variation in incomes only, with common relative prices | `claim_5_2_common_prices` |
| pp. 71-72 | matching of individuals, cross-sectional data | verbal |

## 5.1 Measures of the severity of a violation of GARP (pp. 72-74)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 72 | the relations `R_e`, `P_e`; without deflation the condition is GARP | `DeflatedRevealed`, `DeflatedStrict`, `DeflatedGARP`, `deflatedGARP_one` |
| p. 72 | the pair is acyclic for small `e` | `claim_5_1_1_small` |
| p. 72 | Afriat's efficiency index | `efficientFactors`, `afriatIndex`, `afriatIndex_mem`, `afriatIndex_pos` |
| Supplement to p. 72 | the factors with acyclic relations form an interval | `claim_5_1_1_interval`, `DeflatedGARP.anti` |
| Supplement to p. 72 | GARP gives index one; the converse is false and the supremum need not be attained | `claim_5_1_1_garp_one`, `claim_5_1_1_eq_one_iff`, `claim_5_1_1_one_not_garp` |
| Supplement to p. 72 | the index for two observations | `costRatio`, `claim_5_1_1_two` |
| Figure 5.1, p. 72 | the more severe violation has the smaller index | `claim_5_1_1_figure_5_1` |
| p. 73 | the relations `R_θ`, `P_θ`; the set `Θ` is not empty | `claim_5_1_2_theta_nonempty` |
| p. 73 | Varian's efficiency index | `deflationDistance`, `efficientDistances`, `varianIndex`, `claim_5_1_2_well_defined` |
| Supplement to p. 73 | comparison of the two indices | `claim_5_1_2_garp_zero`, `claim_5_1_2_compare`, `claim_5_1_2_zero_iff`, `claim_5_1_2_two` |
| Figure 5.2, p. 73 | the two violations have the same AEI (and VEI) | `figure_5_2_x`, `figure_5_2_z`, `claim_5_1_3_figure_5_2_indices` |
| p. 73 | every violation of GARP involves a cycle; the index breaks it at the weakest link | `IsViolation`, `claim_5_1_3_violation_iff`, `claim_5_1_3_weakest_link` |
| (5.1), p. 74 | the money pump index; it is strictly between 0 and 1 and averages the links | `pumpedMoney`, `moneyPumpIndex`, `claim_5_1_3_bounds`, `claim_5_1_3_average` |
| Figure 5.2, p. 74 | the violation with `z` has the higher index | `claim_5_1_3_figure_5_2` |
| p. 74 | the money pump: trading along a violation yields money | `claim_5_1_3_money_pump`, `claim_5_1_3_two` |
| p. 74 | both trades yield a positive amount for all data that violate WARP, as printed (false) | `claim_5_1_3_two_printed_false` |
| Supplement to (5.1) | a positive value for an arbitrary sequence is not a violation | `claim_5_1_3_positive_not_violation` |
| p. 74 | the index as the basis of a statistical test | not formalised: no precise statement |

## 5.2 Power of testing GARP (pp. 74-77)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 75 | Bronars' index | `budgetLine`, `budgetUniform`, `violatingChoices`, `bronarsIndex`, `power_violating_iff`, `claim_5_2_1_le_one` |
| pp. 74-75 | the index of nested budgets is zero | `claim_5_2_1_nested_zero`, `claim_5_2_1_nested_two_goods` |
| Supplement to p. 75 | the index of two crossing budgets is positive, computed exactly | `claim_5_2_1_crossing` |
| p. 75 | choice through budget shares; uniform distribution over the budget line (two goods) | `claim_5_2_1_shares`, `claim_5_2_1_uniform_shares` |
| p. 75 | the second method gives budget shares | `claim_5_2_1_second_method` |
| p. 75 | algorithm claim: "The index is implemented using Monte Carlo simulation" | not formalised: no precise statement |
| p. 75 | the bootstrap measure of Andreoni, Gillen and Miller | not formalised: verbal description |
| p. 76 | Engel curves with normal demand | `IsEngelCurve`, `isEngelCurve_ray` |
| p. 76 | continuity is implied by normality | `claim_5_2_2_continuous` |
| p. 76 | the income equation has exactly one solution | `claim_5_2_2_income_equation` |
| pp. 76-77 | the adjusted sequence, before and after the distinguished element; it exists and is unique | `IsAdjustment`, `claim_5_2_2_adjustment_unique`, `IsAdjustment.distinguished` |
| pp. 76-77 | the adjusted sequence is a chain of revealed preference | `claim_5_2_2_chain` |
| Figure 5.3, pp. 74-76 | nested data without a violation; the adjusted choices violate WARP | `nestedData`, `claim_5_2_2_figure_5_3` |
| Proposition 5.1, p. 77 | a violation remains after the adjustment, last element distinguished | `proposition_5_1` |
| Supplement to 5.1 | the same for every distinguished element | `proposition_5_1_any`, `engel_income_before`, `engel_income_after` |
| p. 77 | the construction never eliminates a violation of GARP | `adjustedData`, `claim_5_2_2_never_eliminates` |

## 5.3-5.4 Empirical studies and references (pp. 77-82)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 77-80 | overview of empirical studies | not formalised: empirical |
| p. 81 | the smallest number of observations to delete (Houtman and Maks) | `deleteObservations`, `houtmanMaks`, `claim_5_4_houtman_maks`, `claim_5_4_houtman_maks_zero`, `claim_5_4_houtman_maks_figure_5_2` |
| p. 81 | complexity claim: the variant of the money pump index of Smeulders, Cherchye, De Rock and Spieksma (2013) "is computationally easy" | out of scope (complexity) |
| pp. 80-82 | other references | not formalised: bibliographical |

## 6.1 Cost minimization (pp. 83-87)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 83 | input-output datasets, production functions | `InputOutputData`, `InputOutputData.toDataset` |
| pp. 83-84 | cost rationalization | `InputOutputData.CostRationalizes` |
| Theorem 6.1, p. 84 | equivalence of (I)-(IV) | `InputOutputData.theorem_6_1`, `InputOutputData.CostAxiom` |
| p. 84, proof of 6.1 | (I) implies (II), any number of observations | `InputOutputData.CostRationalizes.costAxiom` |
| p. 84, proof of 6.1 | (II) implies (III): Afriat numbers ordered like the outputs, equal for equal outputs | `cost_numbers`, `InputOutputData.CostAxiom.exists_numbers` |
| pp. 84-85, proof of 6.1 | (III) implies (IV): the utility function and the increasing transformation | `InputOutputData.afriatUtility_cost`, `exists_strictMono_extension` |
| p. 84 | (II) guarantees that the revealed preference pair is acyclic | `InputOutputData.claim_6_1_garp` |
| p. 84 | (III) says more than in Afriat's theorem | `InputOutputData.claim_6_1_garp_not_sufficient` |
| p. 85 | the one-input example: rationalizable by `max {x, 2x - 1}`, by no concave function | `oneInputData`, `claim_6_1_one_input_example` |
| Theorem 6.2, p. 85 | concave production functions, (I)-(III) | `InputOutputData.theorem_6_2`, `InputOutputData.ConcaveCostAxiom` |
| p. 85, proof of 6.2 | (I) implies (II) | `InputOutputData.CostRationalizes.concave_bound` |
| (6.1), p. 86 | the multipliers | `cost_multiplier`, `InputOutputData.ConcaveCostAxiom.exists_multipliers` |
| Supplement to 6.2 | the test is not a test of pairs of observations | `claim_6_1_concave_not_pairs` |
| Theorem 6.3, p. 86 | nonnegative concave production functions, (I)-(III) | `InputOutputData.theorem_6_3`, `InputOutputData.NonnegCostAxiom`, `theorem_6_3_instance` |
| p. 87, proof of 6.3 | the additional inequalities | `InputOutputData.NonnegCostAxiom.exists_multipliers` |
| Supplement to 6.3 | (II) contains nonnegativity of output | `InputOutputData.NonnegCostAxiom.output` |

## 6.2 Profit maximization (pp. 87-90)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 87 | production datasets, rationalization, comprehensive sets (Mathlib's `IsLowerSet`) | `ProductionData`, `ProductionData.Rationalizes`, `ProductionData.Rationalizable` |
| Theorem 6.4, p. 87 | equivalence of (I)-(III), any number of observations | `ProductionData.theorem_6_4`, `ProductionData.rationalizable_iff` |
| p. 88, footnote 1 | the convex and comprehensive hull is the smallest such set | `comprehensiveHull`, `claim_6_2_hull_least` |
| p. 88 | the easy set-theoretic argument; the hull is closed | `claim_6_2_hull_mem_iff`, `claim_6_2_hull_closed` |
| p. 88, proof of 6.4 | the hull rationalizes the data | `ProductionData.claim_6_2_hull_rationalizes`, `ProductionData.claim_6_2_lower_rationalizes` |
| Corollary 6.5, p. 88 | production sets containing `0`, any number of observations | `ProductionData.corollary_6_5` |
| p. 88, proof of 6.5 | the hull of the data and the origin | `ProductionData.corollary_6_5_hull`, `ProductionData.corollary_6_5_hull_printed_false` |
| p. 88 | weak axiom of production; it is a binary condition | `ProductionData.ProfitAxiom`, `ProductionData.claim_6_2_pairs` |
| p. 88 | WARP is too weak for demand | Chapter 3: `CE.RationalDemand.claim_3_1_warp_not_sufficient` |
| pp. 88-89 | lower and upper production sets | `ProductionData.lowerProduction`, `ProductionData.upperProduction`, `ProductionData.upperProduction_spec` |
| Figures 6.1 and 6.2, p. 89 | a rationalizable dataset with different lower and upper sets | `ProductionData.figure_6_2`, `ProductionData.parabola` |
| Theorem 6.6, p. 89 | the rationalizing sets lie between the two bounds, any number of observations | `ProductionData.theorem_6_6`, `ProductionData.rationalizes_iff`, `ProductionData.claim_6_2_lower_subset_upper` |
| p. 90 | constant returns to scale | `ConstantReturns` |
| p. 90 | zero profit is the only additional implication | `ProductionData.claim_6_2_constant_returns` |
| Theorem 6.7, p. 90 | equivalence of (I)-(III), any number of observations | `ProductionData.theorem_6_7`, `ProductionData.theorem_6_7_instance` |
| p. 90, proof of 6.7 | the convex and comprehensive cone generated by the data | `ProductionData.claim_6_2_cone` |
| Remark 6.8, p. 90 | infinite datasets: true for 6.4, 6.5, 6.6, 6.7, 6.9 and 6.12 | `ProductionData.theorem_6_4`, `ProductionData.corollary_6_5`, `ProductionData.theorem_6_6`, `ProductionData.theorem_6_7`, `theorem_6_9`, `PartialData.corollary_6_12` |
| Remark 6.8, p. 90 | the lower production set need not be closed | `ProductionData.remark_6_8_lower_not_closed` |
| Remark 6.8, p. 90 | Theorem 6.10: necessity survives, sufficiency fails for countable data | `PartialData.BalancedOn`, `PartialData.remark_6_8_theorem_6_10_necessary`, `PartialData.remark_6_8_theorem_6_10_printed_false` |
| Remark 6.8, p. 90 | Corollary 6.11: true for countable, false for uncountable data | `PartialData.remark_6_8_corollary_6_11_countable`, `PartialData.remark_6_8_corollary_6_11_printed_false` |

## 6.2.0.1 Nonlinear pricing (pp. 90-91)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 90 | profit functions, rationalization | `NonlinearData`, `NonlinearData.Rationalizes`, `ProductionData.toNonlinear`, `ProductionData.toNonlinear_rationalizes` |
| Theorem 6.9, p. 90 | equivalence of (I)-(III), any number of observations | `theorem_6_9`, `theorem_6_9_instance` |
| p. 91 | envy-free allocations | `EnvyFree`, `claim_6_2_envyFree` |

## 6.2.1 Unobserved factors of production (pp. 91-93)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 91 | partial production datasets, rationalization | `PartialData`, `PartialData.complete`, `PartialData.Rationalizable` |
| p. 91 | there are restrictions although some choices are unobserved | `PartialData.claim_6_2_1_restrictions` |
| p. 91 | the rationalizing set can be closed, convex and comprehensive | `PartialData.claim_6_2_1_closed_convex` |
| p. 91, proof of 6.10 | the system of linear inequalities | `PartialData.rationalizable_iff_solution` |
| Theorem 6.10, p. 91 | rationalizability and balanced matrices; the diagonal is immaterial | `PartialData.theorem_6_10`, `PartialData.balance_of_solution` |
| p. 92 | conic independence; it is implied by linear independence, not conversely | `ConicallyIndependent`, `PartialData.claim_6_2_1_linearIndependent`, `PartialData.claim_6_2_1_conicallyIndependent_weaker` |
| Corollary 6.11, p. 92 | conically independent prices: no testable implications | `PartialData.corollary_6_11` |
| p. 92 | more unobserved goods make conic independence more likely | not formalised: no precise statement |
| p. 92 | modified diagonal, Birkhoff-von Neumann theorem | `PartialData.claim_6_2_1_birkhoff` (Mathlib: `exists_eq_sum_perm_of_mem_doublyStochastic`) |
| p. 92 | the profit function is convex | `claim_6_2_1_profit_convex` |
| Corollary 6.12, p. 93 | constant prices: cyclic monotonicity, any number of observations | `PartialData.corollary_6_12`, `PartialData.corollary_6_12_needs_goods` |
| Corollary 6.12, by the route of p. 92 | the condition through permutations | `PartialData.corollary_6_12_perm` |
| p. 93 | a cyclic version of Theorem 6.10 in general | not formalised: the book does not state the condition |
| p. 93 | partial data with constant returns to scale and other hypotheses | not formalised: the book does not state the results |

## 6.2.2 Measuring violations from rationalizability (p. 93)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 93 | Banker and Maindiratta: under the lower production set as many observations as possible maximize profit | `ProductionData.profitMaximizers`, `ProductionData.profitMaximizers_lower`, `ProductionData.claim_6_2_2_lower_optimal` |
| p. 93 | most and least conservative technologies, for data that need not be rationalizable | `ProductionData.claim_6_2_2_bounds` |
| p. 93, footnote 4 | the axioms of Banker, Charnes and Cooper define the lower production set | `ProductionData.claim_6_2_2_axioms` |
| p. 93 | Varian's measure is the percentage gain in profit (needs positive profit) | `ProductionData.varianMeasure`, `ProductionData.claim_6_2_2_varian`, `ProductionData.claim_6_2_2_varian_loss`, `ProductionData.claim_6_2_2_varian_zero`, `ProductionData.claim_6_2_2_varian_printed_false` |
| p. 93 | efficiency measures of Debreu and Farrell | not formalised: cited only, no definition in the book |

## 6.3 Chapter references (pp. 93-94)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 93 | Hanoch and Rothschild: weakly monotonic production functions (the book gives no statement; the characterisation is ours) | `InputOutputData.claim_6_3_weakly_monotonic`, `InputOutputData.claim_6_3_weakly_monotonic_weaker` |
| p. 94 | tests without price data, observable profits, non-monotonicity, supermodular production functions | not formalised: cited without a statement |
| p. 94 | algorithm claim: data envelopment analysis measures and tests efficiency "via linear programming and convex analytic techniques" | not formalised: no algorithm is specified |
| pp. 93-94 | other references | not formalised: bibliographical |
