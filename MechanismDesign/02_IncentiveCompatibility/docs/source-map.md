# Source map: Incentive compatibility (Chapter 5)

Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015), Chapter 5 (pp. 95-112). Lean names are relative to `Borgers.IncentiveCompatibility`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 5.2, Setup (pp. 95-96)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 95 | Introduction | Not formalised: no mathematical statement |
| p. 96 | Utility `u(a, θ) - t`; the alternatives may be lotteries with expected utility | `claim_5_2_random_outcomes`, `lotteryUtility` |
| p. 96 | The revelation principle holds | `claim_5_2_revelation_principle`, `claim_5_2_revelation_principle_iff` |
| D 5.1, p. 96 | Direct mechanism `(q, t)` | the arguments `q : Θ → A`, `t : Θ → ℝ` of `IsIncentiveCompatible` |
| p. 96 | Deterministic payments are without loss of generality under risk neutrality | `claim_5_2_deterministic_payments`; payment and alternative jointly random: `claim_5_2_random_outcomes` |
| D 5.2, p. 96 | Incentive compatibility | `IsIncentiveCompatible` |

## Section 5.3, Weak monotonicity (pp. 96-99)

| Source | Claim | Lean |
| --- | --- | --- |
| D 5.3, p. 96 | Implementable decision rule | `Implementable` |
| note 1, p. 96 | The literature uses the word differently | Not formalised: terminology |
| D 5.4, p. 97 | Weakly monotone decision rule | `WeaklyMonotone` |
| (5.1), p. 97 | First type does not report the second | `equation_5_1` |
| (5.2), p. 97 | Second type does not report the first (misprinted) | `equation_5_2` |
| P 5.1, (5.3), p. 97 | An implementable rule is weakly monotone | `proposition_5_1` |
| Fig. 5.1, p. 98 | The utility table and the rule of the counterexample | `figureUtility`, `middleRule`, `claim_5_3_middle_alternative` |
| p. 98 | The rule is weakly monotone | `claim_5_3_example_weaklyMonotone`, `figure_weaklyMonotone_iff` |
| p. 98 | One transfer can be set to zero; transfers are associated with alternatives | `claim_5_3_normalisation`, `IsIncentiveCompatible.transfer_eq`, `implementable_iff_prices` |
| (5.4)-(5.6), p. 98 | The six constraints and the three equations | `claim_5_3_example_constraints`, `claim_5_3_transfer_equations` |
| p. 98 | No transfers make the rule incentive-compatible | `claim_5_3_example_not_implementable` |
| pp. 98-99 | Weak monotonicity gives transfers for each pair of types; the order of quantifiers | `claim_5_3_pairwise_transfers` |
| not in the book | Invariance of implementability under restriction, additive terms, nonnegative combinations | `Implementable.comp`, `isIncentiveCompatible_add_type`, `isIncentiveCompatible_add_alternative`, `implementable_add_iff`, `Implementable.sum`, `IsIncentiveCompatible.add_const`, `implementable_const` |

## Section 5.4, Cyclical monotonicity (pp. 99-102)

| Source | Claim | Lean |
| --- | --- | --- |
| (5.7), p. 99 | Weak monotonicity rewritten | `weaklyMonotone_iff_sum` |
| D 5.5, p. 99 | Cyclical monotonicity | `CyclicallyMonotone`, `pathSum`, `cyclicallyMonotone_iff_pathSum` |
| p. 99 | Weak monotonicity is the case of sequences of length three | `claim_5_4_length_three`, `CyclicallyMonotone.weaklyMonotone` |
| P 5.2, p. 100 | Rochet: implementable if and only if cyclically monotone | `proposition_5_2` |
| (5.8), p. 100 | The sum `3` in the counterexample | `equation_5_8`, `claim_5_4_example_not_cyclicallyMonotone` |
| (5.9)-(5.11), p. 100 | Necessity | `pathSum_le_indirect`, `proposition_5_2_necessity` |
| (5.12), p. 101 | The function `V` | `pathValues`, `rochetValue` |
| p. 101 | `V` vanishes at the fixed type | `claim_5_4_value_zero` |
| (5.13)-(5.15), p. 101 | The sums are bounded above, `V` is well defined | `append_mem_pathValues`, `equation_5_15`, `claim_5_4_value_finite` |
| (5.16), p. 102 | The transfers | `rochetTransfer`, `equation_5_16` |
| (5.17), p. 102 | The inequality for `V`, incentive compatibility | `equation_5_17`, `proposition_5_2_sufficiency` |
| not in the book | `V` is the smallest indirect utility which vanishes at the fixed type | `rochetValue_le`, `le_neg_rochetValue` |
| not in the book | Cycles without repetitions suffice; permutation form; finite sets of types suffice | `cyclicallyMonotone_iff_injective`, `cyclicallyMonotone_iff_perm`, `implementable_iff_finite_subsets` |

## Section 5.5, Lotteries as outcomes (pp. 102-103)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 102 | Lotteries over finitely many outcomes, types as vectors of Bernoulli utilities | `Lottery`, `lotteryUtility`, `linearUtility` |
| (5.18), p. 102 | Incentive compatibility as a maximum over reports | `equation_5_18` |
| p. 103 | The utility of truthful reports is convex, as a maximum of affine functions | `claim_5_5_utility_convex`, `reportEnvelope_convexOn`, `reportEnvelope_eq` |
| p. 103 | Subgradient of a convex function | `IsSubgradientOn` |
| (5.19), p. 103 | The rule is a subgradient of the utility | `equation_5_19`, `reportEnvelope_subgradient` |
| P 5.3, p. 103 | Implementable if and only if a subgradient of a convex function | `proposition_5_3`, `proposition_5_3_transfer`, `proposition_5_3_instance` |
| P 5.3, more general | Type space not convex: convex function on the convex hull, or on the whole space for bounded rules | `proposition_5_3_convexHull`, `proposition_5_3_univ`, `proposition_5_3_lotteries_univ`; bounded values are needed: `proposition_5_3_univ_needs_bounded` |
| p. 103 | Rockafellar's Theorem 24.8: cyclically monotone if and only if a subgradient of a convex function | `claim_5_5_rockafellar` (rules on a convex type space; Rockafellar's version for set-valued maps is not formalised) |

## Section 5.6, One-dimensional type spaces (pp. 103-108)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 103-104 | On one-dimensional type spaces weak monotonicity, cyclical monotonicity and implementability coincide | `claim_5_6_equivalences` |
| p. 104 | For real types they mean that the allocation is increasing in the type | `claim_5_6_linear_monotone`, `claim_5_6_linear_implementable` |
| p. 104, note 2 | Complete and transitive order `R`, strict part `P`, indifference `I` | `IsCompleteTransitive`, `StrictPart`, `IndiffPart` |
| D 5.6, p. 104 | Higher type relative to `R` | `HigherType`, `HigherType.trans` |
| p. 104 | The order of types is often incomplete | `claim_5_6_order_incomplete` |
| p. 104 | A higher type has larger marginal values (single crossing) | `claim_5_6_single_crossing`, `claim_5_6_single_crossing_necessity`, `claim_5_6_single_crossing_instance` |
| D 5.7, p. 105 | Rule monotone with respect to `R` | `MonotoneWrt` |
| P 5.4, (5.20), p. 105 | Weakly monotone implies monotone with respect to every `R` | `proposition_5_4` |
| p. 105 | The converse fails in general | `claim_5_6_converse_fails` |
| D 5.8, p. 105 | One-dimensional type space | `OneDimensional`; the words "or both": `claim_5_6_or_both` |
| pp. 105-106 | Embedding in the real line by one marginal utility | `claim_5_6_embedding`, `claim_5_6_marginal_utility_order`, `claim_5_6_all_marginal_utilities`; a strictly ordered pair is needed: `oneDimensional_of_no_strict_pair` |
| P 5.5, (5.21)-(5.22), p. 106 | One-dimensional: weakly monotone if and only if monotone | `proposition_5_5`, `HigherType.diff_le` |
| p. 106 | The case of infinitely many alternatives | `proposition_5_6_general` |
| D 5.9, (5.23), p. 106 | Bounded type space | `BoundedTypeSpace`, `boundedTypeSpace_of_abs_le` |
| P 5.6, p. 107 | A monotone rule is implementable | `proposition_5_6`; without finiteness and boundedness: `proposition_5_6_general`; concrete cases: `proposition_5_6_instance`, `claim_5_6_unbounded_example` |
| p. 107 | The range of the rule as an increasing list, indifferent alternatives identified; the sets (5.24) | `IsLadder`, `exists_ladder` |
| p. 107 | The case `n = 1` | `claim_5_6_single_rung` |
| (5.25), p. 107 | The types on the rungs are ordered | `equation_5_25` |
| (5.26), p. 107 | The steps `τ`, the infimum is well defined | `ladderStep`, `ladderStep_wellDefined` |
| (5.27), p. 107 | Values of the steps to the other types | `equation_5_27_a`, `equation_5_27_b` |
| (5.28), p. 107 | The transfers | `ladderTransfer` |
| (5.29), p. 108 | Truthful reports are optimal | `equation_5_29`, `proposition_5_6_transfer`, `proposition_5_6_scheme` |
| p. 108 | The models of Chapters 2-4 are one-dimensional, monotonicity is necessary and sufficient | `claim_5_6_linear_oneDimensional`, `claim_5_6_linear_implementable`, `claim_5_6_probability_model`, `claim_5_6_seller_model`, `problem_5_e`, `problem_5_e_implementable` |
| p. 108 | One-dimensional models are frequent in applied work | Not formalised: verbal remark |

## Section 5.10, Remarks on the literature (p. 111)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 111 | Sources of the results on cyclical monotonicity and lotteries | Not formalised: bibliographical |

## Section 5.11, Problems (p. 112)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem (a) | The modified counterexample is cyclically monotone if and only if `x ≤ -2` | `problem_5_a`, `figure_transfers`, `problem_5_a_weakly_not_cyclically` |
| Problem (b) | The function `V` for these values, for every fixed type | `problem_5_b`, `problem_5_b_transfers` |
| Problem (c) | The extremum in the definition of `V` is attained if the set of alternatives is finite | False: `problem_5_c_printed_false`, `problem_5_c_counterexample_value`, `problem_5_c_payment_infimum`; corrected: `problem_5_c_finite_types`, `problem_5_c_finite_alternatives`, `problem_5_c_finite_alternatives_instance` |
| Problem (d) | Two goods with linear utility: one-dimensional for no values of the bounds | `problem_5_d`, `problem_5_d_iff` |
| Problem (e) | The type space of Section 2.3 is one-dimensional | `problem_5_e`, `problem_5_e_implementable` |
| pp. 95-112 | Computational-complexity or algorithm-correctness claims | None in these pages |

## Section 5.7: Rich type spaces (pp. 108-109)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 5.10, p. 108 | A utility function represents a possibly incomplete order | `Represents` |
| Definition 5.10, p. 108 | Rich type space, as printed | `IsRichFor`, `IsRich` |
| Definition 5.10, p. 108 | Rich type space, corrected: the utilities of the types are exactly the functions representing the order | `IsRichDomain`, `IsRichDomain.isRich`; instance `richInstance_isRichDomain` |
| p. 108, text | On rich type spaces weak monotonicity is sufficient for implementability and thus equivalent to cyclical monotonicity | `claim_5_7_equivalence` |
| p. 109, text | Richness is more restrictive if comparisons are dropped from the order | `claim_5_7_fewer_comparisons`, `claim_5_7_fewer_comparisons_strict` |
| Proposition 5.7, p. 109 | Weak monotonicity suffices on rich type spaces: false as printed | `proposition_5_7_printed_false`; `richCounter_isRich`, `richCounter_weaklyMonotone`, `richCounter_not_implementable` |
| Proposition 5.7, p. 109 | Corrected statement, for finite or infinite sets of alternatives | `proposition_5_7`; the construction `rich_blocking_utility`; instance `richInstance_implementable` |
| Proposition 5.7, variants | Unrestricted domain; types uniformly dense up to constants; strict representation; normalised utilities | `proposition_5_7_unrestricted`, `proposition_5_7_dense`, `proposition_5_7_strict`, `proposition_5_7_normalized` |
| p. 109, text | The result does not apply to lotteries over outcomes | `claim_5_7_lotteries`, `claim_5_7_lotteries_not_richDomain` |
| p. 108, text | Bikhchandani et al. (2006) have other sufficient conditions | Not formalised: the conditions are not stated in the book |

## Section 5.8: Revenue equivalence (pp. 109-110)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 109, text, and note 3 | With finitely many types transfers need not be unique up to a constant | `claim_5_8_finite_types` |
| p. 109, text | Convexity of the type space alone is not enough | `claim_5_8_convex_types_not_enough` |
| p. 109, text | Expected utility of lotteries is linear in the Bernoulli utilities, hence convex | `claim_5_8_lotteries_convex`; revenue equivalence for this case `claim_5_8_lotteries` |
| Proposition 5.8, p. 109 | Revenue equivalence: false as printed | `proposition_5_8_printed_false`; `revenueJumpUtility_convexOn`, `revenueJump_incentiveCompatible` |
| Proposition 5.8, p. 109 | Corrected statement: utility convex and continuous in the type | `proposition_5_8`; instance `revenue_instance` |
| Proposition 5.8, variants | Continuity along segments only; no continuity if segments can be prolonged or the type space is open | `proposition_5_8_segment`, `proposition_5_8_prolong`, `proposition_5_8_isOpen` |
| p. 109, text | Version of the envelope theorem | `claim_5_8_envelope`, `revenue_segment_integral`; one-dimensional tools `revenue_integral_of_subgradient`, `revenue_envelope_continuousOn`, `revenue_rightDeriv_subgradient` |
| p. 110, text | The transfers implementing a rule are one function and its parallel translations | `claim_5_8_parallel_translations` |

## Section 5.9: Individual rationality (pp. 110-111)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 5.11, p. 110 | Individual rationality with an outside option | `IsIndividuallyRational` |
| Proposition 5.9, pp. 110-111 | Individual rationality holds if and only if it holds for the lowest type | `proposition_5_9`; `participation_lowest_of_oneDimensional`; instance `participation_instance` |
| Displays (5.30)-(5.33), p. 111 | Steps of the proof | Inside `proposition_5_9` |
| p. 110, text | Special cases of earlier chapters: the buyer of a good, the seller in bilateral trade | `claim_5_9_buyer`, `claim_5_9_seller` |
| Proposition 5.9, remark | The outside option has to be the worst alternative | `claim_5_9_worst_needed` |

## Section 5.10 and notes to Chapter 5 (p. 111)

| Source | Claim | Lean |
| --- | --- | --- |
| Section 5.10 | Origin of the results (Rochet, Rockafellar, Bikhchandani et al., Krishna and Maenner) | Not formalised: attributions only |
| Notes 1, 2 | Terminology: weakly monotone, order | Not formalised: terminology only |
| Note 3 | Revenue equivalence can fail with finitely many types | `claim_5_8_finite_types` |
