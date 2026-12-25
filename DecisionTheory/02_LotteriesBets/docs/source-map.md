# Source map: Lotteries and bets (Chapters 9 and 10)

Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008), Chapters 9 and 10 (pp. 112-133). Lean names are relative to `Gilboa.LotteriesBets`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 9.1 Background (pp. 112-114)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 112 | St. Petersburg game: the first Head at trial `n` has probability `1/2ⁿ` and pays `2ⁿ` | `petersburgProb`, `petersburgPrize`, `petersburg_total` |
| p. 112 | the expected prize is infinite | `claim_9_1_expected_prize_infinite` |
| p. 112 | with logarithmic utility the expected utility is finite | `claim_9_1_expected_log_finite`, `claim_9_1_log_certainty_equivalent` |
| footnote 63, p. 112 | every unbounded utility has a similar paradox | `footnote_63`; for bounded utilities there is none: `footnote_63_bounded` |
| p. 113 | maxmin theorem; maxmin strategies and Nash equilibrium of zero-sum games | not formalised here: background. See Proposition 22.2 in `GameTheory/01_StrategicGames` |
| pp. 112-114 | history, meaning of "paradox", risk and uncertainty | not formalised: verbal |

## 9.2 The theorem (pp. 114-118)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 114 | the set `L` of lotteries with finite support | `BookLottery`, `lotteryEquiv`, `lotteryEquiv_apply`; type `SimpleLottery` of the Kreps project |
| p. 115 | the sum of the probabilities is well defined | `claim_9_2_sum_well_defined`, `lottery_finsum` |
| p. 115 | mixing is computed outcome by outcome | `claim_9_2_mixing` |
| p. 115 | V1, V2, V3 | `VNMAxioms`, `Independence`; `Rational` and `ArchimedeanMix` of the Kreps project; `vnmAxioms_iff_mixtureAxioms`, `vnmAxioms_instance` |
| footnote 65, p. 115 | one direction of V3 is enough (true for one direction only) | `ForwardIndependence`, `BackwardIndependence`, `backward_iff_strictIndependence`, `footnote_65_backward_suffices`, `CertaintyPref`, `footnote_65_forward_printed_false` |
| p. 116 and footnotes 66, 67 | no finite set of observations violates V2 | `footnote_66_refusals`, `footnote_66_acceptances` |
| p. 116 | V2 demands the risk of death when its probability is small enough | `claim_9_2_high_enough_weight` |
| p. 116 | a preference that never takes the risk violates V2 | `NeverRiskDeath`, `claim_9_2_death_example` |
| pp. 116-117 | Raiffa's counter-argument, framing | not formalised: verbal |
| pp. 117-118 | four choice situations, dynamic consistency, reduction of compound lotteries | not formalised: verbal; see `EmpiricalCritiques` and `CompoundExamples` in the Kreps project |
| Theorem 3, p. 118 | V1-V3 if and only if expected utility | `theorem_3`, `expectedUtility_eq_finsum` |
| Theorem 3, p. 118 | uniqueness up to a positive affine transformation | `theorem_3_unique` |

## 9.3 Proofs (p. 119)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 119 | necessity of the axioms | `theorem_3_necessity` |
| (15), p. 119 | monotonicity along a segment between strictly ranked lotteries | `fact_15`, `segment_above_base`, `segment_strict_mono` |
| (16), p. 119 | mixtures of indifferent lotteries are indifferent to them | `fact_16`, `segment_substitution` |
| footnote 68, p. 119 | (15) needs independence twice (and no continuity) | `segment_strictIndependence`, `segment_independence_left`, `segment_mix_both` |

## 9.3.1 The algebraic approach (pp. 119-121)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 119 | if the best and the worst outcome are indifferent, all lotteries are | `claim_9_3_1_indifferent_extremes` |
| p. 120 | the two sets of weights are open and disjoint | `BetterWeights`, `WorseWeights`, `claim_9_3_1_better_open`, `claim_9_3_1_worse_open`, `claim_9_3_1_disjoint` |
| p. 120 | the two sets are non-empty (false at the anchors) | `claim_9_3_1_sets_nonempty`, `claim_9_3_1_sets_nonempty_printed_false` |
| pp. 119-120 | a unique `α_x` with `x ∼ α_x x* + (1-α_x) x_*` | `claim_9_3_1_calibration` |
| p. 120 | a lottery is a mixture of one outcome and a lottery on the others | `claim_9_3_1_split` |
| p. 120 | the sequence of replacements and its supports | `Replaced`, `claim_9_3_1_replacement`, `claim_9_3_1_substitution`, `algebraic_iConvexComb_mix`, `algebraic_lottery_induction` |
| p. 120 | the final lottery `Pₙ` and the utility `u(x) = α_x` | `claim_9_3_1_elimination`, `claim_9_3_1_best_worst` |
| p. 120 | representation for lotteries between two outcomes | `PrefInterval`, `RepOn`, `claim_9_3_1_interval`, `PullPref`, `restrict_map_mix`, `restrict_map_pure`, `restrict_expectedUtility_map`, `restrict_vnmAxioms`, `restrict_support_map`, `restrict_exists_map`, `repOn_iff` |
| pp. 120-121 | utilities on nested intervals agree up to a positive affine transformation | `claim_9_3_1_nested_agree`, `repOn_mono`, `repOn_unique`, `repOn_affine`, `repOn_normalised`, `repOn_agree` |
| p. 121 | repeating the exercise gives `u` on all of `X` | `theorem_3_algebraic`, `claim_9_3_patching`, `algebraic_finite_interval` |

## 9.3.2 A geometric approach (pp. 121-122)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 121 | lotteries on three outcomes are the points of the Marschak-Machina triangle | `Triangle`, `triPoint`, `geometric_total`, `claim_9_3_2_triangle`, `claim_9_3_2_corners`, `geometric_point_mix` |
| p. 121 | one point equivalent to `(0, 0)` on each segment from `(1, 0)` to `(0, c)` | `SidePoint`, `claim_9_3_2_unique_point`, `geometric_weight_interior` |
| p. 121 | these points form a continuous curve, which is a straight segment | `claim_9_3_2_curve` |
| footnote 69, p. 121 | linear indifference curves that are not parallel are consistent with transitivity | `FanIndex`, `FanPref`, `geometric_fan_level`, `footnote_69` |
| p. 122 | parallel translation keeps indifference; the two midpoints are identical | `claim_9_3_2_parallel`, `claim_9_3_2_midpoints_identical`, `differences_rank` |
| p. 122 | all indifference curves are linear and parallel, also near the boundary | `claim_9_3_2_slide`, `claim_9_3_2_curves_parallel` |
| p. 122 | one linear function describes them; expected utility with `u(x₂) = 0` | `claim_9_3_2_linear_function`, `claim_9_3_2_expected_utility` |
| p. 122 | the argument for finite `X`, and patching the finite subsets | `claim_9_3_2_parallel` (any `X`), `claim_9_3_1_replacement`, `claim_9_3_patching` |

## 9.3.3 A separation argument (pp. 122-124)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 122-123 | the sets `A` and `B` | `DiffA`, `DiffB`, `DiffAll`, `claim_9_3_3_disjoint`, `claim_9_3_3_cover` |
| p. 123 | `R ≽ S` iff `R - S ∈ A`; `S ≻ R` iff `R - S ∈ B` | `claim_9_3_3_mem_A`, `claim_9_3_3_mem_B`, `separation_rank` |
| p. 123 | `A` and `B` are convex | `claim_9_3_3_mixed_difference`, `claim_9_3_3_convex_A`, `claim_9_3_3_convex_B` |
| p. 123 | `A` is closed and `B` is open (relative to the differences of lotteries) | `claim_9_3_3_A_closed`, `claim_9_3_3_B_open`, `claim_9_3_3_B_not_open_in_space` |
| p. 123 | the displayed neighbourhood (weight on the wrong lottery) | `PrintedNeighbourhood`, `claim_9_3_3_neighbourhood_printed_false`, `claim_9_3_3_star_not_open` |
| p. 123 | the topology in which V2 is continuity of the preference | `LotteryOpen`, `lotteryTopology`, `RayOpen`, `rayTopology`, `claim_9_3_3_segments`, `claim_9_3_3_continuity_iff` |
| p. 123 | the topology renders vector operations continuous (false) | `claim_9_3_3_addition_printed_false`, `claim_9_3_3_mixing_printed_false`, `ParabolaGap`, `radial_parabolaGap_rayOpen`, `radial_mix_interchange` |
| p. 123 | what is true: continuity in each variable | `claim_9_3_3_affine_continuous`, `claim_9_3_3_translation_continuous`, `claim_9_3_3_mixing_separately_continuous` |
| p. 123 | it is not the standard topology | `claim_9_3_3_not_standard`, `claim_9_3_3_finer` |
| p. 123 | separation of `A` from `B` by a linear functional | `claim_9_3_3_separation`, `separation_absorbent`, `separation_gauge_lt_one`, `separation_point` |
| p. 123 | the functional is the utility; Theorem 3 for arbitrary `X` | `theorem_3_separation`, `Centre`, `separation_centre_apply`, `separation_centre_diff`, `separation_exists_multiple`, `ConeExt`, `separation_coneExt_convex`, `separation_coneExt_rayOpen`, `separation_coneExt_disjoint` |
| pp. 123-124 | affinity gives the expected-utility formula | `claim_9_3_3_affine_expected_utility` |
| footnote 70, p. 124 | Herstein and Milnor: affine utility on mixture spaces | `footnote_70`, `footnote_70_unique` |

## 9.4 The three interpretations (pp. 124-126)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 124 | the utility is cardinal | `theorem_3_unique` |
| pp. 124-125 | normalisation at two outcomes | `claim_9_4_normalised` |
| pp. 124-125 | the bet with `p = .6` gives `u($500) = .6` | `claim_9_4_dollar_example`, `claim_9_4_elicit_between`, `elicitation_two_outcomes` |
| p. 125 | continuing in this way, for outcomes outside the two anchors | `claim_9_4_elicit_above`, `claim_9_4_elicit_below` |
| pp. 125-126 | comparisons of one outcome with lotteries on two outcomes determine all choices | `AgreeOnBinary`, `elicitation_segment`, `claim_9_4_binary_comparisons_determine` |
| pp. 124-126 | normative and descriptive interpretation, mean against median | not formalised: verbal |

## 10.1 and 10.2 Motivation and the theorem (pp. 127-130)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 127-128 | why derive probabilities from behaviour | not formalised: verbal |
| p. 128 | the extension to infinite state spaces | `BoundedBetAxioms`, `IsExpectation`, `claim_10_2_infinite_states`, `claim_10_2_infinite_unique`, `EventBet`, `claim_10_2_infinite_probability`, `claim_10_2_infinite_instance`, `infinite_expectation_mono`, `infinite_expectation_bound` |
| p. 128 | de Finetti's own formulation with acceptable bets | not formalised: mentioned without a statement |
| p. 129 | D1-D5 | `DeFinettiAxioms`, `BetContinuity`, `Additivity`, `BetMonotonicity`, `BetNontriviality`, `deFinettiAxioms_instance`; `Rational` of the Kreps project |
| p. 129 | `(1,-1) ∼ (-1,1)` and D3 imply `(2,-2) ∼ (0,0)` | `claim_10_2_additivity_example` |
| p. 129 | the indifference holds for every expected utility maximizer with equally likely states | `ExpectedUtilityBets`, `claim_10_2_any_utility`, `claim_10_2_equally_likely` |
| p. 129 | with D3, indifference to permutations gives the expectation | `claim_10_2_symmetric_expectation`, `bets_sum_rank`, `bets_nsmul_cancel` |
| p. 130 | without D5 the representing vector is zero | `claim_10_2_without_nontriviality` |
| Theorem 4, p. 130 | D1-D5 if and only if expected payoff for a probability vector | `ProbVector`, `theorem_4` |
| Theorem 4, p. 130 | uniqueness | `theorem_4_unique` |

## 10.3 A proof (pp. 130-132)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 130 | D1-D3 are equivalent to a representation by a vector `p` | `claim_10_3_vector`, `claim_10_3_linear` (any real topological vector space), `BetValue`, `bets_value_single` |
| p. 130 | `x ≽ y` iff `x - y ≽ 0` | `claim_10_3_reduction` |
| pp. 130-131 | the sets `A` and `B`: complementary, closed, open | `BetA`, `BetB`, `claim_10_3_A_B` |
| p. 131 | midpoints | `claim_10_3_midpoint` |
| p. 131 | binary rational weights, then all weights | `claim_10_3_dyadic`, `bets_exists_dyadic`, `claim_10_3_segment` |
| p. 131 | `A` and `B` are convex and can be separated | `claim_10_3_convex`, `claim_10_3_separation` |
| p. 131 | the threshold `c` is zero | `claim_10_3_threshold_zero`, `claim_10_3_doubling` |
| p. 132 | D4 iff `p ≥ 0`; D5 iff `p ≠ 0`, or `∑ pᵢ > 0` | `claim_10_3_monotone_iff`, `claim_10_3_nontrivial_iff`, `claim_10_3_positive_sum` |
| p. 132 | uniqueness after normalisation | `claim_10_3_linear_unique`, `theorem_4_unique` |

## 10.4 The three interpretations (pp. 132-133)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 132 | the theory can be refuted | `claim_10_2_risk_averse_violates`, `claim_10_2_risk_averse_instance` |
| pp. 132-133 | `(α, -1, 0, ..., 0) ∼ 0` gives `p₂ = α p₁` | `claim_10_4_odds` |
| pp. 132-133 | the certainty equivalent of one unit in state 1 is `p₁` | `claim_10_4_elicit_probability`, `claim_10_4_certainty_equivalent` |
| p. 133 | defences of D3: small stakes, payoffs in utils | not formalised: verbal |
| p. 133 | payoffs in slots of a roulette wheel make D3 acceptable under expected utility | `RouletteLottery`, `RouletteValue`, `claim_10_4_roulette_affine`, `claim_10_4_roulette_additive` |
| pp. 112-133 | computational-complexity or algorithm-correctness claims | none in these pages |
