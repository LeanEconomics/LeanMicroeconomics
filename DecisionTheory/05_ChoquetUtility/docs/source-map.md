# Source map: Choquet expected utility (Chapters 15 and 16)

Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008), Chapters 15 and 16 (pp. 203-216) and Sections 17.3 and 17.4 (pp. 219-224). Lean names are relative to `Gilboa.ChoquetUtility`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Chapter 15: Anscombe-Aumann's theorem (pp. 203-206)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 203 | Lotteries with finite support and their mixtures | Kreps's `SimpleLottery` and `Mix` (`Volume1/05`), `lottery_mix_weight` |
| p. 203 | Acts and their mixtures, state by state | `Act`, Kreps's `mix_act_apply` |
| pp. 203, 205 | The theorems hold for general measurable spaces | Not formalised: only finite `S` is in scope |
| p. 204 | Constant acts, expected utility of the lottery in a state | `constAct`, `utilityOf`, `mix_constAct`, `utilityOf_mix` |
| pp. 204-205 | AA1 to AA5 | `ActWeakOrder`, `ActContinuity`, `ActIndependence`, `ActMonotonicity`, `ActNontrivial`, `AnscombeAumannAxioms` |
| p. 205 | AA5 as printed, with outcomes | `OutcomeNontrivial`, `theorem_7_outcomes`, `theorem_8_outcomes` |
| p. 205, Theorem 7 | AA1-AA5 iff subjective expected utility | `theorem_7`, `theorem_7_measure`, `IsAnscombeAumannRep.axioms`, `theorem_7_instance` |
| p. 205, Theorem 7 | `μ` unique, `u` unique up to positive affine transformations | `theorem_7_unique` |
| p. 205 | Comparison with Kreps's version (no null states) | `kreps_axioms_iff`, `kreps_no_null_states`, `null_state_iff` |
| p. 206 | Lotteries are ranked the same at all states | `claim_15_state_ranking` (states of positive probability) |
| p. 206 | The utilities of the states are transformations of each other, with the ratios of the probabilities as coefficients | `claim_15_state_utilities`, `claim_15_state_utilities_printed_false` |
| p. 206 | History and purpose of the theorem | Prose, not formalised |

## Section 16.1: Schmeidler's intuition (pp. 208-210)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 208 | The unknown coin: `v(H) = v(T) = .4`, `v(H ∪ T) = 1` is not additive | `coinCapacity`, `claim_16_1_unknown_coin` |
| p. 208 | Capacities: properties (i)-(iii) | `IsCapacity`, `IsCapacity.mem_Icc`, `IsAdditiveSet`, `additive_capacity_iff` |
| p. 208, footnote 109 | A set function is a transferable utility game | Same type as the games of `Supermodularity/08_ConvexGames`; used through `greedy` |
| p. 208, footnote 111 | Continuity requirements are vacuous for finite `S` | `footnote_111` |
| p. 209 | A capacity explains the preference for the known coin | `claim_16_1_known_coin` |
| p. 209 | A ranking of events may violate cancellation and still be monotone | `EventCancellation`, `claim_16_1_cancellation_fails`, `eventCancellation_probSet` |
| p. 209 | A monotone ranking of events has a monotone representation | `claim_16_1_event_ranking` |
| p. 209 | The representation is not unique, only ordinal | `claim_16_1_ordinal`, `claim_16_1_not_unique` |
| p. 209 | `f = (x₁, E₁; ...; xₘ, Eₘ)` and `R(f, v)` | `IsRepresentation`, `riemannSum` |
| pp. 209-210 | 1. Ambiguity of `R(f, v)` | `claim_16_1_ambiguity` |
| p. 210 | The definition with maximal events | `riemannMax`, `riemannMax_eq` |
| p. 210 | The alternative with minimal events | Prose, not formalised |
| p. 210 | 2. Discontinuity | `claim_16_1_discontinuity`, `riemannMax_bump`, `riemannMax_bump_zero` |
| p. 210 | 3. Violation of monotonicity, both directions | `claim_16_1_monotonicity_violated` |

## Section 16.2: Choquet integral (pp. 210-212)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 211 | The integral of `f_ε` is `1 · v(A ∪ B) + ε · v(A)` | `claim_16_2_water`, `claim_16_2_water_neg` |
| p. 211 | No ambiguity | `choquet_eq_greedy`, `equation_23` (for every representation) |
| p. 211 | Continuity at `ε = 0` | `claim_16_2_water_continuous`, `claim_16_3_continuous` |
| p. 211 | Monotone with respect to pointwise domination | `claim_16_3_monotone` |
| p. 212, (23) | Definition of the Choquet integral | `choquet`, `equation_23` |
| p. 212 | For additive `v` it is `∑ⱼ xⱼ v(Eⱼ)` | `claim_16_2_additive`, `choquet_probSet` |
| p. 212 | `∫ f dv = ∫₀^∞ v(f ≥ t) dt` for `f ≥ 0` | `claim_16_2_layer`, `choquet_eq_integral` |
| p. 212 | `v(f ≥ t)` is non-increasing in `t`, so the integral is well defined | `claim_16_2_level_antitone`, `claim_16_2_layer_integrable` |
| p. 212 | The formula for infinite `S` | Not formalised: only finite `S` is in scope |
| p. 212 | `∫ (f + c) dv = ∫ f dv + c` | `claim_16_2_shift` |
| p. 212 | Definition for functions with negative values | `claim_16_2_negative` |

## Section 16.3: Comonotonicity (pp. 212-214)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 212 | Shifts, positive multiples, continuity, monotonicity | `claim_16_2_shift`, `claim_16_3_homogeneous`, `claim_16_3_continuous`, `claim_16_3_monotone` |
| pp. 212-213 | Additivity for all `f` and `g` forces `v` to be additive | `claim_16_3_additive_iff`, `claim_16_3_not_additive_instance` |
| p. 213 | Second form of (23) | `claim_16_3_increments` |
| p. 213 | The events may be taken as singletons | `exists_representation` |
| p. 213 | The probability vector `p_π` | `claim_16_3_perm_prob`, `claim_16_3_perm_prob_unique` |
| p. 213 | `∫ f dv = ∫ f dp_π` | `claim_16_3_expectation` |
| p. 213 | `p_π` depends on `f` | `claim_16_3_perm_dependence` |
| p. 213 | Additivity for functions with a common permutation | `claim_16_3_comonotonic_additive`, `choquet_mix` |
| p. 214 | A common permutation exists iff `f` and `g` are comonotonic | `Comonotonic`, `claim_16_3_common_perm`, `comonotonic_iff_monovary` |

## Section 16.4: Axioms and result (pp. 214-216)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 214 | Comonotonic acts | `ActComonotonic`, `actComonotonic_iff` |
| p. 214 | Asymmetric effect of changes in Ellsberg's examples | Prose; Ellsberg's paradox belongs to `06_MaxminUtility` |
| p. 214 | Hedging: `f = (0, 100)`, `g = h = (100, 0)` | `claim_16_4_hedging` |
| p. 215 | Comonotonic Independence | `ComonotonicIndependence`, `SchmeidlerAxioms`, `ActIndependence.comonotonic` |
| p. 215, Theorem 8 | The axioms hold iff there is a Choquet expected utility representation | `theorem_8`, `IsChoquetRep.axioms`, `theorem_8_instance`, `schmeidler_not_anscombeAumann` |
| p. 215, Theorem 8 | `v` unique, `u` unique up to positive affine transformations | `theorem_8_unique` |
| p. 215 | The only change is that the probability may be non-additive | `independence_iff_additive` |
| p. 215 | A constant act is comonotonic with every act | `claim_16_4_const_comonotonic` |
| p. 215 | Constant acts satisfy the vNM axioms and have a utility | `claim_16_4_constant_acts` |
| p. 215 | The functions ordered by `π` form a convex cone and are pairwise comonotonic | `claim_16_4_cone`, `claim_16_4_cone_comonotonic` |
| p. 216 | On a cone the representation is by the vector `p_π`, and all `p_π` come from one `v` | `claim_16_4_cone_representation` |
| pp. 215-216 | Proof of Theorem 8 | `exists_act_functional`, `choquet_of_comonotonic_affine`, `exists_capacity_of_normalized` |

## Section 17.2: Gain-loss asymmetry (pp. 218-219)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 218-219 | Problems 1 and 2 offer the same options | `claim_17_2_same_options` |
| pp. 218-219 | Gain-loss asymmetry, endowment effect | Prose, not formalised |

## Section 17.3: Distortion of probabilities (pp. 219-222)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 220, (24) | Probability transformation model | `IsDistortion`, `distortedValue` |
| p. 220 | Estimated shape of `f` | Empirical; `inverseS_shape` gives a function of this shape |
| p. 221 | (24) can explain Allais's paradox and the certainty effect | `claim_17_3_explains`, `claim_17_3_allais_expected_utility` |
| p. 221, footnote 117 | The certainty effect violates expected utility | `footnote_117_expected_utility` |
| p. 221 | An additive `f` is the identity: `1/n`, `k/n`, all `p` | `claim_17_3_additive` |
| p. 221 | (24) is then expected utility | `claim_17_3_additive_expected` |
| p. 221 | Two representations of one prospect have different values | `claim_17_3_representations` |
| p. 221 | Editing: the minimal representation | The analogue for functions is `riemannMax`; editing itself is prose |
| p. 222 | A non-decreasing `u` has countably many discontinuities | `claim_17_3_continuity_points` |
| p. 222 | Violation of continuity and of monotonicity, both directions | `claim_17_3_discontinuity` |

## Section 17.4: Rank-dependent probabilities and Choquet integration (pp. 222-224)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 223 | Expected utility by decumulative probabilities | `claim_17_4_expected_utility`, `claim_17_4_expected_utility_general`, `claim_17_4_expected_utility_printed_false` |
| p. 223 | The functional `V` | `rankDependentValue` |
| p. 223 | The second form of `V` | `claim_17_4_weights` |
| p. 223 | The `qᵢ` form a probability vector | `decisionWeight`, `claim_17_4_weights_prob` |
| p. 224 | `q` depends on `x` only through the ranking | `claim_17_4_rank_only`, `claim_17_4_rank_dependence` |
| p. 224 | `V` is Choquet expected utility for `v = f(μ)` | `claim_17_4_choquet`, `claim_17_4_choquet_canonical`, `distortedSet_isCapacity` |
| pp. 222-224 | `V` solves the difficulties of (24) | `claim_17_4_representations`, `claim_17_4_merged`, `claim_17_4_continuous`, `claim_17_4_dominance` |
| p. 222, footnote 118 | First order stochastic dominance | `claim_17_4_dominance` for `V`; `claim_17_3_discontinuity` for (24) |
| p. 224 | Rank-dependent utility is a special case of Choquet expected utility | `claim_17_4_special_case` |
| p. 223, footnote 119; p. 224, footnote 121 | Weymark (1981), history | Not formalised |
