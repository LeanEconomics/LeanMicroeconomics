# Source map: Choice under uncertainty (Chapter 8)

Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016), Chapter 8 (pp. 114-128). Lean names are relative to `CE.Uncertainty`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 8.1 Objective probability (pp. 114-121)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 114 | the set of probability distributions; lotteries | `probSimplex`, `Lottery` |
| p. 115 | expected utility preference; it is a preference relation | `IsExpectedUtility`, `IsExpectedUtility.isPreference` |
| p. 115 | the independence axiom; expected utility satisfies it | `lotteryMix`, `Independence`, `claim_8_1_independence`, `Independence.strict` |
| p. 115 | the classical axiomatization of expected utility | not formalised here: background, no statement in the book; the theorem is `proposition_5_3` of `Volume1/05` |
| Example 8.1, p. 115 | the three rankings are incompatible with expected utility | `example_8_1` |
| Example 8.1, p. 115 | no refutation of independence alone, nor of transitivity alone; a refutation of both together | `example_8_1_independence`, `example_8_1_transitivity`, `example_8_1_joint` |
| Theorem 8.2, p. 115 | finite weak and strict comparisons of lotteries (both directions) | `theorem_8_2`, `lottery_alternative`, `theorem_8_2_instance` |
| p. 115, Figure 8.1 | the weights as a compound lottery: better ex post, identical ex ante | `compoundLottery`, `claim_8_1_compound` |
| p. 116, proof of 8.2 | Theorem of the Alternative and normalisation of the weights | `lottery_alternative`, by `CE.Foundations.motzkin_marked` |
| p. 116 | state-contingent consumption, expected utility with a concave function | `StateDataset`, `IsRiskAverseUtility`, `isRiskAverseUtility_id`, `expectedUtility` |
| p. 116 | concavity means risk aversion | `claim_8_1_risk_averse_iff`, `claim_8_1_risk_averse` |
| Footnote 1, p. 117 | state prices are uniquely determined by asset prices under complete markets and no arbitrage | `claim_8_1_state_prices`, `claim_8_1_state_prices_instance` |
| p. 117 | weak expected-utility rationalization; risk-neutral prices | `EURationalizes`, `riskNeutral`, `riskNeutral_pos` |
| p. 117 | first-order condition for differentiable `u` and interior bundles | `claim_8_1_first_order`, `claim_deriv_pos`, `claim_deriv_anti` |
| p. 117 | downward-sloping demand | `claim_8_1_downward_sloping` |
| p. 117 | the inequality for two pairs; the multipliers cancel | `claim_8_1_smooth_pairs`, `claim_8_1_two_pairs` (from SAREU, without derivatives) |
| pp. 117-118 | balanced sequences; SAREU | `Balanced`, `Descending`, `SAREU` |
| p. 118 | SAREU can be written as a condition on cycles | `SAREUCycles`, `SAREU.cycles`, `claim_8_1_sareu_iff_cycles` |
| Theorem 8.3, p. 118 | equivalence of (I), (II), (III) | `theorem_8_3`, `ExpectedMultipliers`, `eu_iff_multipliers`, `ExpectedMultipliers.sareu`, `topData_multipliers` |
| Remark 8.4, p. 118 | equivalence with the Afriat inequalities, true as printed | `StateAfriat`, `remark_8_4`, `remark_8_4_multipliers`, `remark_8_4_state_independent` |
| p. 119, proof of 8.3 | the bounds `η`; products over cycles are at most one | `ratioBound`, `claim_8_1_eta_cycle` |
| (8.3), p. 119 | deleting a cycle from a sequence; reduction to finitely many sequences | `claim_8_1_cycle_deletion`, `walkValue_short`, `exists_max_walk` |
| p. 119 | the multipliers `λ^l`, with `λ^l = 1` for observations that reach `y_n` (false) | `claim_8_1_multipliers_printed_false` |
| (8.1), (8.2), (8.4), p. 119 | the multipliers, corrected, solve the system | `claim_8_1_multipliers` |
| p. 120, (I) implies (II) | the first-order conditions with superdifferentials; the superdifferential at zero can be empty | `first_multipliers`, `firstLeftSlope`, `first_exchange`, `claim_8_1_no_supergradient_at_zero` |
| pp. 120-121, (II) implies (I) | the correspondence `f` and the utility function by Corollary 1.10 | `first_utility`, with the finite correspondence of the observed quantities instead of `f` |
| p. 121 | sufficiency of the first-order conditions | `first_sufficient` |

## 8.2 Subjective probability (pp. 121-123)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 121, footnote 2 | first-order stochastic dominance, weak and strict | `upperProb`, `FirstOrderDominates`, `StrictlyFirstOrderDominates` |
| p. 121 | probabilistically sophisticated preference | `SophisticatedFor`, `ProbabilisticallySophisticated`, `sophisticated_instance` |
| p. 121 | Epstein's idea: higher price and higher demand reveal a higher probability | `claim_8_2_reveals_strict`, `claim_8_2_reveals_weak` |
| pp. 121-122, proof of 8.5 | exchanging consumption between two states; adding a constant | `dominates_swap`, `strictlyDominates_add_const` |
| Theorem 8.5, p. 121 | Epstein's test | `theorem_8_5`, `theorem_8_5_instance` |
| p. 122 | weak SEU rationalization | `SEURationalizable` |
| p. 122 | SEU is a special case of additive separability as defined in §4.2.2 (false) | `CommonAdditive`, `claim_8_2_additive_printed_false` |
| p. 122 | the same with functions that depend on the state, or with equal probabilities | `StateAdditive`, `claim_8_2_seu_additive` |
| p. 122 | SEU is a special case of probabilistic sophistication | `claim_8_2_seu_sophisticated`, `claim_8_2_seu_sophisticated_data` |
| p. 122 | doubly balanced sequences | `DoublyBalanced` |
| pp. 122-123 | SARSEU, as printed and for doubly balanced sequences | `SARSEUPrinted`, `SARSEU`, `SARSEUPrinted.sarseu` |
| p. 123 | SARSEU cannot be written as ruling out certain cycles | not formalised: verbal |
| Theorem 8.6, p. 123 | with the axiom as printed (false), and for balanced sequences only (false) | `theorem_8_6_printed_false`, `singleData_seu` |
| Theorem 8.6, p. 123 | equivalence of (I), (II), (III) for doubly balanced sequences (the book has no proof) | `theorem_8_6`, `sarseu_of_seu`, `multipliers_of_sarseu`, `theorem_8_6_instance` |
| p. 123 | linearizing the inequalities, then an approximation argument | logarithms in `multipliers_of_sarseu`; the approximation is replaced by `exists_nat_multipliers`, `integer_real_affine` |

## 8.5 Chapter references, on Sections 8.1 and 8.2 (pp. 127-128)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 127 | typical choices in Allais' experiment violate the independence axiom | `claim_8_5_allais` |
| p. 127 | Theorem 8.6 is Theorem 8.3 with an existential quantifier over the prior | `claim_8_5_exists_known` |
| p. 127 | Border, Kim, Bar-Shira: extensions of Theorem 8.2 | not formalised: no statement in the book |
| p. 127 | Chambers, Liu and Martinez: several goods in each state | not formalised: the axiom is not stated |
| p. 127 | Green and Osband, Park: varying objective probabilities, weighted utility | not formalised: no statement in the book |
| p. 127 | Echenique and Saito: characterization of state-dependent utility | not formalised: the characterization is not stated |
| pp. 127-128 | Polisson, Renou and Quah; Chambers, Echenique and Saito; Richter and Shapiro | not formalised: no statement in the book |

## 8.3 Complete class results (pp. 123-125)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 123 | acts, constant acts, ranking of payoffs through constant acts | acts are functions `Ω → X`; `constAct`, `constRank`, `constRank_isPreference` |
| p. 123 | a strictly best act can be obtained from a single observation of choice | `claim_8_3_single_observation` |
| p. 124 | null states | `NullState`, `act_indiff_of_null`, `claim_8_3_all_null_iff` |
| p. 124 | monotonicity | `MonotoneActs`, `claim_8_3_exists_better_state`, `claim_8_3_exists_better_payoff`, `monotoneActs_instance`, `monotoneActs_total` |
| p. 124 | subjective expected utility preference | `probSimplex`, `seuValue`, `seuRel`, `IsSEUPreference`, `IsSEUPreference.isPreference`, `seuRel_constRank`, `claim_8_3_seu_null_iff`, `claim_8_3_no_states` |
| p. 125, implicit | subjective expected utility preferences are monotonic | `claim_8_3_seu_monotone` |
| Theorem 8.7, p. 124 | Börgers: a strict best choice of a monotonic preference is one of a subjective expected utility preference | `theorem_8_7`, `theorem_8_7_infinite` (any `F`), `theorem_8_7_no_states`, `theorem_8_7_instance` |
| p. 124, proof of 8.7 | the stronger statement proved by induction, with a prior of full support | `claim_8_3_induction_hypothesis`, `complete_class_core` |
| p. 125, proof of 8.7 | an arbitrary prior in the last step; a prior that may have zeros in the induction step | `claim_8_3_arbitrary_prior_printed_false`, `claim_8_3_zero_prior_printed_false` |
| p. 125 | with one observation monotonicity and subjective expected utility have the same content | `claim_8_3_same_content` |
| p. 125 | with more than one observation they do not | `claim_8_3_two_observations` |
| Proposition 8.8, p. 125 | a single choice is monotonic iff an acyclic selection of states exists | `selectionRel`, `proposition_8_8`, `proposition_8_8_infinite` (any `F`), `proposition_8_8_instance`, `proposition_8_8_violation` |
| p. 125, proof of 8.8 | extension of statewise dominance to a preference on all acts | `exists_monotone_extension` |
| 8.7 and 8.8 together | the same test for a single choice by an expected utility maximizer | `claim_8_3_seu_test` |

## 8.4 Subjective expected utility with an act-dependent prior (pp. 126-127)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 126 | maxmin expected utility | `IsMaxminSelection`, `IsMaxmin`, `claim_8_4_maxmin_value`, `claim_8_4_maxmin_selection_exists`, `claim_8_4_maxmin_needs_closed` |
| p. 126 | maxmin is a case of an act-dependent prior; so is subjective expected utility | `claim_8_4_maxmin_act_dependent`, `claim_8_4_seu_maxmin` |
| p. 126 | act-dependent probability representation | `IsActDependent`, `IsActDependent.isPreference` |
| p. 126 | uniform monotonicity; weaker than monotonicity, strictly | `UniformlyMonotone`, `claim_8_4_monotone_uniform`, `claim_8_4_maxmin_example`, `claim_8_4_uniform_violation` |
| Proposition 8.9, p. 126 | act-dependent representation iff uniformly monotone, finitely many acts | `proposition_8_9`, `proposition_8_9_general`, `proposition_8_9_no_states`, `proposition_8_9_finite_needed` |
| p. 126, proof of 8.9 | convex combination of the worst and the best payoff | `claim_8_4_convex_combination`, `seuValue_le`, `le_seuValue` |
| p. 126 | certainty inclusive domain; the relation `⊵` (printed `≽'`) | `CertaintyInclusive`, `UniformlyRevealed`, `UniformUnion`, `claim_8_4_constants_complete` |
| Theorem 8.10, p. 127 | rationalization by a uniformly monotone preference iff `⟨≽ᶜ ∪ ⊵, ≻ᶜ⟩` is acyclic | `theorem_8_10`, `theorem_8_10_distinct`, `theorem_8_10_necessary`, `theorem_8_10_needs_certainty`, `theorem_8_10_instance`, `theorem_8_10_violation` |
| 8.9 and 8.10 together | testable implications of an act-dependent prior | `claim_8_4_act_dependent_test` |

## 8.5 Chapter references, on Sections 8.3 and 8.4 (p. 128)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 128 | in Theorem 8.7 the null states can be kept | `claim_8_5_same_null_states`, `complete_class_general` |
| p. 128 | the ranking of constant acts can be kept as well: iff it has a utility function | `claim_8_5_same_constants_iff`, `claim_8_5_same_constants` (countable payoffs), `claim_8_5_same_constants_printed_false` |
| p. 128 | complete class theorems of Wald and of Dvoretzky, Wald and Wolfowitz | not formalised: surveyed without a statement |
| p. 128 | content of uniform monotonicity without certainty inclusiveness, and of monotonicity | not formalised: described as open; that Theorem 8.10 itself fails there is `theorem_8_10_needs_certainty` |
| p. 128 | Shmaya and Yariv on Bayes' rule | not formalised: surveyed without a precise statement |
