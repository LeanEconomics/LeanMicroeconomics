# Source map: Random utility (Chapters 1 and 2)

Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025), Chapters 1-2 (pp. 3-28) and Appendix A.1 (p. 167). Lean names are relative to `Strzalecki.RandomUtility`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 1.1-1.2 Deterministic choice (pp. 3-6)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 3-4 | the analyst and the agent | not formalised: verbal |
| p. 4 | menus: nonempty finite subsets of an arbitrary set `X` | `Menu` |
| p. 4 | single-valued choice function | `ChoiceFunction` |
| p. 4 | preference, strict preference | `CE.Foundations.IsPreference`, `CE.Foundations.IsStrictPreference` (used by import), `StrictPreference` |
| p. 4 | a strict preference represents a choice function | `RepresentsChoice` |
| p. 5 | with preferences that depend on the menu every choice function is explained | `claim_1_2_menu_dependent`, `exists_top_strictPreference` |
| p. 5 | some choice functions have no representation | `claim_1_2_irrational` |
| p. 5 | Axiom 1.1, Sen's α | `SenAlpha` |
| p. 5 | Proposition 1.2 | `proposition_1_2` |
| p. 5 | Proposition 1.2 holds for every domain with all pairs and triples | `claim_1_2_pairs_triples` |
| p. 5 | choice correspondences: preference maximization iff α and β iff the weak axiom | `claim_1_2_correspondence` |
| p. 6 | utility functions | `CE.Foundations.Represents` (used by import) |
| p. 6 | a utility exists if `X` is finite or countable | `claim_1_2_utility_exists` |
| p. 6 | lexicographic preferences have no utility | `claim_1_2_lexicographic` |
| p. 6 | continuity gives a utility for uncountable `X` | not formalised here: cited from Kreps and Ok without a statement |
| p. 6 | monotone transforms represent the same preference | `claim_1_2_monotone_transform` |
| p. 6 | Proposition 1.3 | `proposition_1_3` |
| p. 6 | a comparison of utility differences can always be reversed (false as printed) | `claim_1_2_intensity`, `claim_1_2_intensity_printed_false` |

## 1.3 Stochastic choice (pp. 6-9)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 7 | Definition 1.4, stochastic choice function | `SCF`, `scfEquiv`, `SCF.mk'`, `SCF.mk'_apply`, `SCF.ext_of_mem`, `SCF.le_one`, `SCF.singleton`, `SCF.pair_add`, `claim_1_3_zero_outside` |
| p. 7 | binary choice probabilities, `ρ(x, x) = 1/2` | `SCF.binary`, `SCF.binary_self`, `SCF.binary_of_ne`, `SCF.binary_add` |
| pp. 7-9 | Example 1.5, weight perception, and its stylized facts | not formalised: empirical statements; what Thurstone's model implies for them is under Example 1.15 |
| p. 9 | experiments on random choice | not formalised: empirical |

## 1.4 Representations (pp. 9-10)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 9-10 | random utility, learning, random consideration, trembling hands, deliberate randomization | not formalised: verbal overview of later chapters |

## 1.5 Random utility (pp. 10-13)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 10-11 | the set of strict preferences on a finite set; the event `N(x, A)` | `StrictPreference`, `strictPreferenceEquiv`, `strictPreferenceEquiv_apply`, `isStrictPreference_of_injective` |
| p. 11 | Definition 1.6, distribution over preferences | `PreferenceRep`, `HasPreferenceRep`, `hasPreferenceRep_iff_relations` |
| p. 11 | choices from only one menu always have a representation | `claim_1_5_one_menu`, `exists_top_strictUtility` |
| p. 11 | if the distribution may depend on the menu, everything is explained ("why?") | `claim_1_5_menu_dependent` |
| p. 11 | the assumption that it does not depend on the menu has content | `claim_1_5_invariance_has_content` |
| p. 11 | self-selection; prediction for new menus | not formalised: verbal |
| p. 11 | the event `N(x, A)` for utilities, with inequalities and with a maximum | `utilityEvent`, `claim_1_5_event_max`, `measurableSet_utilityEvent` |
| p. 11 | for finite `X` discrete distributions over utilities are enough | `claim_1_5_discrete`, `finiteLaw`, `finiteLaw_real` |
| p. 12 | Definition 1.7, distribution over utilities | `HasUtilityRep` |
| p. 12 | Definition 1.8, random utility representation | `RURep`, `HasRU`, `argmaxEvent`, `RURep.hasRU` |
| p. 12 | Proposition 1.9 | `proposition_1_9`, `proposition_1_9_i_ii`, `hasPreferenceRep_iff_hasRU`, `RURep.hasPreferenceRep`; builds on `CE.StochasticChoice.claim_7_2_random_utility_iff` |
| p. 13 | the utilities that represent a strict preference form an open set | `claim_1_5_open` |
| p. 13 | Proposition 1.9 for countable `X` (Cohen) | `claim_1_5_countable` |
| p. 13 | (ii) iff (iii) for uncountable `X` | `hasUtilityRep_iff_hasRU`, for every `X`, with the product σ-algebra on `ℝ^X` |
| p. 13 | condition (i) for uncountable `X` | not formalised: no statement in the book |

## 1.6 Tie breaking (pp. 13-15)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 13-14 | a tie is counted twice; a random utility that represents an SCF has no ties | `claim_1_6_double_count`, `RURep.isProper` |
| p. 14 | proper random utility | `IsProper`, `isProper_iff`, `IsProper.ae_injective`, `IsProper.real_argmaxEvent`, `scfOfProper`, `ruRep_scfOfProper` |
| p. 14 | uniform tie-breaking gives a well-defined SCF | `UniformTieRep`, `uniformChoice`, `maximizers`, `claim_1_6_uniform_well_defined` |
| p. 14 | tie-breakers of Gul and Pesendorfer | `TieBreakerRep`, `tieEvent`, `claim_1_6_gp_well_defined` |
| p. 14 | uniform tie-breaking is a tie-breaker with uniformly distributed strict orders | `claim_1_6_uniform_order`, `exists_uniform_tieBreaker` |
| p. 14 | Proposition 1.10, "improper" read as "not necessarily proper" | `proposition_1_10`, `RURep.uniformTieRep`, `UniformTieRep.exists_tieBreaker`, `TieBreakerRep.hasRU` |
| p. 14 | Proposition 1.10, "improper" read as "not proper": (ii) fails, (iii) can be obtained | `proposition_1_10_printed_false`, `proposition_1_10_improper_gp` |
| p. 14 | true variation and tie-breaking differ in a dynamic model | not formalised here: announcement of Chapter 8 |
| p. 15 | choice correspondences and capacities as an alternative | not formalised: survey |
| p. 15 | `T` is the union of the events `T^{xy}`; for finite `X` both notions agree | `claim_1_6_tie_union`, `claim_1_6_tie_iff` (`X` countable) |
| p. 15 | continuous utilities on a multidimensional set always have ties | `claim_1_6_continuous_not_injective`, `claim_1_6_continuous_ties` |
| p. 15 | any two given points may still be tied with probability zero | `claim_1_6_linear_utilities` |

## 1.7 Additive random utility (pp. 15-18)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 15 | smooth distribution of the shocks, finite and infinite `X` | `IsSmooth`, `isSmooth_iff`, `isSmooth_iff_density` |
| p. 15 | Definition 1.11, additive random utility | `ARURep`, `HasARU`, `exists_aruRep` |
| p. 15 | smooth shocks give a proper random utility | `IsSmooth.isProper`, `volume_hyperplane` |
| p. 15 | proper representations `v + ε` with discrete `ε` | `claim_1_7_discrete_shocks` |
| p. 16 | Proposition 1.12 | `proposition_1_12`, `HasARU.hasRU` |
| p. 16 | the shocks can have finite moments | `proposition_1_12_moments`, `cubeMixture`, `orderCube` |
| p. 16 | Definition 1.13, logit | `HasLogitRep`, `claim_1_7_logit_exists`, `claim_1_7_logit_formula`, `claim_1_7_gumbel_smooth` |
| p. 16, footnote 11 | the Gumbel distribution as a class | not formalised: terminology |
| p. 16 | probit | `HasProbitRep`, `example_1_15_probit` |
| p. 16 | everywhere positive density | `HasPositiveDensity`, `hasPositiveDensity_iff`, `hasPositiveDensity_of_independent` |
| p. 16 | Axiom 1.14, Positivity | `Positivity` |
| p. 16 | a positive density implies positivity | `claim_1_7_positive_density`, `HasPositiveDensity.real_pos` |
| p. 16 | positivity gives a nondegenerate likelihood | `claim_1_7_likelihood_pos`, `claim_1_7_likelihood_iff` |
| p. 17 | positivity cannot be refuted by finite data | `claim_1_7_positivity_approximation`, `claim_1_7_likelihood_pos` |
| p. 17, footnote 12 | positivity does not imply a positive density | `example_A_1` |
| p. 17, footnote 12 | Li (2021): a stronger condition that gives a positive density | not formalised: cited without a statement |
| p. 17 | two interpretations of the shocks | not formalised: verbal |
| p. 17 | Example 1.15, Thurstone's model and its choice probability | `IsThurstone`, `example_1_15_exists`, `example_1_15`, `normal_difference`, `normalCDF`, `hasDerivAt_normalCDF` |
| p. 17 | the psychometric functions are increasing and S-shaped (S-shape false for some `γ`) | `example_1_15_monotone`, `example_1_15_s_shape_linear`, `example_1_15_s_shape_log`, `example_1_15_s_shape_printed_false`, `jumpPerception` |
| p. 17; p. 8, footnote 8 | `γ = log` gives diminishing sensitivity; the interquartile range increases in `y` | `example_1_15_log`, `example_1_15_diminishing`, `example_1_15_interquartile` |
| p. 17 | no frequency-dependence | `example_1_15_random_menu`, `example_1_15_no_dependence` |
| p. 17 | no payoff-monotonicity | `example_1_15_no_dependence`, `example_1_15_unique` |
| p. 17, footnote 13 | probit in payoffs: payoff-monotone, but a step function | `weighingPayoff`, `claim_1_7_probit_in_payoffs`, `claim_1_7_probit_in_payoffs_monotone` |
| p. 18 | RU and ARU differ if utilities and shocks are restricted | not formalised here: announcement of Chapters 4, 8 and 10 |

## 1.8 Social surplus (p. 18)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 18 | social surplus `V(A) = E max U` | `socialSurplus`, `claim_1_8_integrable`, `claim_1_8_mono` |
| p. 18 | it is the expected utility from the best item | `claim_1_8_best_item` |
| p. 18 | the formula under ARU | `claim_1_8_aru` |
| p. 18 | the value if the shocks are mistakes, and its relation to the surplus | `mistakeValue`, `claim_1_8_mistakes`, `claim_1_8_difference` |
| p. 18 | the theory of Ke (2018) | not formalised: cited |

## Appendix A.1 (p. 167)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 167 | Example A.1, the distribution | `exampleA1Order`, `exampleA1Law`, `example_A_1_law`, `exampleA1`, `mixPreference` |
| p. 167 | Example A.1, positivity without a positive density | `example_A_1` |
| p. 167 | the step `P(E) > 0`: a positive density makes regularity strict | `claim_A_1_strict` |

## 2.1 Statistical models (pp. 19-20)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 19 | RU and ARU give the same behavior | `proposition_1_12` |
| p. 19 | distributions over preferences, over utilities and ARU have different parameters | not formalised: verbal; that they are identified to a different degree is in Section 2.4 |
| pp. 19-20 | characterization, identification, comparative statics; testing, inference, prediction | not formalised: verbal overview |

## 2.2 Main axiom: Regularity (pp. 20-23)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 21 | Axiom 2.1, Regularity | `Regularity`, `regularity_iff` (this is `CE.StochasticChoice.ChoiceProbabilities.Regular`) |
| p. 21 | for a deterministic `ρ` Regularity is Sen's α ("why?") | `claim_2_2_deterministic`, `claim_2_2_deterministic_iff`, `deterministicSCF`, `deterministicSCF_eq_one`, `deterministicSCF_eq_zero` |
| p. 21, footnote 2 | Regularity needs nested menus; binary menus | `claim_2_2_footnote_2` |
| p. 21 | Proposition 2.2 | `proposition_2_2` (`X` arbitrary), `claim_2_2_event_antitone` |
| p. 21 | Regularity is enough for at most three alternatives, but not in general | `claim_2_2_three`, `claim_2_2_not_sufficient` |
| p. 21 | Proposition 2.3 | `proposition_2_3`; builds on `CE.StochasticChoice.theorem_7_2_I_III` |
| pp. 21-22 | proof of Proposition 2.3: the six numbers define a representation, and there is no other | `proposition_2_3_distribution`, `proposition_2_3_formula` |
| p. 22 | one violated condition rejects the model | `claim_2_2_refutation` |
| p. 22 | Example 2.4, choice overload | `example_2_4`, `example_2_4_instance`, `jamMenu`, `jamChoice`; the inequality only, not the experiment |
| p. 22 | Example 2.5, decoy and compromise effect | `example_2_5`, `example_2_5_instance`, `decoyChoice`; the inequality only, not the experiments |
| p. 23 | Figure 2.1 | not formalised: illustration |

## 2.3 More axioms (pp. 23-26)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 23 | the sets `N(x, A)`, `x ∈ A`, form a partition ("why?") | `bestEvent`, `mem_bestEvent`, `claim_2_3_partition`, `PreferenceRep.eq_sum_bestEvent` |
| p. 23 | Axiom 2.6, Supermodularity | `Supermodularity` |
| p. 23 | the equivalent form with `E`, `F`, `G` | `claim_2_3_supermodular_form` |
| p. 23 | Proposition 2.7 | `proposition_2_7`, `hasRU_iff_of_card_le_four`, `claim_2_3_supermodularity` (necessity, `X` arbitrary), `bmPolynomial_singleton` |
| p. 23 | with more than three elements no single preference is isolated | `claim_2_3_no_isolation` |
| p. 24 | each further element needs a further axiom | `claim_2_3_five`: for five alternatives Regularity and Supermodularity are not enough; for more than five not formalised: no precise statement |
| p. 24 | Axiom 2.8, Block-Marschak polynomials | `bmPolynomial`, `BlockMarschakAxiom`, `bmPolynomial_eq_blockMarschak`, `blockMarschakAxiom_iff` |
| p. 24 | recursive definition of the polynomials | `claim_2_3_recursive` |
| p. 24 | Möbius inversion on a finite partially ordered set | `claim_2_3_moebius_poset`; builds on Mathlib's incidence algebras |
| p. 24 | Möbius inversion on the lattice of subsets | `claim_2_3_moebius`, `moebiusSum`, `sum_moebiusSum` |
| p. 24 | the sets `N*(x, A)`; `N(x, A)` is the disjoint union of `N*(x, B)`, `B ⊇ A` | `starEvent`, `mem_starEvent`, `starEvent_eq_rankedAfter`, `claim_2_3_star_events` |
| p. 24 | equation (2.1) | `equation_2_1` |
| p. 24 | Theorem 2.9 | `theorem_2_9` |
| p. 25 | RU holds iff there is a `μ` with (2.1) | `claim_2_3_equation_2_1_iff`; builds on `CE.StochasticChoice.proposition_7_3` |
| p. 25 | the vectors `p_≽`; RU means that `ρ` is in their convex hull | `choiceIndicator`, `ItemMenu`, `claim_2_3_convex_hull` |
| p. 25 | criterion for convex hulls, "any set of points" (false as printed) | `claim_2_3_hull_criterion` (compact sets), `claim_2_3_hull_criterion_finite`, `claim_2_3_hull_criterion_printed_false`, `isCompact_convexHull_pi` |
| p. 25 | it suffices to check `λ ∈ ℕⁿ` | `claim_2_3_natural_weights`; not for a general finite set: `claim_2_3_natural_not_general` |
| p. 25 | Axiom 2.10, ARSP | `ARSP`, `arsp_iff` |
| p. 25 | Axiom 2.11, Coherency | `Coherency`, `Coherency.of_fintype` |
| p. 25 | Coherency implies the Block-Marschak axiom | `claim_2_3_coherency_blockMarschak` |
| p. 25 | no-arbitrage interpretation; de Finetti's condition | not formalised separately: verbal; the extension to a probability on all events is `Coherency.rationalizable` |
| p. 26 | Theorem 2.12 | `theorem_2_12`, `blockMarschakAxiom_iff_hasRU` |
| p. 26 | Theorem 2.12, arbitrary domain | `theorem_2_12_domain`, `HasRUOn`, `hasRUOn_univ`, `HasRUOn.coherency`, `Coherency.rationalizable`, `rationalizable_iff_extension`, `HasRU.hasRUOn`, `theorem_2_12_domain_instance`; ARSP builds on `CE.StochasticChoice.remark_7_5` |
| p. 26 | other proofs; versions for infinite `X` (Cohen, Clark, McFadden, Gonczarowski et al.) | not formalised: cited without a statement |

## 2.4 Uniqueness and identification (pp. 26-28)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 26 | the distribution over utilities cannot be identified | `claim_2_4_utility_not_identified` |
| p. 26 | Proposition 2.13 | `proposition_2_13` |
| p. 27 | Example 2.14, same choice probabilities ("why?"), disjoint supports | `example_2_14`, `fishburnOrder`, `fishburnOrder_spec`, `fishburnLaw₁`, `fishburnLaw₂` |
| p. 27 | the probability of `x ≻ y` is determined, the joint probability of two rankings is not | `claim_2_4_pairs`, `example_2_14` |
| p. 27, footnote 3 | no uniqueness for full support (McClellon), for at least four alternatives | `footnote_3_full_support`, `footnote_3_full_support_instance` |
| p. 27, footnote 3 | characterization of uniqueness (Turansick), in our own form | `footnote_3_characterization`, `Crossing`, `Crossing.exchange`, `exists_other_rep` |
| p. 27, footnote 3 | the distribution is unique iff its support is unique | `footnote_3_support` |
| p. 27 | Proposition 2.15 | `proposition_2_15`, `kthBestEvent`, `claim_2_4_kth_best` |
| p. 27 | the probabilities of all `N*(x, A)` are identified | `claim_2_4_star_identified` |
| p. 28 | every `v` can be absorbed by the shocks | `claim_2_4_absorb` |
| p. 28 | Proposition 2.16 (false as printed; corrected) | `proposition_2_16`, `proposition_2_16_printed_false`, `proposition_2_16_pairs_not_enough`, `proposition_2_16_instance`, `boxMixture_represents` |
| p. 28 | independent shocks and a common shock: as correlated as we want | `claim_2_4_common_shock`, `claim_2_4_covariance`, `claim_2_4_common_shock_instance` |
| p. 28 | Proposition 2.17 (false as printed; corrected) | `proposition_2_17`, `proposition_2_17_iff`, `proposition_2_17_random_utility`, `proposition_2_17_printed_false`, `IsSmooth.add_independent` |
| p. 28 | better identification with i.i.d. shocks or attributes | not formalised here: announcement of Chapters 3 and 10 |
