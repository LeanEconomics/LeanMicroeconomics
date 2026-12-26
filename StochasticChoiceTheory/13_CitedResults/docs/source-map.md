# Source map: Random beliefs and learning (Section 5.3), and open cited results

Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025), Section 5.3 (pp. 74-79). Lean names are relative to `Strzalecki.CitedResults`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 5.3: Random tastes versus random beliefs

| Source | Claim | Lean |
| --- | --- | --- |
| p. 74 | With state-dependent utility the belief is not identified | `claim_5_3_no_identification` |
| p. 74 | Random tastes and random beliefs give the same behavior (Proposition 5.4) | proved in `Strzalecki.BayesianChoice.proposition_5_4` |
| p. 74 | The debate about state independence | not formalised: verbal |

## Section 5.3.1: Deterministic choice

| Source | Claim | Lean |
| --- | --- | --- |
| p. 74 | Acts, constant acts, Anscombe-Aumann representation | `Act`, `constAct`, `aaValue`, `aaValue_const`, `AAPrefRep` |
| p. 74, fn. 8 | Origin of the exposition | not formalised: reference |
| p. 75 | Mixtures of acts; `U` is linear in mixtures | `mixAct`, `claim_5_3_linear` |
| p. 75, Ax. 5.11 | Independence | `ActIndependence`, `AAPrefRep.independence` |
| p. 75 | Independence only gives a state-dependent representation | the step `Kreps.ChoiceUnderUncertainty.proposition_5_11` in the proof of `exists_aaPrefRep` |
| p. 75, Ax. 5.12 | Monotonicity | `ActMonotonicity`, `AAPrefRep.monotonicity` |
| p. 75, Ax. 5.13 | Mixture Continuity | `ActMixtureContinuousPref`, `AAPrefRep.mixtureContinuous` |
| p. 75 | Archimedean continuity as an alternative | `ActArchimedean`, `ActMixtureContinuousPref.archimedean`, `theorem_5_14_archimedean` |
| p. 75, Thm. 5.14 | Anscombe-Aumann theorem | `theorem_5_14`, `theorem_5_14_instance` |
| p. 75, Thm. 5.14 | Uniqueness of the probability, cardinal uniqueness of the utility | `theorem_5_14_unique` |

## Section 5.3.2: Stochastic choice and learning

| Source | Claim | Lean |
| --- | --- | --- |
| p. 75, fn. 9 | Without acts, state-independent utility gives deterministic choice | `footnote_9` |
| p. 76, Def. 5.15 | Anscombe-Aumann representation as printed | `AARepPrinted`; empty with three prizes: `definition_5_15_printed_false`; with two prizes: `exists_aaRepPrinted`, `definition_5_15_instance` |
| p. 76, Def. 5.15 | Representation with our convention on ties | `AARep` (modulo ties), `AATieRep` (with a tie-breaker), `IsTieBreaker`, `AATieRep.aaRep`, `exists_aaTieRep`, `exists_aaRep` |
| p. 76 | The treatment of ties in Lu (2016) | not formalised: only cited in the book |
| p. 76 | Axioms 4.14, 4.15, 4.16 and 4.18 for acts | `ActLinearity`, `ActExtremeness`, `ActContinuity`, `ActMixtureContinuity`, `ActContinuity.mixture` |
| p. 76 | A representation satisfies Regularity and the axioms of Gul and Pesendorfer | `AATieRep.regularity`, `AATieRep.linearity`, `AATieRep.extremeness`, `AATieRep.mixtureContinuity`, `AARepPrinted.continuity` |
| p. 76 | These axioms lead to a random linear utility `∑ s, u_s(f(s))` | `claim_5_3_random_linear`; countably additive modulo ties: `exists_normalized_measure` |
| p. 76 | They are not enough | `claim_5_3_needs_5_16`, `claim_5_3_needs_5_17` |
| p. 76, Ax. 5.16 | A best act in every state is chosen | `constMenu`, `StateDominance`, `AATieRep.dominance` |
| p. 76, Ax. 5.17 | Choice between constant acts is deterministic | `DeterministicTastes`, `AATieRep.tastes` |
| p. 76, Thm. 5.18 | Lu's theorem as printed | `theorem_5_18_printed`, `theorem_5_18_printed_unique`, `luAxiomsPrinted_instance`; no content with three prizes: `theorem_5_18_printed_empty` |
| p. 76, Thm. 5.18 | Lu's theorem with our convention on ties | `theorem_5_18`; sufficiency: `theorem_5_18_sufficiency`; necessity: `theorem_5_18_necessity`, `exists_tieBreaker` |
| p. 76, Thm. 5.18 | Uniqueness of `μ` and `v`, for every convention on ties | `theorem_5_18_unique`, `theorem_5_18_affine` |
| p. 76 | Lu (2019): identification of the prior with state-dependent utility | not formalised: only cited in the book |

## Section 5.3.3: An extension to state-dependent stochastic choice

| Source | Claim | Lean |
| --- | --- | --- |
| p. 77, Ax. 5.19 | State-Independence of Tastes | `StateSCF`, `StateIndependentTastes`, `StateIndependentTastes.common_utility` |
| p. 77, Cond. 5.20 | Bayes Consistency | `BayesConsistent`; it is necessary: `condition_5_20_necessary` |
| p. 77, Prop. 5.21 | Existence of an experiment and a utility | `BayesActRep`, `proposition_5_21`, `proposition_5_21_rep` |
| p. 77, Prop. 5.21 | The hypotheses are satisfied by every experiment | `proposition_5_21_converse`, `exists_bayesActRep` |
| p. 77 | Relaxing rational expectations; Duraj (2018) | not formalised: verbal |

## Section 5.3.4: Comparative statics

| Source | Claim | Lean |
| --- | --- | --- |
| p. 78 | Normal-Normal model: the correct choice has a probability that increases to one as `σ → 0` | `claim_5_3_less_noise`, `claim_5_3_no_noise`; the formula is `Strzalecki.BayesianChoice.claim_5_2_thurstone` |
| p. 78 | The average choice is half-half | `claim_5_3_average_choice` |
| p. 78, Ex. 5.22, Table 5.1 | Average choice probabilities `(.5, .5)` and `(.98, .02)` | `priorExample`, `payoffExample`, `partitionExperiment`, `averageStrict`, `example_5_22` |
| p. 78 | More informative distributions over posteriors | `MoreInformative`; for finite support: `moreInformative_iff_isDilation` |
| pp. 78-79 | The best and the worst act can be chosen constant | `claim_5_3_best_act` |
| p. 79 | The test act has the utility `1 - α` | `testAct`, `claim_5_3_test_act` |
| p. 79 | The test function is increasing from `[0, 1]` to itself and, modulo ties, a distribution function | `testFunction`, `claim_5_3_test_monotone`, `AARep.testFunction_bounds`, `AARep.integral_testFunction` |
| p. 79 | "More random" | corrected: `MoreRandom`; as printed: `MoreRandomPrinted` |
| p. 79, Thm. 5.23 | More random iff more informative | corrected: `theorem_5_23`, `theorem_5_23_printed_reversed`, `theorem_5_23_printed_false` |
| p. 79, Thm. 5.23 | The hypothesis of equal means | not needed: `theorem_5_23_mean` |
| p. 79, Ex. 5.24 | The lender approves iff `q(0) ≥ 1 - α`; approval probability | `approveAct`, `declineAct`, `example_5_24_threshold`, `example_5_24` |
| p. 79, Ex. 5.24 | Varying `α` uncovers the distribution `μ` | `example_5_24_identification` |
| p. 79 | Comparison of two lenders | not formalised: verbal; see `theorem_5_23` |
| pp. 79-80, Ex. 5.25 | Menu-dependent signals (Section 5.4) | proved in `Strzalecki.BayesianChoice.example_5_25` |

## Results that are cited from papers and remain open

The book states these results without a proof, and mostly without all the definitions that a precise
statement needs. They are listed here in one place. No statement of them is assumed anywhere.

| Source | Claim | Lean |
| --- | --- | --- |
| p. 105, Thm. 7.13 (Frick, Iijima and Strzalecki 2019) | Characterization of dynamic random expected utility with finite support | OPEN: needs the paper; see `../08_DynamicChoice` |
| p. 105, Thm. 7.14 (Chambers, Masatlioglu and Turansick 2021) | Characterization of dynamic random expected utility | OPEN: needs the paper; see `../08_DynamicChoice` |
| p. 110 (Frick, Iijima and Strzalecki 2019) | Characterization on decision trees | OPEN: rests on Theorem 7.13 |
| p. 131, Thm. 9.11 (Fudenberg, Strack and Strzalecki 2018) | Every boundary is optimal for some cost function | OPEN: the conditions on the boundary are not stated in the book; see `../10_ResponseTimes` |
| pp. 161-162 (Fudenberg and Strzalecki 2015) | The axioms characterize dynamic logit | OPEN: only necessity is proved, in `../12_ConsiderationDynamic` |
