# Source map: Response times (Chapter 9)

Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025), Chapter 9 (pp. 120-138) and Appendix A.9 (p. 174). Lean names are relative to `Strzalecki.ResponseTimes`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 9.4: the drift-diffusion model (pp. 126-128)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 121 | joint distribution of choice and time, `ρ_t`, its marginals | `timeLaw`, `choiceLaw`, `choiceAt`, `IsChoiceGiven`, `isChoiceGiven_choiceAt`, `isChoiceGiven_iff` |
| Definition 9.4, p. 124 | accuracy at time `t` | `accuracy` (definition only; used for 9.7) |
| Equation (9.5), p. 126 | `M t = t δ + σ B t`, with law `N(t δ, t σ²)` | `ddmSignal`, `claim_9_4_signal_law` |
| Definition 9.6, p. 126 | DDM representation | `IsDDM`, `InducedBy`; exists and is unique: `isDDM_exists` |
| p. 127 | link to the Wald model: `DDM(η, σ, b)` and `DDM(-η, σ, b)` | `claim_9_4_wald_link` (the two distributions are mirror images) |
| p. 127 | Definition 9.6 is vacuous for a general process | `claim_9_4_vacuous` |
| Theorem 9.7, p. 127 | gambler's ruin: uniqueness, product measure, choice probability, mean time | `theorem_9_7`; parts `theorem_9_7_unique`, `theorem_9_7_product`, `theorem_9_7_choice`, `theorem_9_7_mean` |
| p. 127 | value of the mean time at `δ = 0` (not in the book) | `theorem_9_7`, `claim_9_4_mean_time_limit` |
| p. 127 | the chronometric function is decreasing in the size of `δ` | `claim_9_4_chronometric` (strict) |
| p. 127 | constant accuracy | `claim_9_4_constant_accuracy` |
| p. 127, Figure 9.2 | psychometric function flat where the chronometric one is steep and vice versa | not formalised (a reading of a figure); `claim_9_4_large_drift` shows that both are flat for large drifts, see corrections |
| Footnote 12, p. 127 | Fourier series for the distribution of `τ` | not formalised (cited) |
| p. 128 | DDM applied to choice tasks, `δ = v x - v y` | `claim_9_4_choice_tasks` |
| p. 128 | inconsistency with rational expectations | not formalised (verbal) |

## Section 9.5: time-dependent DDM (pp. 128-129)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 9.8, p. 128 | time-dependent DDM representation | `IsDDMPlus`; existence `isDDMPlus_exists`, `isDDMPlus_exists_of_hits`; uniqueness `isDDMPlus_unique` |
| Definition 9.8, p. 128 | the boundary need not be reached | `definition_9_8_no_distribution` |
| p. 129 | the chronometric function is decreasing in the size of `δ` | `claim_9_5_time_dominance` (all survival probabilities), `claim_9_5_chronometric` (weak, mean in `[0, ∞]`) |
| Theorem 9.9, p. 129 | `ρ_t` is logit in `δ b t / σ²` | `theorem_9_9`, `theorem_9_9_conditional` (continuous boundary) |
| Theorem 9.9, p. 129 | false for a boundary with a jump | `theorem_9_9_printed_false`, `theorem_9_9_undefined_choice` |
| p. 129 | a decreasing boundary gives decreasing accuracy | `corollary_9_9_decreasing_accuracy` |
| Footnote 14, p. 129 | the event of not having crossed before does not matter, by symmetry | the argument of `theorem_9_9` |

## Section 9.6: the Chernoff model (pp. 129-131)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 129 | the model: normal prior, two diffusion signals, linear cost | `IsChernoffModel`, `signal`, `IsPolicy`, `policyValue`; exists: `exists_chernoffModel` |
| Formula (9.6), p. 129 | the posterior | `formula_9_6`, `postVar_inv`, `IsChernoffModel.condExp_utility` |
| p. 130 | the posterior precision is deterministic and linear in time | `postVar_inv` |
| Proposition 9.10, p. 130 | the optimal time is the first time at which `μ t` reaches a decreasing boundary; with equal prior means also a boundary for the net signal | `proposition_9_10`, `chernoff_optimal`; main steps `stopLevel_optimal`, `isLearningProcess_postDiff`, `isLearningCurve_diffVar` |
| Proposition 9.10, p. 130 | almost sure uniqueness of the optimal time | OPEN (implicit in the notation `τ*`); see corrections |
| p. 130 | the net signal is sufficient for the decision, not so with discounting | first half for equal prior means: `proposition_9_10`; the rest not formalised (verbal) |
| p. 130 | the option value of waiting is decreasing in time | `antitone_stopLevel`, `Waiting.mono` |
| p. 130 | `b` is decreasing for some parameter values and hump-shaped for others | not formalised (cited, no parameter values given) |
| p. 130 | accuracy is decreasing in expectation | not formalised (cited, not defined in the text) |
| p. 130 | the model for perception tasks | not formalised (verbal, numerical work cited) |
| Footnote 15, p. 130 | Chernoff's regret formulation is equivalent | `claim_9_6_regret` |
| Theorem 9.11, p. 131 | any boundary is optimal for some cost function | belongs to project 13 |
| Remark 9.12, p. 131 | more time is spent on problems that do not matter | the mathematical part is `claim_9_4_chronometric`, `claim_9_4_choice_tasks`, `claim_9_5_chronometric`; the rest is verbal |

## Section 9.7: other models from psychology, continuous time (pp. 131-138)

| Source | Claim | Lean |
| --- | --- | --- |
| Section 9.7.1, p. 131 | full DDM, a mixture of DDMs | not formalised (described, no result stated) |
| Section 9.7, p. 133 | Ornstein-Uhlenbeck and other integrator models | not formalised (equations described, no result stated) |

## 9.1 New variable and new questions (pp. 120-121)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 120 | stylized facts: difficult problems take longer, fast decisions are more accurate | not formalised: empirical |
| pp. 120-121 | speed-accuracy trade-off: if stopping at `t` is forced, accuracy is increasing in `t` | `claim_9_1_forced_accuracy` (any states, messages and finite menu; nondecreasing), `claim_9_3_accuracy_symmetric` (strictly, Wald model) |
| p. 121 | with endogenous stopping and a decreasing boundary, observed accuracy is decreasing | not formalised here: verbal, no model stated; see Section 9.5 |
| p. 121 | Wald's model: the optimal boundary is constant | `theorem_9_5`, `claim_9_3_constant_boundary` |
| p. 121 | Wald's model: fast choices are as good as slow ones | `claim_9_1_wald_accuracy` (discrete time: the same lower bound `e^k / (1 + e^k)` at every time); equality holds in continuous time, Theorem 9.7 |
| p. 121 | with other priors the optimal boundary depends on time | not formalised here: see Section 9.6 |
| p. 121 | Remark 9.1 | not formalised: verbal |
| p. 121 | Remark 9.2 | not formalised: verbal, cited literature |

## 9.2 Optimal stopping (pp. 122-124)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 122 | joint distribution `ρ` of choice and time, its marginals and `ρ_t` | `timeLaw`, `choiceLaw`, `choiceAt`, `IsChoiceGiven`, `isChoiceGiven_iff`, `choiceAt_of_timeLaw_ne_zero` |
| p. 122, fn 3 | two ways to obtain the data | not formalised: verbal |
| pp. 122-123 | states, messages, histories, dynamic experiment | `messageFiltration`, `history`, `iidExperiment`, `iidLaw` |
| p. 123 | conditional expected utility `U_t(x)` | `condUtility` |
| p. 123 | choice function `χ_t` | `IsChoiceRule`, `exists_choiceRule` (existence in the Wald model) |
| p. 123, fn 5 | ties have probability zero in the parametric model | `claim_9_2_no_ties` (Wald model, after at least one message) |
| p. 123 | exogenous stopping: `τ` is independent of the messages | `claim_9_2_exogenous` |
| p. 123 | Definition 9.3 | `IsStoppingMap`, `definition_9_3` (equivalence with stopping times of the filtration) |
| p. 123, fn 6 | when the collections `Σ^t` define a stopping time | `footnote_6`, `footnote_6_finite`, `footnote_6_printed_false` |
| p. 123 | observed distribution `ρ^s` and `ρ^s_t` | `observedLaw`, `observedLaw_singleton` |
| p. 124 | stopping problem (9.1) | `expectedCost`, `stoppingObjective`, `IsAdmissible`, `IsOptimalStopping` |
| p. 124, fn 7 | the version with discounting | not formalised: mentioned and set aside in the book |
| p. 124 | Definition 9.4, correct choice and accuracy | `IsCorrect`, `isCorrect_matchUtility`, `accuracy`, `observedLaw_accuracy` |
| p. 124 | the correct choice is revealed by the modal choice | `claim_9_2_modal_choice` (forced choice in the Wald model with a symmetric prior) |
| p. 124, fn 8 | elicited ratings as a proxy for the utility | not formalised: empirical |

## 9.3 Wald model (pp. 125-126)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 125 | the Wald model | `matchUtility`, `normalPair`, `waldLaw`, `messageLaw_normalPair`, `cumSignal` |
| p. 125 | the running sum is sufficient | `claim_9_3_sufficient` |
| p. 125 | the running sum is a random walk with drift `η` or `-η` | `cumSignal_law` (its Normal law in each state) |
| p. 125 | formula (9.2) | `formula_9_2_sum` (given the running sum), `formula_9_2` (given the whole history), `waldLogOdds`, `logOdds_eq` |
| p. 125 | the agent chooses `ℓ` iff the running sum exceeds `w` | `half_lt_belief_iff` |
| p. 125 | probability of choosing `ℓ` in the state `ℓ` at a forced time (denominator misprinted) | `forcedAccuracy`, `claim_9_3_forced_choice`, `claim_9_3_forced_choice_printed_false` |
| p. 125 | with a symmetric prior this probability is increasing in `t` | `claim_9_3_accuracy_symmetric` |
| p. 125, fn 9 | it is not monotone if `ℓ` is initially more likely | `footnote_9`, `footnote_9_time_zero` |
| p. 125 | Theorem 9.5, (9.3) (false as printed for large costs) | `theorem_9_5`, `theorem_9_5_unique`, `theorem_9_5_small_cost`, `theorem_9_5_printed_false` |
| p. 125 | Theorem 9.5, (9.4), symmetric prior | `theorem_9_5_symmetric`, `theorem_9_5_small_cost`, `theorem_9_5_printed_false` |
| p. 126, fn 10 | the boundary for beliefs is constant for all i.i.d. messages and linear costs | `claim_9_3_constant_boundary` (two thresholds), `claim_9_3_symmetric_boundary` (one threshold, symmetric messages), `wald_optimal`, `wald_optimal_unique` |
| p. 126 | with two states a running sum of zero is pure noise | `claim_9_3_zero_signal` |
| p. 126 | with more states a running sum near zero carries information | `claim_9_3_three_states` (a third state with drift zero, running sum exactly zero) |
| p. 126 | with more states the agent may want to stop at a running sum near zero | not formalised here: see Section 9.6 |

## 9.7 Other models from psychology (pp. 131-134)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 131, 9.7.1 | the full DDM, a mixture of constant-boundary DDMs | not formalised: described without a statement |
| p. 132 | Example 9.13, law of the starting point | `example_9_13` |
| p. 132 | Example 9.13, this law depends on `T₀` | `example_9_13_depends` |
| p. 132, 9.7.2 | the attentional DDM | not formalised: survey |
| p. 132, 9.7.3 | race models: the first time that a signal reaches its boundary | `IsRaceChoice`, `raceLaw`, `poissonHitTime`, `lt_hitTime_iff`, `exists_raceChoice` |
| p. 132 | Example 9.14: `ρ` is a product measure, choice is logit, time is exponential | `example_9_14`; the processes exist: `exists_poissonProcesses` |
| pp. 132-133, fn 17 | with a boundary above one accuracy is decreasing | `footnote_17`, `poissonRace`, `erlangShare_strictAntiOn` |
| pp. 132-133, fn 17 | adding options reduces the reaction time | `footnote_17_more_options`, `integral_expMeasure` |
| p. 133, fn 17 | the Hick-Hyman law | not formalised: empirical |
| p. 133 | a constant boundary is not optimal with Poisson signals | not formalised: no decision problem is specified |
| p. 133 | Marley's model: a random time for each option, the first one wins | `IsRaceChoice`, `raceLaw_choiceGiven` (choice probabilities for independent times with densities) |
| p. 133 | linear accumulators have no predictive content without parametric assumptions | `claim_9_7_linear_vacuous` |
| p. 133 | choices of accumulator models come from a static ARU whose shocks may depend on `v` | `claim_9_7_static_aru` |
| p. 133, 9.7.4 | mean-reverting (leaky) models | not formalised: survey |
| pp. 133-134, 9.7.5 | recent papers in economics | not formalised: survey |

## 9.8 Dynamic attention (pp. 134-135)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 134-135 | pure stopping, pure attention, joint optimization | not formalised: survey of cited papers |

## Appendix A.9 (p. 174)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 174, A.9.1 | the sum of the processes is Poisson with intensity `∑ w x` | `calculation_A_9_1_sum` (the Poisson law at each time) |
| p. 174, A.9.1 | the stopping time is the first time that the sum reaches 1 | `calculation_A_9_1_first` |
| p. 174, A.9.1 | the stopping time is exponential, the choice probabilities have the Luce form | `calculation_A_9_1`, `exponentialRace_time`, `hitTime_law` |

There are no claims on computational complexity or on the correctness of an algorithm in the
discrete-time parts of Chapter 9.
