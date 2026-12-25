# Source map: Bayesian choice and passive learning (Chapter 5)

Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025), Chapter 5 (pp. 63-80) without Section 5.3, and Appendix A.6.4. Lean names are relative to `Strzalecki.BayesianChoice`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 5.1: The Bayesian model

| Source | Claim | Lean |
| --- | --- | --- |
| p. 62 | With arbitrary menu-dependence every `ρ` can be explained | proved in `Strzalecki.RandomUtility.claim_1_5_menu_dependent` |
| p. 62 | Prior, ex ante and interim stage, passive and active learning | not formalised: verbal; beliefs are `beliefSet` |
| p. 63, (5.1) | Experiments and Bayes' rule for finite sets | `IsExperiment`, `posterior`, `equation_5_1`, `posterior_mem`, `claim_5_1_bayes_rule`, `isPosterior_finite` |
| p. 63 | Bayes' rule for densities | `isPosterior_of_density`, `density_posterior` |
| p. 63, fn. 2 | The posterior as a regular conditional probability: existence and uniqueness | `IsPosterior`, `exists_isPosterior`, `IsPosterior.ae_eq`, `isPosterior_iff` |
| p. 63 | Expected utility and the choice from a menu | `expectedUtility`, `menuValue`, `exists_menuValue_eq` |
| p. 63 | Interim choice probabilities, modulo ties | `claim_5_1_interim`, `tieBreakerRep_ruRep` |
| p. 64, Def. 5.1 | Bayes representation of `(ρ^s)` | `BayesRep`, `HasBayesRep` |
| p. 64 | Axioms for Definition 5.1 are not known | not formalised: open question of the author |
| p. 64 | HR example: posteriors after both messages | `hrPrior`, `hrExperiment`, `claim_5_1_hr_message`, `claim_5_1_hr_posterior_good`, `claim_5_1_hr_posterior_flop` |
| p. 64 | `b = 0.5` is uninformative, `b = 1` and `b = 0` reveal the state | `claim_5_1_hr_uninformative`, `claim_5_1_hr_perfect`, `claim_5_1_hr_inverted` |
| p. 64 | Every constant experiment is uninformative | `claim_5_1_uninformative`, `isPosterior_const` |
| p. 64, fn. 3 | Blackwell's order in the example | corrected: `footnote_3`, `footnote_3_intervals`, `footnote_3_printed_false` |
| p. 65 | Hire iff a qualified applicant is more likely than not | `hrUtility`, `claim_5_1_hr_threshold` |
| p. 65 | Hiring frequencies `b` and `1 - b`; high skill is hired more often | `claim_5_1_hr_choice` |
| p. 65 | Distributions over posteriors, in a state and on average | `IsBeliefLaw`, `stateLaw`, `inducedLaw`, `claim_5_1_average_law`, `isBeliefLaw_stateLaw`, `isBeliefLaw_inducedLaw` |
| p. 65 | These distributions in the HR example | `claim_5_1_hr_state_law`, `claim_5_1_hr_law` |
| p. 65 | Martingale property, Bayes plausibility | `claim_5_1_martingale`, `claim_5_1_martingale_sum`, `IsPosterior.martingale`, `claim_5_1_martingale_integral` |
| p. 66 | In state `s` the average posterior is closer to `s` than the prior | `claim_5_1_closer` |
| p. 66 | Every `μ` comes from a unique prior and some experiment | `claim_5_1_every_law`, `claim_5_1_prior_unique`, `claim_5_1_every_measure` |
| p. 66, fn. 5 | The experiment is not unique | `footnote_5` |
| p. 66 | Unconditional choice probabilities from `μ` | `claim_5_1_unconditional` |
| p. 66, Def. 5.2 | Distribution over posteriors | `PosteriorRep`, `HasPosteriorRep`, `claim_5_1_posteriorRep_example` |
| p. 66, Def. 5.3 | Average Bayes, rational expectations | `IsAverage`, `HasAverageBayesRep`, `HasRationalExpectationsRep` |
| p. 67 | Test of rational expectations with conditional data | not formalised: verbal |
| p. 67, Prop. 5.4 | Equivalence of (i)-(iv) for finite `X` | `proposition_5_4`, `proposition_5_4_ii_i`, `proposition_5_4_iv_i`, `proposition_5_4_i_iii`, `proposition_5_4_i_iv` |
| p. 67, proof | The averaged tie-breaker in (ii) ⇒ (iv) | `claim_5_1_unconditional`; false for state-dependent tie-breakers: `proposition_5_4_step_printed_false` |
| p. 67, fn. 7 | The posterior is a measurable function of the message | `measurable_posteriorBelief` |
| p. 68 | Average Bayes allows frequency-dependence, random utility does not | `claim_5_2_frequency`; the second part is not formalised: a random utility has no prior |
| p. 68 | Gluing messages: average posterior, same expected utility, same choices | `claim_5_1_glued_posterior`, `claim_5_1_glued_utility`, `hasBayesMenuRep_of_obedience` |
| p. 68 | Revealed posterior | `posterior` with the experiment `r s x = ρ^s(x, A)` |
| p. 68, Cond. 5.5 | Obedience | `Obedience`, `obedience_iff_max`, `obedience_iff_joint` |
| p. 68 | Tie-breakers have to be message-dependent | `claim_5_1_message_ties`, `proposition_5_6_state_ties`, `bayesMenuRep_of_common` |
| p. 69, Prop. 5.6 | Bayes representation on a fixed menu iff Obedience | `BayesMenuRep`, `HasBayesMenuRep`, `proposition_5_6`, `proposition_5_6_support`, `proposition_5_6_printed_false` |
| p. 69 | The equivalence is for a fixed menu only | `claim_5_1_menus` |
| p. 69 | Action recommendations seem to vary with the prior; knowledge of `p` and `v` in the lab | not formalised: verbal |

## Section 5.2: Examples

| Source | Claim | Lean |
| --- | --- | --- |
| p. 69, Ax. 5.7 | Accuracy | `Accurate` |
| p. 69 | Accuracy as `P(s = 1\|x = 1) ≥ P(s = 1\|x = 0)` | `claim_5_2_accurate_iff` |
| p. 70, (5.2) | The agent wants to match the state | `WeaklyMatchesState`; corrected: `MatchesState` |
| p. 70 | Threshold rule | `matchThreshold`, `claim_5_2_threshold`, `claim_5_2_obedience_iff` |
| p. 70, (5.3) | `P(s = 1\|x = 1) ≥ t > P(s = 1\|x = 0)` | corrected: `equation_5_3`, `equation_5_3_strict`, `equation_5_3_printed_false` |
| p. 70 | Accuracy is necessary and sufficient | `claim_5_2_accurate_iff_bayes` |
| p. 70, Ax. 5.8 | Strong accuracy | `StronglyAccurate`, `axiom_5_8_min_max` |
| p. 70, Prop. 5.9 | Rambachan's theorem | corrected: `proposition_5_9`, `proposition_5_9_printed_false` |
| p. 71 | Potential outcomes and pretrial release | not formalised: reference to an application |
| p. 71 | Character recognition: posterior odds | `recognitionUtility`, `density_posterior`, `recognition_posterior`, `claim_5_2_odds` |
| p. 71 | Choose `c` iff the likelihood ratio is above `(1 - p) / p` | `claim_5_2_rule`, `claim_5_2_choice_bounds`, `claim_5_2_choice` |
| p. 71 | The sets `L(k)` are nested | `claim_5_2_nested` |
| p. 71 | The probability of `c` increases in the prior | `claim_5_2_frequency` |
| p. 71 | Experimental evidence, habituation, online priors | not formalised: empirical |
| p. 72, Fig. 5.2 | ROC curve above the diagonal | `figure_5_2` |
| p. 72, Fig. 5.2 | A harder task shifts the curve toward the diagonal | not formalised: "harder" is not defined |
| p. 72 | Noisy messages about two weights, symmetric normal prior | `noiseKernel`, `noiseKernel_eq_map`, `perceptionKernel`, `heavierUtility`, `claim_5_2_model_exists` |
| p. 73 | Normal posterior with `μ₁(m)` and `σ₁²` | `posteriorMean`, `posteriorVar`, `claim_5_2_normal_posterior`, `claim_5_2_normal_ae`, `isPosterior_normalPair`, `claim_5_2_perceived_posterior` |
| p. 73 | The posterior mean is a weighted average; limits of the weights | `claim_5_2_weighted_average`, `claim_5_2_noise_to_infinity`, `claim_5_2_noise_to_zero` |
| p. 73 | The posterior mean has the law `N(μ₀, σ₀² - σ₁²)` | `claim_5_2_normal_message_law`, `claim_5_2_normal_mean_law` |
| p. 73 | Choose the object with the higher posterior mean, so the higher message | `claim_5_2_left_probability`, `claim_5_2_choice_rule_means`, `claim_5_2_choice_rule` |
| p. 73 | "This is exactly Thurstone's probit" | `claim_5_2_choice_probability`, `claim_5_2_thurstone` |
| p. 73 | S-shape and diminishing sensitivity | by `claim_5_2_thurstone` the results on Example 1.15 in `Strzalecki.RandomUtility` apply |
| p. 73 | No payoff-monotonicity, no dependence on `σ₀` | `claim_5_2_prior_independent` |
| p. 73 | A prior in favor of the left item raises its choice frequency | `claim_5_2_heavier_left` |
| p. 73 | Opting out if the posterior means are close | `claim_5_2_opt_out` |
| p. 73 | Neuronal activity | not formalised: empirical |
| p. 73, Rem. 5.10 | Noisy coding and efficient coding | not formalised: verbal |

## Section 5.3: Learning from acts over states

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 74-79, 5.11-5.24 | Anscombe-Aumann representations and Lu's model | not in this library: project `13` |

## Section 5.4: Menu-dependent signals

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 79-80, Ex. 5.25, Table 5.2 | The restaurant: fish on the menu is informative | `chefUtility`, `chefOrder`, `chefSCF`, `chefAverage`, `example_5_25` |
| p. 80, Def. 5.26 | Menu-dependent Bayes representation | corrected: `MenuBayesRep`, `HasMenuBayesRep`, `definition_5_26_finite`, `definition_5_26_printed_false` |
| p. 80, Thm. 5.27 | Necessity of acyclicity | `SureOver`, `MenuBayesRep.integral_lt`, `theorem_5_27_necessity` |
| p. 80, Thm. 5.27 | Equivalence, for finite `X` | `theorem_5_27`, `theorem_5_27_sufficiency`, `FairCoins.menuBayesRep` |
| p. 80, Thm. 5.27 | Positivity is sufficient, for every `X` | `theorem_5_27_positivity` |
| p. 80, Thm. 5.27 | The equivalence for infinite `X` | false: `theorem_5_27_printed_false` |
| pp. 80-81 | Natenzon's Bayesian probit: similarity, decoy effects, phantom alternatives | not formalised: results are cited without statements |

## Section 5.5: Other work on learning

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 81-82 | Menus correlated with the state, discounting, perception of probabilities, biases | not formalised: survey of the literature |

## Appendix A.5: Chapter 5

| Source | Claim | Lean |
| --- | --- | --- |
| p. 170, (A.3) | Bayes implies Obedience | `BayesMenuRep.integral_choice`, `BayesMenuRep.obedience_integral`, `BayesMenuRep.obedience` |
| p. 171, (A.4) | The posterior after a recommendation is an average of posteriors | `claim_5_1_glued_posterior` |
| p. 171 | Obedience implies Bayes | `hasBayesMenuRep_of_obedience` |

## Appendix A.6: Blackwell's theorem

| Source | Claim | Lean |
| --- | --- | --- |
| p. 171, A.6.1 | Proof of Proposition 6.11 | not in this library: Chapter 6, project `07` |
| p. 172, Def. A.6.1 | Garbling | `IsGarbling` |
| p. 172, Def. A.6.2 | Dilation | `IsDilation` |
| p. 172, Def. A.6.3 | Behavioral strategies and achievable payoff profiles | `IsStrategy`, `strategyPayoff`, `achievablePayoffs`, `claim_A_6_strategies_convex`, `convex_achievablePayoffs` |
| p. 172, Thm. A.6.4 (1) | Four equivalent definitions of `β ≥ β'` | `theorem_A_6_4_1` |
| p. 173, Thm. A.6.4 (2) | Three equivalent definitions of `μ ≥ μ'` | `theorem_A_6_4_2` |
| p. 173, Thm. A.6.4 (3) | One and all priors with full support | `theorem_A_6_4_3` |
| p. 173 | No information and full information | `claim_A_6_no_information`, `claim_A_6_least`, `claim_A_6_full_information`, `claim_A_6_greatest`, `claim_A_6_extremes` |
| pp. 171-173 | Theorem A.6.4 for general spaces of messages | OPEN: only finite sets of messages and finite support are treated |
