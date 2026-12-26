# Source map: Indifference, frequencies, evidence and states (Chapters 4, 5, 6 and 12)

Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008), Chapters 4 (pp. 23-30), 5 (pp. 31-55), 6 without Section 6.3.3 (pp. 56-73) and 12 (pp. 162-175). Lean names are relative to `Gilboa.StatesEvidence`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Chapter 4: The Principle of Indifference (pp. 23-30)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 23 | `n` outcomes, none more likely than another, get probability `1/n` | `AssignedByIndifference`, `claim_4_indifference` |
| p. 23 | "Two consecutive heads" gets 50% from the cells "yes, no" | `claim_4_two_heads_half` |
| p. 23 | The same argument applies to any two outcomes of the tosses | `claim_4_same_argument_for_each_outcome` |
| p. 23 | The structure of the problem makes three outcomes more likely than one | `claim_4_three_outcomes_more_likely_than_one` |
| p. 23 | Rain: 1/2 with two cells, 1/3 with three | `claim_4_rain` |
| p. 23 | Partitions give an event practically any desired probability | `claim_4_any_rational_probability`, `claim_4_practically_any_probability`, `claim_4_never_irrational` |
| p. 24 | A state is a truth function on the sentences of a language | Not formalised: verbal description; the state space used is `ℕ → Bool` |
| p. 24 | There is at most a continuum of states | `claim_4_1_1_continuum` |
| p. 24 | Binary expansions map the states onto `[0, 1]`, one-to-one except at binary rationals | `binaryValue`, `claim_4_1_1_two_expansions`, `claim_4_1_1_injective_off_countable`, `claim_4_1_1_range` |
| p. 24 | `0.0111... = 0.1000... = 1/2` | `claim_4_1_1_one_half` |
| p. 24 | The map into the Cantor set | `claim_4_1_1_cantor` |
| p. 25 | `X` and `X²` are in a one-to-one relationship but cannot both be uniform | `claim_4_1_2_square`, `claim_4_1_2_square_law` |
| p. 25 | `X^a` and `X^b` are in a one-to-one relationship; at most one is uniform, and each could be | `claim_4_1_2_one_to_one`, `claim_4_1_2_at_most_one_uniform`, `claim_4_1_2_each_can_be_uniform`, `claim_4_1_2_increasing_change` |
| Fn. 8, p. 25 | Bertrand's chord: three uniform choices, three answers (1/3, 1/2, 1/4) | `claim_4_bertrand_endpoints`, `claim_4_bertrand_distance`, `claim_4_bertrand_midpoint` |
| p. 25 | For `p` in `(0, 1)` each sequence of tosses has probability zero | `claim_4_1_2_singleton`, `claim_4_1_2_singleton_at_one` |
| p. 25 | The tosses induce a measure on `[0, 1]`, which is Lebesgue measure for `p = .5` | `coinMeasure`, `coinValueMeasure`, `claim_4_1_2_cylinder`, `claim_4_1_2_dyadic`, `claim_4_1_2_lebesgue` |
| p. 26 | `[0, .5)` and `[.25, .5)` have probabilities .5 and .25 for `p = .5`, and .7 and .21 for `p = .3` | `claim_4_1_2_two_intervals`, `claim_4_1_2_three_tenths` |
| p. 26 | `λ_p (A_p) = 1` | `frequencySet`, `claim_4_1_2_law_of_large_numbers`, `claim_4_1_2_concentrated` |
| p. 26 | `A_p` and `A_q` are disjoint | `claim_4_1_2_disjoint_sequences`, `claim_4_1_2_disjoint` (corrected), `claim_4_1_2_disjoint_printed_false`, `claim_4_1_2_zero_inter_one` |
| p. 26 | A continuum of measures, pairwise incompatible | `claim_4_1_2_continuum_of_measures`, `claim_4_1_2_mutually_singular` |
| p. 26 | `λ_p (A_q) = 0`, so no evidence moves a believer in `p` to `q` | `claim_4_1_2_other_frequencies`, `claim_4_1_2_irreversible` |
| pp. 26-27 | Conclusion | Not formalised: verbal summary |
| pp. 27-28 | Symmetric probabilities are equal; a universe with a proposition and its negation gives 1/2 | `claim_4_2_1_symmetry`, `claim_4_2_1_negation` |
| p. 28 | The rotation by 180 degrees is the only one, except the identity, that is its own inverse | `claim_4_2_1_half_turn` |
| p. 29 | A fair wheel with numbers 1-36 gives odd numbers 50% | `claim_4_2_2_fair_wheel` |
| p. 29 | With a density of bounded derivative the odd holes tend to 50% | `claim_4_2_2_bounded_derivative` (with a rate), `claim_4_2_2_odd_holes_tendsto` (any integrable density) |
| p. 29 | Two agents with different beliefs agree in the limit | `claim_4_2_2_agents_agree` |
| p. 29 | A smooth distribution of the number of rotations gives heads about 50% | `claim_4_2_2_rotations`, `claim_4_2_2_large_numbers_not_enough` |
| pp. 29-30 | Cards, computer clocks; other examples of the principle | Not formalised: verbal |

## Chapter 5: Relative Frequencies (pp. 31-55)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 31 | The laws of large numbers | `claim_5_1_strong_law`, `claim_5_1_weak_law` |
| pp. 31-32 | The relative frequency of an event converges to its probability | `relativeFrequency`, `claim_5_1_relative_frequency` |
| p. 32 | The central limit theorem gives the approximate distribution of the average | `claim_5_1_central_limit` |
| p. 32 | The proximity of the observed and the true frequency can be quantified | `claim_5_1_error_bound` |
| p. 32 | With 10,000 cars and probability 1%, about 100 thefts are expected | `claim_5_1_expected_count`, `claim_5_1_ten_thousand_cars` |
| p. 32 | The law of large numbers cannot define probability | Not formalised: an argument about definitions |
| p. 33 | A coin that is random for 1,000,000 tosses and then always lands heads: no procedure on the first tosses warns us | `claim_5_2_1_no_warning`, `claim_5_2_1_coin_changes` |
| pp. 33, 41 (i) | Induction has no logical justification | `claim_5_2_4_no_justification` |
| p. 35 | Emeralds found green up to `T` are all grue; green and grue differ after `T` | `green`, `blue`, `grue`, `bleen`, `claim_5_2_2_same_data` |
| p. 35 | The primitives of the language decide which predicate is simple | `claim_5_2_2_primitives` |
| p. 36 | Occam and Wittgenstein on simplicity | Not formalised: verbal |
| p. 37, fn. 14 | Sequences generated by finite automata | `GeneratedByAutomaton`, `claim_5_2_3_automaton_iff_periodic` |
| p. 37 | `0000...` and `010101...` are described by finite automata; `010011000111...` is not | `claim_5_2_3_simple_patterns_automata`, `claim_5_2_3_blocks_not_automaton` |
| pp. 37-38 | The printed beginnings of the sequences | `claim_5_2_3_printed_prefixes` |
| p. 37 | Kolmogorov complexity: the length of a shortest description | `DescriptionLanguage`, `complexity`, `claim_5_2_3_shortest_program` |
| p. 37 | There is always a machine that writes the sequence digit by digit | `claim_5_2_3_write_it_out` |
| pp. 37-38 | Some sequences have no shorter description | `claim_5_2_3_random_strings_exist`, `claim_5_2_3_finitely_many_simple` |
| p. 38 | Turing machines and PASCAL are equivalent; Church's thesis | Not formalised: the first concerns informal languages (partial recursive functions are used here), the second is not a mathematical statement |
| p. 38 | Any algorithmic pattern has a short program; the four sequences, with the primes | `claim_5_2_3_patterns_are_simple`, `claim_5_2_3_short_programs`, `claim_5_2_3_infinite_sequences` |
| p. 38 | Solomonoff's model of theory selection; understanding a poem | Not formalised: verbal |
| p. 39 | The simplest theory depends on the language | `claim_5_2_3_any_order`, `claim_5_2_3_either_simpler` |
| p. 39 | Counting the bits of constants, and the alternative | Not formalised: verbal |
| p. 40 | A compiler of length `c` raises the complexity by at most `c` | `ProgrammingLanguage`, `IsCompiler`, `claim_5_2_3_compiler` (corrected), `claim_5_2_3_compiler_printed_false`, `claim_5_2_3_universal_programming_language` |
| p. 40 | For two languages the complexities differ by at most a constant | `claim_5_2_3_two_compilers`, `IsUniversalLanguage`, `claim_5_2_3_invariance`, `claim_5_2_3_universal_languages_agree` |
| p. 40 | For two given theories some language ranks them either way | `claim_5_2_3_either_simpler`, `claim_5_2_3_any_order` |
| p. 40 | A theory sufficiently simpler in one language is simpler in the other | `claim_5_2_3_sufficiently_simpler` |
| Addition | Complexity is not a computable function | `claim_5_2_3_not_computable` |
| p. 41 (ii) | Many theories fit the same past | `claim_5_2_4_continuum_of_theories` |
| p. 42 | `01` has the two natural continuations `0111...` and `0101...` | `claim_5_2_4_two_continuations` |
| p. 42 | For random data many equally complex theories are the simplest ones | Not formalised: stated without a definition of random data |
| pp. 43-44, (1)-(4) | Green, grue, blue and bleen as functions | `green`, `grue`, `blue`, `bleen` |
| p. 44, (5) | Grue and bleen in terms of green and blue | `formula_5` |
| p. 44, (6) | Green and blue in terms of grue and bleen | `formula_6` |
| p. 44 | (5) is just as complex as (6) | `recolour`, `claim_5_2_4_symmetry`, `claim_5_2_4_equally_complex`, `twoNameLanguage_equivariant` |
| Fn. 19, p. 43 | In every language grue is more complex than green for all large `T` | `claim_5_2_4_grue_more_complex`, `claim_5_2_4_grue_more_complex_universal` |
| pp. 35, 40, 45 | For a given `T` a language can favour grue | `claim_5_2_4_language_favouring_grue` |
| p. 45 | Values can be defined by `x = f(1)`, `y = 1 - f(1)` | `claim_5_2_4_values_by_variables` |
| pp. 45-49 | Whether values should have names; the evolution of colour words | Not formalised: verbal |
| p. 50 | A random nature gives every prediction the same chance | `claim_5_2_5_random_nature`, `claim_5_2_5_random_given_past` |
| p. 50 | A simple nature rewards the preference for simplicity, which weakly dominates | `claim_5_2_5_simple_nature`, `claim_5_2_5_weak_dominance` |
| Fn. 20, p. 50 | The model of Gilboa and Samuelson | Not formalised: only cited |
| Fn. 21, p. 50 | A random pattern is likely to be complex, but given the past there is no bias | `claim_5_2_5_random_is_complex`, `claim_5_2_5_random_given_past` |
| Fn. 22, p. 51 | `n` observations are explained perfectly by `n - 1` random variables (and a constant) | `claim_5_2_5_overfitting` |
| pp. 51-52 | Which examples suit the frequentist approach | Not formalised: verbal |
| pp. 52-54 | The probability depends on the database chosen | `claim_5_3_reference_class` |
| pp. 53-54 | Insisting on identical patients empties the database | `claim_5_3_identical_patients` |
| pp. 54-55 | Causal independence of patients, not of wars | Not formalised: verbal |

## Sections 6.1 and 6.2: Linda, Pascal's wager (pp. 56-60)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 57 | (h) cannot be more likely than (f) or (c) | `claim_6_1_linda`, `claim_6_1_linda_strict` |
| p. 57 | The other descriptions cannot be ranked by logic; the heuristic | Not formalised: verbal |
| Fn. 26, p. 57 | More conjunctions can only lower the probability | `claim_6_1_more_details` |
| p. 58 | (f) read as "not active in a feminist movement" | `claim_6_1_linda_other_reading` |
| p. 58 | Pascal's matrix; believing is better for every positive probability | `pascalPayoff`, `wagerValue`, `claim_6_2_wager`, `claim_6_2_zero_probability` |
| Fn. 27, p. 58 | The payoff `-∞` is not needed | `claim_6_2_no_punishment_needed` |
| p. 59 | Without a cost believing is weakly dominant | `claim_6_2_weakly_dominant` |
| p. 59 | The infinite payoff outweighs any finite cost | `claim_6_2_wager`, `claim_6_2_finite_reward` |
| pp. 59-60 | The argument for every probability in an interval | `claim_6_2_set_of_priors` |
| p. 60 | God may reward non-believers | `claim_6_2_rival_gods` |
| p. 59 | One can become a believer | Not formalised: verbal |

## Sections 6.3.1 and 6.3.2: Bayesian statistics, the gambler's fallacy (pp. 60-63)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 61 | For each `p` the average converges to `p` almost surely | `claim_4_1_2_law_of_large_numbers`, `claim_6_3_1_average_converges_to_parameter` |
| pp. 61-62 | A prior determines a unique joint measure of `p` and the observations | `bayesModel`, `claim_6_3_1_unique_joint`, `claim_6_3_1_joint_formula` |
| p. 62 | The posterior belief about `p` | `posterior`, `claim_6_3_1_posterior` |
| Fn. 31, p. 62 | The beta family is conjugate | `betaPrior`, `claim_6_3_1_beta_conjugate` |
| p. 62 | The law of large numbers does not apply when `p` is not known | `claim_6_3_2_no_constant_limit` |
| pp. 62-63 | The variables are independent only conditional on `p` | `claim_6_3_2_covariance`, `claim_6_3_2_independent_iff_known` |
| p. 63 | "Mistakes are not corrected; they are diluted" | `claim_6_3_2_diluted_not_corrected` |
| p. 63 | With a known wheel there is nothing to learn | `claim_6_3_2_known_coin` |
| p. 63 | With an unknown wheel a run of red points to a bias toward red | `successAfterRun`, `claim_6_3_2_run_raises_probability`, `claim_6_3_2_strict_learning` |
| p. 63 | Classical statistics does not say that independence is conditional | Not formalised: verbal |

## Section 6.3.4: Confidence is not probability (pp. 66-68)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 66, (7) | `[X - 1, X + 1]` covers the mean with probability 68%, for every mean | `claim_6_3_4_uniform_coverage`, `claim_6_3_4_confidence_level` |
| pp. 66-67, (8) | After `X = 3` the 68% is not the probability of `[2, 4]` | `claim_6_3_4_realized_interval`, `claim_6_3_4_any_posterior` |
| p. 67, (9) | The die: `P(Y = 3) = 1/6`, but not `P(3 = 3)` or `P(2 = 3)` | `claim_6_3_4_die` |
| p. 67 | The laws of the `t` and `F` statistics do not depend on the parameters | `claim_6_3_4_t_statistic`, `claim_6_3_4_F_statistic` |

## Section 6.3.5: Classical statistics can be ridiculous (pp. 68-69)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 68 | The interval misses in two events of probability .25 each | `claim_6_3_5_misses` |
| p. 68 | The confidence level is 50%, for every midpoint | `claim_6_3_5_confidence_level` |
| p. 68 | A miss implies that the draws are less than 0.5 apart; `0` and `0.6` are a hit for sure | `claim_6_3_5_far_apart`, `claim_6_3_5_certain_hit` |
| pp. 68-69 | Given draws at most 0.001 apart, a hit would be very lucky | `claim_6_3_5_close_draws` (probability 1/1999) |

## Section 6.3.6: Different methods for different goals (pp. 69-72)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 70 | It may be that neither hypothesis can be rejected | `claim_6_3_6_neither_rejected` |
| p. 70 | The posterior probability of guilt | `trialPrior`, `claim_6_3_6_posterior` |
| p. 70 | A prior of 100% or 0 is never moved | `claim_6_3_6_closed_mind` |
| pp. 70-71 | A gap between beliefs and official declarations | `claim_6_3_6_belief_and_declaration` |
| pp. 69-72 | The goals of the two kinds of statistics; the drug; scientific research | Not formalised: verbal |

## Section 12.1: Causality (pp. 162-166)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 162-163 | The matrix with two states; Greedy dominates | `boxMoney`, `claim_12_1_1_dominance` |
| p. 163 | A Bayesian never updates a zero probability to a positive one | `Prior.claim_12_1_2_zero_stays_zero` |
| p. 164 | States are functions from acts to outcomes: `4² = 16`, or four with two outcomes | `CausalState`, `claim_12_1_2_number_of_states` |
| p. 164 | The first analysis had only the states `(1,1)` and `(0,0)` | `claim_12_1_2_first_model` |
| p. 164 | The matrix with four states | `causalMoney`, `claim_12_1_2_matrix` |
| p. 165 | There is no dominance: in `(0,1)` modesty pays | `claim_12_1_2_no_dominance`, `claim_12_1_2_when_modest` |
| p. 165 | If the state is selected once, only `(0,1)` is consistent with the data | `claim_12_1_2_only_consistent_state`, `claim_12_1_2_posterior_one` |
| p. 165 | If the state is drawn for each player, `(0,1)` has a high likelihood | `dataLikelihood`, `claim_12_1_2_maximum_likelihood` |
| p. 165 | One inequality does not determine a probability in a simplex of dimension 3 | `claim_12_1_3_not_unique` |
| pp. 165-166 | 16 conceivable acts, 120 pairs, one observable comparison | `claim_12_1_3_conceivable_acts` |
| p. 166 | The explosion of the cardinality, also for infinite sets | `actualAct`, `claim_12_1_3_explosion` |
| p. 166 | Choices between conceivable acts cannot be observed | Not formalised: verbal |

## Section 12.2: Hempel's paradox of confirmation (pp. 166-172)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 166 | One counterexample refutes the rule | `claim_12_2_1_refutation` |
| p. 166 | The more ravens are tested, the stronger the belief | `claim_12_2_1_more_tests` |
| pp. 166-168 | The events `C_i` and `C`; the rule is equivalent to its contrapositive | `confirmsRule`, `ravenRule`, `claim_12_2_2_contrapositive` |
| p. 168 | `P(C given C_i) = P(C) / P(C_i) ≥ P(C)`, strict only if `P(C_i) < 1` | `claim_12_2_3_confirmation`, `claim_12_2_3_consequence` |
| pp. 168-169 | The red herring: no change of belief | `claim_12_2_4_red_herring` |
| p. 169 | Testing the same raven again | `updatedPrior`, `claim_12_2_4_same_raven_again` |
| p. 169 | The ornithologist: testing non-black birds can be informative | `claim_12_2_4_ornithologist` |
| p. 170 | Good's variation: 16 states and the table | `goodPrior`, `claim_12_2_5_table` |
| pp. 170-171 | The probabilities 1/2, 2/3, 0 and 0 | `claim_12_2_5_good` |
| Fn. 91, p. 170 | The example does not need a vacuous rule | `goodPriorThree`, `claim_12_2_5_not_vacuous` |
| pp. 171-172 | Bayesian updating violates Hempel's axiom, and why | `claim_12_2_6_hempel_axiom_fails`, `claim_12_2_6_decomposition` |
| p. 172 | Hempel's conditions have unreasonable consequences | Not formalised: only cited (Goodman, 1954) |

## Section 12.3: Monty Hall (pp. 172-175)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 172 | Switching wins with probability 2/3, not switching with 1/3 | `claim_12_3_switching` |
| Fn. 92, p. 172 | The value of the zero-sum game is 1/3 | `montyGame`, `claim_12_3_game_value`, `claim_12_3_game_other_strategies` |
| p. 173 | 100 doors: likelihoods 1 and 1/99 | `manyDoors`, `claim_12_3_many_doors`, `claim_12_3_hundred_doors` |
| p. 173 | In the model with three states crossing out B gives 1/2 | `claim_12_3_wrong_model` |
| p. 174 | The matrix with nine states and its marginals | `montyMatrix`, `montyPrior`, `claim_12_3_marginals`, `claim_12_3_random_moderator` |
| p. 174 | The only freedom is the choice between B and C when the prize is behind A | `claim_12_3_only_freedom` |
| p. 174 | "Not behind B" gives 1/2; "B was opened" gives 1/3 and 2/3 | `claim_12_3_conditional`, `claim_12_3_random_moderator` |
| p. 175 | The matrix for any rule; the conditional probabilities depend on the door | `claim_12_3_conditional`, `claim_12_3_marginals` |
| p. 175 | The rule that always opens B: no reason to switch, or a sure prize | `claim_12_3_extreme_rule` |
| p. 175 | 2/3 is the expected conditional probability | `claim_12_3_displayed_identity` |
