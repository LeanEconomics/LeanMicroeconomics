# Source map: Case-based beliefs and similarity-weighted frequencies (Chapters 19 and 20)

Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008), Chapters 19 and 20 (pp. 241-261). Lean names are relative to `Gilboa.CaseBased`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 19.1 Axioms and result (pp. 241-243)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 241 | databases: counter vectors with a finite sum | `Database`, `claim_19_1_finite_sum_iff` |
| p. 241 | sums and multiples of databases | `total_add`, `total_nsmul` (the operations are those of `X →₀ ℕ`) |
| p. 241 | rankings given a database, strict part | `RankingFamily`, `StrictAt` |
| p. 242 | diversified matrix | `Diversified` |
| p. 242 | A1 Order | `OrderAxiom` |
| p. 242 | A2 Combination, weak and strict | `CombinationAxiom` |
| p. 242 | the union of disjoint databases is the sum of the counter vectors | `countVector`, `countVector_apply`, `claim_19_1_union` |
| p. 243 | A3 Archimedean axiom | `ArchimedeanAxiom`, `archimedean_iff_allow_zero` |
| p. 243 | A4 Diversity, with the clause for fewer than four alternatives | `DiversityAxiom`, `ListDiversity`, `listDiversity_of_diversity`, `diversity_of_listDiversity` |
| p. 243 | formula (27) | `total`, `RepresentsRankings`, `total_eq_sum`, `strictAt_iff` |
| Theorem 10, p. 243 | A1 to A4 if and only if a diversified matrix represents the rankings; arbitrary sets | `theorem_10` |
| Theorem 10, sufficiency | step for one pair of alternatives, step for three, pasting | `pair_exists`, `triple_pairs`, `pairs_independent`, `representation_exists` |
| Theorem 10, necessity | (27) gives A1, A2, A3; A4 if and only if diversified | `claim_19_1_order`, `claim_19_1_combination`, `claim_19_1_archimedean`, `claim_19_1_diversity_iff` |
| Theorem 10, uniqueness | unique up to a positive scalar and a matrix with identical rows | `theorem_10_unique`, `pair_unique` |
| p. 243 | A4 is there by mathematical necessity | `claim_19_1_diversity_needed` |
| p. 243 | A3 is not reasonable if one observation can exclude an alternative | `claim_19_2_likelihood_zero_density` |
| p. 242, footnote 133 | rankings of sets of alternatives (Gilboa and Schmeidler, 2002) | not formalised: cited without a statement |
| p. 243 | version with sets of observations (Gilboa and Schmeidler, 2003) | not formalised: cited without a statement |

## 19.2 Four known techniques (pp. 244-246)

| Source | Claim | Lean |
| --- | --- | --- |
| Example A, p. 244 | relative frequency is (27) with the indicator matrix | `frequencyMatrix`, `relativeFrequency`, `claim_19_2_empirical_frequency` |
| Example A | it satisfies A1 to A4, for every set of outcomes | `claim_19_2_empirical_frequency_axioms`, `frequencyMatrix_diversified` |
| Example B, pp. 244-245 | kernels; the estimate is a density | `IsKernel`, `kernelDensity`, `claim_19_2_kernel_density` |
| Example B, p. 245 | ranking by the estimated density is (27) with `v(a, x) = k(x, a)` | `claim_19_2_kernel_estimation` |
| Example B, p. 245 | the rankings satisfy the axioms: A1 to A3 always, A4 false in general | `claim_19_2_kernel_axioms`, `claim_19_2_kernel_axioms_printed_false`, `blindKernel_isKernel` |
| Example B | a condition for A4; the Gaussian kernel satisfies all axioms | `claim_19_2_kernel_diversity`, `claim_19_2_gaussian_kernel`, `gaussianKernel_isKernel` |
| Example C, pp. 245-246 | kernel classification is (27); the class chosen is a maximiser | `classIndex`, `classMatrix`, `claim_19_2_kernel_classification`, `claim_19_2_classification_argmax` |
| Example C | A4 if and only if some similarity to the new point is positive | `claim_19_2_classification_diversity` |
| Example D, p. 246 | maximum likelihood is (27) with the logarithm of the density, for positive densities | `likelihood`, `likelihoodRanking`, `likelihood_countVector`, `claim_19_2_maximum_likelihood` |
| Example D | A1 to A3 for positive densities; failure when a density vanishes | `claim_19_2_likelihood_axioms`, `claim_19_2_likelihood_zero_density`, `excludingModel_distribution` |
| Example D | A4 fails for the mean of a normal distribution; it holds for a peaked discrete model | `claim_19_2_likelihood_axioms_printed_false`, `claim_19_2_likelihood_diverse`, `peakedModel_distribution` |

## 19.3 The Combination axiom in analogical reasoning (pp. 247-249)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 247 | the four techniques satisfy the axioms | see the rows of 19.2: A4 can fail in Examples B, C and D |
| p. 248 | the axioms give a similarity function that decides the physician's answer | `claim_19_3_physician`, `claim_19_3_physician_instance`, `claim_19_3_physician_needs_symmetry` |
| pp. 247-248 | classification against decision problems, second opinions, Hume | not formalised: discussion |

## 19.4 Violations of the Combination axiom (pp. 249-250)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 249 | learning the similarity function violates Combination | `learnedRanking`, `claim_19_4_learned_similarity`, `learnedFeature_values`, `claim_19_4_fixed_similarity` |
| p. 249 | looking for trends violates Combination | `trendRanking`, `claim_19_4_trend` |
| pp. 249-250 | causal relations between cases, wars, stock market crashes | not formalised: discussion |

## 20.1 Similarity-weighted empirical frequencies (pp. 251-252)

| Source | Claim | Lean |
| --- | --- | --- |
| Formula (28), p. 252 | similarity-weighted frequency; it is a probability | `similarityFrequency`, `claim_20_1_probability` |
| p. 251 | logistic regression | not formalised: mentioned only |
| p. 252, footnote 136 | similarities that may vanish, lexicographic use (Leshno, 2007) | not formalised: cited without a statement |

## 20.2 Intuition (pp. 252-253)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 252 | constant similarity gives the relative frequency | `claim_20_2_constant` |
| p. 252 | the indicator of equality gives the conditional relative frequency | `claim_20_2_indicator` |

## 20.3 Axiomatization (pp. 253-257)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 253 | databases as finite sequences, concatenation | `CaseSeq`, `seqOf`, `concatSeq` |
| p. 253 | at least three states | `claim_20_3_three_states`, `claim_20_3_two_states_fail` |
| p. 254 | Invariance | `Invariance`, `invariance_iff_perm` |
| p. 254 | Concatenation | `Concatenation` |
| p. 254 | Invariance is obtained by including time in the description of a case | `timeStamp`, `claim_20_3_time_stamp` |
| p. 255 | Concatenation in terms of choices by expected payoff | `PreservesPreference`, `claim_20_3_separation`, `claim_20_3_concatenation_behavioural` |
| Theorem 11, p. 255 | Invariance, Concatenation and not collinear if and only if (∗); arbitrary set of cases | `theorem_11`, `theorem_11_general`, `theorem_11_instance` |
| Theorem 11, proof | additive weights from betweenness | `ratio_rules`, `ratio_mul`, `isWeight_exists`, `similarity_exists` |
| Theorem 11, uniqueness | the vectors are unique, the similarity up to a positive factor | `theorem_11_unique`, `theorem_11_general_unique`, `isWeight_unique` |
| p. 255 | extension to a general measurable state space | `claim_20_3_measurable_states` |
| p. 256 | the vector of a case is also the belief given any number of replications | `claim_20_3_replications` |
| p. 256 | beliefs restricted to databases with many cases | `claim_20_3_many_cases` |
| p. 256 | two further assumptions turn (∗) into (28) | `claim_20_3_similarity_frequencies`, `claim_20_3_similarity_frequencies_instance`, `claim_20_3_formula_28` |
| p. 256 | intervals of databases go to intervals of probabilities | `claim_20_3_projective`, `weightedBelief`, `weightedBelief_database`, `claim_20_3_segments` |
| pp. 256-257 | frequencies viewed in perspective | `radialProjection`, `claim_20_3_perspective` |
| p. 256 | history of perspective and projective geometry | not formalised: history |

## 20.4 Empirical similarity and objective probabilities (pp. 257-261)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 258 | exponential similarity, leave-one-out predictions, sum of squared errors | `weightedDistance`, `exponentialSimilarity`, `leaveOneOut`, `similaritySSE` |
| p. 258 | which weights minimise the sum of squared errors is a well-defined question | `claim_20_4_minimizer_printed_false`, `claim_20_4_minimizer_compact`, `similaritySSE_continuous` |
| p. 258, footnote 140 | axioms for the exponential of a norm (Billot, Gilboa and Schmeidler, 2008) | not formalised: cited without a statement |
| p. 259 | learning the similarity function violates Concatenation | `learnedProbability`, `claim_20_4_learned_similarity` |
| p. 259 | conjecture: an approximate version of Theorem 11 for databases of bounded length | not formalised: the text gives no precise statement |
| p. 259 | computing the similarity function is not a trivial task, and recomputing it every period is not efficient | not formalised: computational-complexity remark without a precise statement |
| p. 259, footnote 141 | sets of probabilities (Eichberger and Guerdjikova, 2007) | not formalised: cited without a statement |
| pp. 259-261 | sets of similarity functions, objectivity, rules against cases | not formalised: discussion |
