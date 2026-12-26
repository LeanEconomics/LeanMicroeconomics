# Source map: Exchangeability (Section 6.3.3)

Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008), Section 6.3.3 (pp. 63-66). Lean names are relative to `Gilboa.Exchangeability`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 6.3.2: independence needs a known parameter (pp. 62-63, as used in 6.3.3)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 62 | The usual law of large numbers, with a constant limit, does not apply when `p` is not known | `claim_6_3_2_constant_limit_iff_known` |
| p. 63 | The variables are i.i.d. given `p`, but not independent when `p` is not known | `claim_6_3_2_independent_iff_known` |
| pp. 60-63 | The rest of Sections 6.3.1 and 6.3.2 | Project `08_StatesEvidence` |

## Section 6.3.3: exchangeability (pp. 63-66)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 63-64 | If the sampled variables were independent, there would be nothing to learn from the sample | Project `08_StatesEvidence` (`claim_6_3_2_known_coin`) |
| p. 64 | Definition: for every `n` the joint distribution of the first `n` variables is symmetric | `ExchangeableFin`, `Exchangeable`; equivalent forms `exchangeable_iff_law_perm`, `exchangeable_iff_law` |
| p. 64 | Exchangeable variables are identically distributed | `claim_6_3_3_identically_distributed` |
| p. 64 | Independent and identically distributed variables are exchangeable | `claim_6_3_3_iid_exchangeable` |
| p. 64 | The converse is false | `claim_6_3_3_converse_false` |
| p. 64 | Mixing two i.i.d. distributions gives a symmetric joint distribution for every `n` | `claim_6_3_3_mixture_exchangeable`, `claim_6_3_3_two_point_prior` |
| p. 64 | Tables of two variables for `p = 1/3` and for `p = 2/3` | `claim_6_3_3_table_one_third`, `claim_6_3_3_table_two_thirds` |
| p. 65 | Table for `p` equal to 1/3 or 2/3 with equal probability: 5/18, 2/9, 2/9, 5/18 | `claim_6_3_3_table_mixed` |
| p. 65 | In this example the variables are identically but not independently distributed | `claim_6_3_3_first_example` |
| p. 65 | The definition of the joint distribution for all `n` can be completed | `coinMixture`, `claim_6_3_3_pattern_probability`, `claim_6_3_3_mixture_exchangeable` |
| p. 65 | Table for `p` equal to 0 or 1 with equal probability: 1/2, 0, 0, 1/2 | `claim_6_3_3_table_extreme` |
| p. 65 | In this example one variable determines the other, yet they are exchangeable | `claim_6_3_3_extreme_determined`, `claim_6_3_3_second_example` |
| p. 65 | Drawing `p` from `μ` and then i.i.d. variables given `p` generates exchangeable variables | `mixture`, `claim_6_3_3_mixture_exchangeable`, `claim_6_3_3_mixture_exchangeable_variables`, `iidGiven_model` |
| p. 65 | de Finetti's theorem: this is the only way to generate exchangeable distributions (0-1 variables) | `claim_6_3_3_de_finetti`, `claim_6_3_3_de_finetti_exists`, `claim_6_3_3_de_finetti_law`, `claim_6_3_3_de_finetti_patterns` |
| p. 65 | Uniqueness of the mixing measure (not stated in the book) | `coinMixture_injective`, `claim_6_3_3_de_finetti` |
| p. 65 | An exchangeable sequence is i.i.d. given some parameter `p` | `IIDGiven`, `claim_6_3_3_iid_given_parameter`, `claim_6_3_3_conditional_product`, `claim_6_3_3_conditional_marginal`, `claim_6_3_3_iCondIndepFun`, `claim_6_3_3_conditional_pattern` |
| p. 65 | The parameter is determined by the sequence (not stated in the book) | `parameter`, `claim_6_3_3_parameter_unique` |
| p. 65 | All correlations between the variables are due to the unknown parameter | `claim_6_3_3_covariance`, `claim_6_3_3_covariance_nonneg` |
| p. 65 | Companion: the theorem needs an infinite sequence | `claim_6_3_3_urn_exchangeable`, `claim_6_3_3_urn_not_mixture`, `claim_6_3_3_urn_not_extendable`, `claim_6_3_3_urn_covariance` |
| Fn. 33, p. 65 | The parameter may be an abstract index of i.i.d. distributions | `iidKernel`, `mixture`, `IIDGiven`, `claim_6_3_3_mixture_exchangeable`; de Finetti's theorem for variables with more than two values is not formalised |
| p. 66 | The conditional expectation of `X_i` given the parameter does not depend on `i` | `claim_6_3_3_conditional_expectation`, `claim_6_3_3_condExp_eq_parameter` |
| p. 66 | The sample average converges with probability 1 to the conditional expectation given the parameter | `claim_6_3_3_lln_exchangeable`, `claim_6_3_3_lln_condExp` (exchangeable 0-1 variables); `claim_6_3_3_lln_mixture`, `claim_6_3_3_lln_given_parameter` (integrable real variables that are i.i.d. given a parameter) |
| Fn. 34, p. 66 | Central limit theorem for exchangeable sequences (Chernoff and Teicher, 1958) | Not formalised: only cited |
