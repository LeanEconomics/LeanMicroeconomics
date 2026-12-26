# Source map: Random consideration and dynamic discrete choice (Chapters 11 and 12)

Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025), Chapters 11 and 12 (pp. 151-165). Lean names are relative to `Strzalecki.ConsiderationDynamic`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 11.1-11.2 Random consideration: definitions (pp. 151-153)

| Source | Claim | Lean |
| --- | --- | --- |
| Section 11.1, p. 151 | Motivation, no mathematical claim | not formalised |
| Definition 11.1, p. 151 | Random consideration set and its distribution `m_A` | `defaultMenus`, `IsRandomConsideration`, `considerationLaw`, `exists_consideration` |
| Definition 11.2, p. 152 | Random consideration, `ρ ∼ RC` | `RCRep`, `HasRC` |
| p. 152 (Manski, 1977) | The general model has no content, also with a deterministic utility | `claim_11_2_no_bite`, `claim_11_2_no_bite_rc` |
| Definition 11.3, p. 152 | Independent random consideration (IRC) | `IsAttention`, `IndependentLaw`, `HasIRC` |
| p. 152 | The formula of Definition 11.3 is a probability distribution | `claim_11_2_irc_distribution` |
| p. 152 | Every alternative is considered with probability `γ x`, independently | `claim_11_2_independent` |
| p. 152 | Only the status quo is considered with probability `∏ (1 - γ x)` | `claim_11_2_only_default` |
| Example 11.4, p. 152 | Sleeping agent, as constant random consideration | `example_11_4` |
| p. 152 | Independence rules out the sleeping agent | `example_11_4_not_independent`, `example_11_4_not_irc` |
| Definition 11.5, p. 152 | Constant random consideration (CRC) | `HasCRC`, `HasCRCSet`, `hasCRCSet_iff` |
| Proposition 11.6, p. 152 | IRC implies CRC: false as printed; true if utility is independent of consideration | `proposition_11_6_irc_crc`, `proposition_11_6_irc_crc_set`, `proposition_11_6_printed_false`, `proposition_11_6_infinite_false` |
| Proposition 11.6, p. 152 | CRC implies RU | `proposition_11_6_crc_ru`, `proposition_11_6_crc_ru_set`, `hasDefaultRU_iff` |
| Definition 11.7, p. 153 | Luce random consideration (LRC); the condition `C ⊆ A` is missing | `LuceLaw`, `HasLRC`, `claim_11_2_lrc_distribution`, `exists_lrc`, `definition_11_7_printed_false` |

## 11.2 Characterisation and uniqueness (p. 153)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 153 (Kovach and Suleymanov, 2021) | A given representation is IRC iff it is CRC and LRC | `claim_11_2_given_representation` |
| Proposition 11.8, p. 153 | `ρ` is IRC iff it is CRC and LRC | `proposition_11_8`, `proposition_11_8_if`, `proposition_11_8_only_if`, `proposition_11_8_one_false` |
| p. 153 | Axiomatisations of IRC, CRC and LRC | not formalised: cited without a statement |
| Proposition 11.9 (i), p. 153 | Uniqueness for IRC | `proposition_11_9_i`, `proposition_11_9_i_zero_false` |
| Proposition 11.9 (ii), p. 153 | Uniqueness for CRC: false as printed for the utility | `proposition_11_9_ii`, `proposition_11_9_ii_finite`, `proposition_11_9_ii_printed_false` |
| Proposition 11.9 (iii), p. 153 | Uniqueness for LRC, up to a common factor of the weights | `proposition_11_9_iii` |
| p. 153 | Uniqueness on smaller domains, parts (i) and (iii); also (ii) | `proposition_11_9_i_domain`, `proposition_11_9_iii_domain`, `claim_11_2_domain_weights`, `proposition_11_9_ii_domain` |
| Remark 11.10, p. 153 | The same `ρ` can have an RC representation without taste variation and an RU representation | `remark_11_10` |

## 11.2 Monotone random consideration (p. 154)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 11.11, p. 154 | Monotone random consideration (MRC) | `MonotoneLaw`, `HasMRC` |
| p. 154 | IRC, CRC and LRC are monotone | `claim_11_2_irc_monotone`, `claim_11_2_crc_monotone`, `claim_11_2_lrc_monotone` |
| p. 154 | Revealed preference `x ≻* y` | `RevealedPreferred` |
| p. 154 | `x ≻* y` implies that `x` has the higher utility in all monotone representations | `claim_11_2_mrc_revealed` |
| p. 154 | The converse: false as printed, true for the transitive closure | `claim_11_2_mrc_identified`, `claim_11_2_mrc_identified_printed_false` |
| p. 154 | The class MRC is characterised by acyclicity of `≻*` | `claim_11_2_mrc_iff_acyclic`, `isMRCUtility_of_agrees` |
| p. 154 | Further papers with random utility and random consideration | not formalised: cited without a statement |

## 11.3 Attribute variation (pp. 154-155)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 11.12, p. 154 | Random consideration with attributes; the condition `x ∈ Γ(ξ)` is missing | `AttributeChoice`, `RCAttributesRep`, `definition_11_12_printed_false` |
| p. 154 | The general model has no content | `claim_11_3_no_bite` |
| pp. 154-155 | Nested logit and its generalisations as consideration models | not formalised: described in words; nested logit belongs to Section 3.4 |
| p. 155 | IRC and the sleeping agent with attributes | not formalised in general: survey without a statement; see the next row for the sleeping agent |
| p. 155 (Abaluck and Adams-Prassl, 2021) | Limited attention leads to asymmetric partial derivatives, which identify attention | partial: `claim_11_3_asymmetric_partials`, for two alternatives, logit and a sleeping agent; the general theorem is cited without a statement |
| p. 155 | Recorded choices `ρ*(x, A) = ∑_{C ⊆ A} ρ(x, C) m_A(C)` | `claim_11_3_average`, `claim_11_3_average_scf` |
| p. 155 | The estimated weights are correct in the experiment | not formalised: empirical |
| p. 155 | The nonparametric approach is "computationally challenging" | not formalised: computational claim |

## 11.4 Other behavioural models (p. 156)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 156 | Models of Kovach and Tserenjigmid, Echenique et al., Manzini and Mariotti, satisficing, limited memory | not formalised: described in words without a claim |
| p. 156 (Tversky, 1972) | Elimination by aspects, definition | `IsEBAAt`, `IsEBA`, `claim_11_4_eba_exists_unique` |
| p. 156 | Elimination by aspects is a special case of random utility | `claim_11_4_eba_random_utility` |
| p. 156 | No axiomatisation of elimination by aspects is known | not formalised: not a mathematical statement |

## 12.1 Panel data (p. 157)

| Source | Claim | Lean |
| --- | --- | --- |
| Formula (12.1), p. 157 | Shocks `α(x) + η_t(x)` | `typeChoice`, `claim_12_1_spurious_dependence` |
| p. 157 | Past choices seem to influence future choices | `claim_12_1_spurious_dependence` |
| p. 157 (Chamberlain, 1984) | With TIEV shocks the coefficients are identified for every distribution of `α` | partial: `claim_12_1_conditional_logit`, two periods and two alternatives; the general theorem is cited |
| p. 157 (Manski, 1987; Chamberlain, 2010) | Identification under stationarity; necessity of variation; slow inference | not formalised: cited without precise assumptions |

## 12.2 Markov decision problems (pp. 158-159)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 158 | Markov decision problem, assumption (CI) | `MDP`, `ShockMean`, `IsPayoff` |
| Formula (12.2), p. 158 | Observed choice probabilities | `mdpChoice` |
| Formula (12.3), p. 158 | Bellman equation, infinite horizon: exactly one solution for `δ < 1`, limit of finite horizons | `meanUtility`, `bellman`, `Solves`, `claim_12_2_value`, `claim_12_2_bellman` |
| Formula (12.3), p. 158 | Finite horizon: the value recursion is well defined | `finiteValue`, `claim_12_2_finite_value` |
| p. 158 | (CI) implies that choices do not depend on the history | `claim_12_2_history_independent` |
| p. 159 | Assumption (i.i.d.) and dynamic logit | `iidShocks`, `IsLogitMDP`, `claim_12_2_logit_formula` |
| Example 12.1, p. 159 | Bus engine replacement | `busTransition`, `busMDP`, `busPayoff`, `example_12_1` |
| p. 159 | Rust's nested algorithm and estimation | not formalised: algorithm and estimation |
| p. 159 (Hotz and Miller, 1993) | The continuation value can be computed from the choice probabilities | `claim_12_2_hotz_miller` for logit; the general i.i.d. case is the WDZ Lemma (Lemma 10.4) |

## 12.3 Serial correlation (pp. 159-160)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 159 | Permanent heterogeneity is a mixture of i.i.d. models | `claim_12_6_mixture_flexibility`, `claim_12_6_mixture_early`, `claim_12_6_mixture_scale` |
| p. 160 | Eckstein-Keane-Wolpin models | not formalised: described in words |
| Example 12.2, p. 160 | Patent renewal, utility of renewing | `renewalValue`, `renewalValue_growth` |
| Figure 12.1, p. 160 | Decision tree of the example | not formalised: figure; the shock is on the wrong branch |
| Example 12.2, p. 160 (Pakes, 1986) | The optimal decision has a deterministic threshold; needs a monotone process | `StochMono`, `LinearGrowth`, `autoregressive_kernel`, `example_12_2_threshold`, `example_12_2_no_threshold` |
| Example 12.2, p. 160 | The sequence of thresholds decreases: false | `example_12_2_decreasing_printed_false`, `example_12_2_thresholds_increase` |
| p. 160 | Maximum likelihood estimator; general serially correlated states | not formalised: estimation, described in words |

## 12.4 Identification (pp. 160-161)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 160 | Under (CI) the discount factor is not identified | `claim_12_4_delta_not_identified` |
| p. 161 | One normalisation for every observable state is needed | `claim_12_4_shift`, `claim_12_4_equivalent_payoffs`, `claim_12_4_count` |
| p. 161 | Normalisation `v(x₀, ξ) = 0`: without loss of generality, and sufficient for logit | `claim_12_4_normalisation`, `claim_12_4_reference_action` |
| p. 161 | Exclusion and parametric restrictions, partial identification, counterfactuals | not formalised: survey without precise statements |

## 12.5 Dynamic logit (pp. 161-162)

| Source | Claim | Lean |
| --- | --- | --- |
| Formula (12.4), p. 161 | Additive dynamic random utility on decision trees | `Node`, `act`, `treeValue`, `ADRURep`, `IIDRep`, `exists_iidRep` |
| p. 161 | In ADRU the discount factor is not identified | `claim_12_5_delta_not_identified` |
| p. 161 | Dynamic logit | `DynamicLogitRep`, `exists_dynamicLogit`, `DynamicLogitRep.formula` |
| p. 161 | Dynamic logit satisfies Luce's IIA in every period | `claim_12_5_logit_iia` |
| Axiom 12.3, p. 162 | Weak Preference for Flexibility | `WeakPreferenceForFlexibility` |
| p. 162 | Axiom 12.3 holds for all i.i.d. representations with unbounded support; needs `δ > 0` | `claim_12_5_weak_flexibility`, `axiom_12_3_delta_zero_false` |
| Axiom 12.4, p. 162 | Recursivity | `Recursivity` |
| p. 162 | Dynamic logit satisfies Recursivity, by the log-sum formula; needs `δ > 0` | `claim_12_5_logit_recursivity`, `gumbel_surplus`, `axiom_12_4_delta_zero_false`, `claim_12_5_logit_axioms` |
| p. 162 | Recursivity does not hold for all i.i.d. models | `claim_12_5_recursivity_not_iid` |
| pp. 161-162 (Fudenberg and Strzalecki, 2015) | The axioms characterise dynamic logit | OPEN: only necessity is proved (`claim_12_5_logit_axioms`, `claim_12_5_logit_iia`); the book cites the theorem without the full list of axioms |
| p. 162 | The parameters `δ` and `v` are identified in dynamic logit, and in i.i.d. models | `claim_12_5_logit_identified`, `claim_12_5_identified` |
| p. 162 | Choice aversion, set betweenness, dynamic mistakes | not formalised: described in words |

## 12.6 Consequences of the i.i.d. assumption (pp. 162-165; p. 166 is blank)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 163 | Mixtures of i.i.d. models inherit the consequences | `claim_12_6_mixture_flexibility`, `claim_12_6_mixture_early`, `claim_12_6_mixture_scale` |
| p. 163 | Normal shocks: the expected maximum of two shocks is `λ/√π` | `claim_12_6_normal_option_value`, `gain_gaussian` |
| Proposition 12.5, p. 163 | Larger shocks favour the smaller menu; needs `δ > 0` and full support | `proposition_12_5`, `proposition_12_5_delta_zero_false`, `proposition_12_5_bounded_false` |
| p. 164 | The agent of Chapter 8 decides late | `claim_12_6_late_preferred` |
| p. 165 | This agent is indifferent if the forecast is perfect | `claim_12_6_perfect_forecast` |
| Figure 12.2, p. 164 | Early and late decisions | `early`, `late`, `early_late_value` |
| Proposition 12.6, p. 165 | The i.i.d. agent decides early with probability in `(1/2, 1)`; needs `0 < δ < 1` and unbounded support | `proposition_12_6`, `proposition_12_6_boundary`, `proposition_12_6_bounded_false` |
| Proposition 12.6, p. 165 | The probability strictly increases in the scale of the shocks, modulo ties | `proposition_12_6_scale`, `proposition_12_6_ties` |
| p. 165 | The comparison for equal payoffs | `claim_12_6_early_max` |
| Footnote 2, p. 165 | A modification of dynamic logit leads to later choices | not formalised: cited without a statement |
| p. 165 | Commitment, firms, biased estimates in stopping problems | not formalised: discussion |
