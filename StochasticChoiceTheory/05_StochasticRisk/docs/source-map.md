# Source map: Stochastic choice under risk (Chapter 4)

Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025), Chapter 4 (pp. 47-61). Lean names are relative to `Strzalecki.StochasticRisk`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 4.1.1-4.1.2 Lotteries and the expected utility theorem (pp. 47-49)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 47 | simple lotteries on an arbitrary set of prizes, `δ_z`, mixtures | `Lottery`, `pointMass`, `mix`, `mix_weights` |
| p. 47 | Definition 4.1, expected utility function; `U` represents `≽` | `EU`, `IsEUFunction`, `RepresentsPref`, `HasEURep` |
| p. 48 | the mixture is the reduced form of a compound lottery | `claim_4_1_compound` |
| p. 48 | equation (4.1); `U` is an EU function iff it is linear in probabilities (left to the reader) | `EU_mix`, `claim_4_1_linear` |
| p. 48 | Axioms 4.2, 4.3, 4.4 | `VNMIndependence`, `ArchimedeanContinuity`, `MixtureContinuousPref`, `claim_4_1_instance` |
| p. 48, footnote 1 | topological continuity for Borel lotteries | not formalised: cited from Grandmont without a statement |
| p. 49 | Theorem 4.5, with either continuity axiom | `theorem_4_5`, `theorem_4_5_mixture`; builds on `Kreps.ChoiceUnderUncertainty.proposition_5_3`, `Kreps.ChoiceUnderUncertainty.proposition_5_11` |
| p. 49 | Theorem 4.5, cardinal uniqueness | `theorem_4_5_unique`, `theorem_4_5_affine` |
| p. 49, footnote 2 | `U` is cardinally unique; `φ ∘ U` represents the preference and is an EU function only for affine `φ` | `claim_4_1_cardinal`, `claim_4_1_ordinal` |

## 4.1.3 Risk aversion (pp. 49-50)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 49 | expected monetary value `p̄`; it need not be a prize | `mean`, `claim_4_1_mean_outside`, `mean_mem_of_convex` |
| p. 49 | Definition 4.6 | `RiskAverse` |
| p. 49 | Definition 4.7; for convex `Z` the usual notion | `ConcaveOnPrizes`, `concaveOnPrizes_iff` |
| p. 49 | Proposition 4.8, any set of real prizes | `proposition_4_8` |
| p. 50 | Definition 4.9 | `MoreRiskAverse` |
| p. 50 | Proposition 4.10, any set of prizes | `proposition_4_10`, `proposition_4_10_instance` |

## 4.1.4 Stochastic dominance (p. 50)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 50 | the three dominance relations | `FOSD`, `ConcaveOrder`, `SOSD`, `claim_4_1_sosd_of` |
| p. 50 | they are transitive but incomplete | `claim_4_1_dominance_transitive`, `claim_4_1_dominance_incomplete` |
| p. 50 | FOSD iff `F_p ≤ F_q`; iff all upper tails are larger | `lotteryCDF`, `claim_4_1_fosd_iff`, `claim_4_1_fosd_tails_iff` |
| p. 50 | the concave order implies equal expectations ("why?") | `claim_4_1_concave_order_mean` |
| p. 50 | the concave order iff ordered integrals of the distribution functions, for equal means | `claim_4_1_concave_order_iff`, `integral_lotteryCDF`, `claim_4_1_spread_instance` |
| p. 50 | SOSD iff ordered integrals of the distribution functions | `claim_4_1_sosd_iff` |

## 4.1.5 Popular parameterizations (p. 51)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 51 | CARA and CRRA utilities | `cara`, `crra`, `hasDerivAt_cara`, `hasDerivAt_crra` |
| p. 51 | CARA is shift-invariant, CRRA is scale-invariant | `claim_4_1_cara_shift`, `claim_4_1_crra_scale` |
| p. 51 | higher `θ` means more risk aversion | `claim_4_1_cara_more_risk_averse`, `claim_4_1_crra_more_risk_averse`, `moreRiskAverse_of_deriv` |

## 4.1.6 Non-expected utility and 4.2 Stochastic models (pp. 51-53)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 51, Figure 4.1 | the lotteries of the common ratio paradox | `ratioP`, `ratioQ`, `ratioP'`, `ratioQ'`, `figure_4_1` |
| p. 51 | Example 4.11: Independence links the two choices | `example_4_11` |
| p. 51 | the experiment: a substantial fraction of the subjects (at least 45 of 95) is inconsistent with expected utility | `example_4_11_count` |
| p. 52, footnote 4 | classes of non-expected utility preferences | not formalised: a list of references |
| p. 52 | Definition 4.12; a distribution over Bernoulli utilities or over vNM utilities | `REURep`, `HasREU`, `hasREU_iff_law`, `hasREU_iff_bernoulli`, `exists_reuRep` |
| p. 52 | Definition 4.13 | `IIDAREURep`, `HasIIDAREU`, `exists_iidAREURep` |
| p. 52 | REU and i.i.d. AREU are special cases of RU | `HasREU.hasRU`, `HasIIDAREU.hasRU` |
| pp. 52-53 | the realized utility of an i.i.d. AREU violates Independence with probability one | `claim_4_6_realized_not_independent` |

## 4.3 Axioms for random expected utility (pp. 53-55)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 53 | Axiom 4.14; `N(p, A) = N(αp + (1-α)r, αA + (1-α)r)`; Linearity is necessary | `Linearity`, `mixMenus`, `claim_4_3_event_linear`, `REURep.linearity` |
| p. 53 | Axiom 4.15; Extremeness is necessary | `IsExtremeIn`, `Extremeness`, `extremeness_iff`, `REURep.extremeness` |
| p. 53 | Axiom 4.16, with the Hausdorff metric on menus and weak convergence | `menuLaw`, `menuDist`, `Continuity`, `HasREU.continuity` |
| p. 53, Figure 4.2 | illustration | not formalised: a picture without a further claim |
| p. 54 | Continuity cannot be rejected with finitely many menus | not formalised: a methodological remark without a precise statement |
| p. 55 | Theorem 4.17, characterization | `theorem_4_17`, `claim_4_3_reu_exists`; builds on `CE.StochasticChoice.theorem_7_9_countably_additive` |
| p. 55, footnote 6 | Theorem 4.17, uniqueness on the Borel σ-algebra of the normalized utilities | `theorem_4_17_unique`, `normalizedUtilities`, `measurable_of_events`, `generateFrom_normalizedEvents`, `theorem_4_17_single_prize` |
| p. 55 | `N(αp + (1-α)q, αA + (1-α)B) = N(p, A) ∩ N(q, B)`; mixing reveals joint probabilities | `claim_4_3_event_mix`, `claim_4_3_joint` |
| p. 55 | every expected utility preference has nontrivial indifference curves if there are three prizes | `claim_4_3_indifference` |
| p. 55 | every single preference has probability zero | `claim_4_3_null_preference` |
| p. 55 | a density over Bernoulli utilities gives probability zero to ties | `claim_4_3_smooth_law` |

## 4.4 Technical aspects (pp. 55-56)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 55 | tie-breakers; the countably additive case | `FinAddTieBreakerRep`, `claim_4_4_countably_additive_tie` |
| p. 55, footnote 7 | uniform tie-breaking satisfies Linearity but violates Extremeness ("why?") | `claim_4_4_uniform_linearity`, `claim_4_4_uniform_extremeness_iff`, `claim_4_4_uniform_instance` |
| p. 56 | with tie-breakers countable additivity has to be relaxed | `claim_4_4_not_countably_additive` |
| p. 56 | Axiom 4.18, a relaxation of Axiom 4.16 | `MixtureContinuity`, `claim_4_4_continuity_implies` |
| p. 56 | Theorem 4.19 (i) and uniqueness on the algebra generated by the sets `N(p, A)` | `theorem_4_19_i`, `theorem_4_19_i_unique`, `finAddREURep_iff` |
| p. 56 | Theorem 4.19 (ii) | `theorem_4_19_ii`, `FinAddREURep.tieBreaker_indifference`, `exists_finite_support` |
| p. 56 | separating menus reveal the probabilities of finitely many utilities | `claim_4_4_separating_menu`, `claim_4_4_separating_probability` |
| p. 56 | Finiteness axiom of Ahn and Sarver; menus without ties | not formalised: cited without a statement |
| p. 56 | infinite sets of prizes | not formalised: results of other papers cited without a statement; the necessity of the axioms is proved for every set of prizes |

## 4.5 Axioms for additive random expected utility (pp. 56-57)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 56 | axioms that characterize i.i.d. AREU are not known | not formalised: a remark about the literature |
| p. 56 | stochastic preference; in an i.i.d. AREU it is represented by `E_p v` | `StochPref`, `IIDAREURep.representsPref` |
| p. 56 | Axiom 4.20 holds in every i.i.d. AREU | `IIDAREURep.claim_4_5_stochastic_independence` |
| p. 56 | Axiom 4.21 holds in every i.i.d. AREU | `IIDAREURep.claim_4_5_stochastic_continuity` |
| p. 56 | Definition 4.22 | `LEURep`, `HasLEU`, `claim_4_5_leu_exists` |
| p. 57 | Fechnerian versions of expected utility | not formalised: references only; the Fechnerian model is in Chapter 3 |
| p. 57 | LEU is a special case of i.i.d. AREU if `h` is the exponential function | `claim_4_5_exponential` |
| p. 57, Appendix A.4.1 | Proposition 4.23 | `proposition_4_23` |
| p. 57, footnote 8 | axiomatizations of Fechnerian expected utility | not formalised: cited without statements |

## 4.6 Comparison of REU and i.i.d. AREU (pp. 57-59)

| Source | Claim | Lean |
| --- | --- | --- |
| Table 4.1, row 1 | the realized preference is EU with probability one under REU | `REURep` (by definition), `REURep.bernoulli` |
| Table 4.1, row 1 | and with probability zero under i.i.d. AREU, for every `v`, with two prizes | `claim_4_6_realized_not_eu`, `claim_4_6_realized_not_independent`, `IIDAREURep.exists_reversal` |
| p. 57, footnote 9 | an exact law of large numbers, or a grid | replaced by a sequence of independent pairs: `real_forall_lt_le` |
| Table 4.1, row 2 | REU satisfies Linearity and Extremeness | `REURep.linearity`, `REURep.extremeness` |
| Table 4.1, row 2 | i.i.d. AREU satisfies Stochastic Independence, and Positivity with full support | `IIDAREURep.claim_4_5_stochastic_independence`, `IIDAREURep.positivity`, `claim_4_6_positivity_instance`, `claim_4_6_positivity_printed_false` |
| p. 57 | i.i.d. AREU violates Extremeness, with two prizes | `claim_4_6_areu_not_extreme` |
| p. 57 | i.i.d. AREU violates Linearity iff `v` is not constant | `claim_4_6_areu_linearity_iff`, `claim_4_6_areu_linearity_printed_false` |
| p. 57, footnote 10 | experiments on Extremeness | not formalised: empirical |
| Table 4.1, row 3 | REU can violate WST; i.i.d. AREU satisfies SST | `claim_4_6_reu_not_wst`, `IIDAREURep.claim_4_6_sst`, `SST.wst` |
| Table 4.1, row 4 | REU with increasing utilities is FOSD-monotone with probability one | `claim_4_6_fosd_reu`, `claim_4_6_monotone_instance`, `claim_4_6_fosd_printed_false` |
| Table 4.1, row 4 | i.i.d. AREU with increasing `v` chooses the dominating lottery with a probability in `(1/2, 1)` | `claim_4_6_fosd_areu`, `claim_4_6_fosd_printed_false`, `claim_4_6_realized_not_fosd_monotone` |
| Table 4.1, row 5 | REU with concave utilities is cv-monotone with probability one | `claim_4_6_cv_reu`, `claim_4_6_monotone_instance`, `claim_4_6_cv_printed_false` |
| Table 4.1, row 5 | i.i.d. AREU is not cv-monotone with probability one, with a prize between two others | `claim_4_6_realized_not_cv_monotone` |
| p. 58 | Example 4.24: identical probabilities under REU | `example_4_24_reu` |
| p. 58 | Example 4.24: the pattern under i.i.d. AREU, on the same side of `1/2` | `example_4_24_areu`, `claim_4_6_common_ratio`, `example_4_24_instance`, `example_4_24_printed_false` |
| p. 58 | neither model explains the frequencies `.16` and `.63` | `example_4_24_data` |
| p. 58 | rejections of transitivity in experiments | not formalised: empirical |
| p. 58 | the parametric models `ρ_θ` with CARA or CRRA utilities | `paramREU`, `paramAREU`, `paramREU_eq`, `paramAREU_eq`, `claim_4_6_cara_reu`, `claim_4_6_crra_reu` |
| p. 58 | a strictly dominated lottery: probability zero under REU, positive under i.i.d. AREU | `claim_4_6_dominated_reu`, `claim_4_6_dominated_areu` |
| pp. 58-59, footnote 11 | about equal probabilities if one lottery is just a little better | `claim_4_6_slightly_better` |
| p. 59, footnote 12 | mean-preserving spreads: decreasing in `θ` and positive under REU | `claim_4_6_cara_reu_decreasing`, `claim_4_6_crra_reu_decreasing` |
| p. 59 | mean-preserving spreads: eventually increasing in `θ` under i.i.d. AREU, with a condition on the payoffs | `claim_4_6_cara_areu`, `claim_4_6_crra_areu`, `claim_4_6_areu_increasing_instance`, `claim_4_6_areu_cara_printed_false`, `claim_4_6_areu_crra_printed_false` |
| p. 59 | BLP-style models and the literature in industrial organization | not formalised: discussion |

## 4.7 Non-expected utility: two simple lotteries (p. 59)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 59 | a quasi-concave `V` prefers the mixture for large `α` | `QuasiConcavePref`, `claim_4_7_simple_large_weight`, `claim_4_7_simple_large_weight_printed_false` |
| p. 59 | the optimal weight `α*`, so that `ρ(p, q) = α*` | `StrictQuasiConcavePref`, `claim_4_7_simple_optimal_weight` |
| p. 60, Figure 4.3 | deliberate randomization | `claim_4_7_simple_instance` |

## Section 4.7: Non-expected utility (pp. 59-60)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 50 | `p ≥_FOSD q` by increasing utilities and by distribution functions, for Borel lotteries on a compact interval; strict dominance raises the mean | `BorelFOSD`, `BorelStrictFOSD`, `borelStrictFOSD_iff_ne`, `borelFOSD_iff_cdf`, `BorelStrictFOSD.mean_lt` |
| p. 59 | Two lotteries: the agent chooses `p` with the probability `α*` that maximizes `V(α p + (1 - α) q)` | `averageChoice_pair`, `claim_4_7_binary` |
| p. 59 | For quasi-concave `V` with `V(p) > V(q)` the mixture is weakly better than both lotteries for large `α` (corrected) | `claim_4_7_large_weight`, `claim_4_7_large_weight_printed_false` |
| p. 59 | The average choice `ρ̄(A)` and the convex hull `co(A)` | `averageChoice`, `integral_averageChoice`, `mixtureHull`, `mem_mixtureHull_iff_convexHull` |
| p. 59 | Machina representation | `MachinaRep`, `HasMachinaRep`, `machinaRep_utility_iff`; existence for every continuous strictly monotone `V`: `claim_4_7_exists` |
| p. 60, Figure 4.3 | Indifference curves with an interior optimum: illustration | not formalised as such; a concrete case is in `claim_4_7_not_regular_instance` |
| Axiom 4.25 | Rational Mixing | `RationalMixing` |
| Proposition 4.26 | Rational Mixing iff Machina representation | `proposition_4_26`; necessity `MachinaRep.rationalMixing`, sufficiency `RationalMixing.hasMachinaRep`; key steps `MixingRevealed.absorb`, `RationalMixing.acyclicPair`; monotonicity must be strict: `proposition_4_26_weak_monotone_false` |
| p. 60 | A strict interior optimum leads to violations of Regularity | `claim_4_7_not_regular`, `claim_4_7_not_regular_instance` |
| p. 60 | Preference for having the optimal lottery in the menu; experiments and price lists | not formalised: verbal, empirical |
| p. 61 | Perturbed Utility comparison; random non-expected-utility preferences; Fechnerian versions | not formalised: survey of other papers without precise statements |
