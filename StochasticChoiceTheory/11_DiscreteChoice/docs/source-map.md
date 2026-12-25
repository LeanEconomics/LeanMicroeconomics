# Source map: Discrete choice and demand systems (Chapter 10)

Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025), Chapter 10 (pp. 139-150) and Appendix A.10 (pp. 174-176). Lean names are relative to `Strzalecki.DiscreteChoice`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 10.1 Attributes (pp. 139-140)

| Source | Claim | Lean |
| --- | --- | --- |
| Section 10.1, p. 139 | Attributes, conditional logit, history of the subject | Text and citations; conditional logit is in Section 10.2.3 |
| Definition 10.1, p. 139 | Stochastic choice function with attributes | `AttributeSCF` |
| p. 139 | Large markets: observed shares equal the choice probabilities | A modelling assumption, not a claim |
| p. 140 | Attribute variation is menu variation on menus of a fixed size | `attributeMenu`, `claim_10_1_menu_form` |
| p. 140 | Labels do not matter | `LabelFree`, `claim_10_1_identical_attributes` |
| Footnote 2, p. 140 | The condition as printed forces equal shares if there are three or more goods | `LabelFreePrinted`, `claim_10_1_footnote_2_printed_false` |
| p. 140 | The assumption is harmless if brands are attributes | `claim_10_1_brands` |
| p. 140 | GARP and the transformation of McFadden (2005) to a discrete problem | Not formalised: cited, no statement given |
| Footnote 3, p. 140 | Complexity claim: the test of Kitamura and Stoye is NP-hard to implement (Smeulders, Cherchye and Rock) | Not formalised: cited computational-complexity result, no encoding or proof given |

## 10.2 Independent additive random utility (pp. 140-142)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 10.2, p. 140 | IARU | `IARURep`, `HasIARU` |
| Footnote 4, p. 141 | In a random utility model the distribution of the utilities must depend on the attributes | `claim_10_2_footnote_4` |
| Definition 10.3, p. 141 | Simple IARU | `DemandSystem`, `SimpleIARURep`, `HasSimpleIARU` |
| p. 141 | The map from utilities to shares | `simpleDemand`, `simpleDemand_rep` |
| p. 141 | Simple IARU is a special case of IARU | `claim_10_2_simple_is_iaru` |
| p. 141 | Simple IARU is an intermediate object of every IARU | `claim_10_2_intermediate` |
| Footnote 5, p. 141 | Quasilinear utility is a special case of IARU | `claim_10_6_quasilinear` |
| Footnote 5, p. 141 | Such a model cannot generate a linear demand schedule (Jaffe and Weyl) | Not formalised: cited, no precise statement or proof given |
| Section 10.2.3, p. 141 | Conditional logit, with intercepts | `logitDemand`, `claim_10_2_logit`, `claim_10_2_conditional_logit` |
| p. 142 | Every SCF with attributes that satisfies positivity is a mother logit | `claim_10_2_mother_logit` |

## 10.3 Identification (p. 142)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 142 | Identification of utility and shocks in IARU (Matzkin and others) | Not formalised: cited, the conditions are not stated |
| p. 142 | Partial identification with moment inequalities | Not formalised: survey of the literature |
| p. 142 | Simple IARU can be inverted after a normalisation | `claim_10_3_identified`, `claim_10_3_onto`, `claim_10_3_inversion` |

## 10.4 The WDZ lemma (pp. 142-143)

| Source | Claim | Lean |
| --- | --- | --- |
| Lemma 10.4, p. 143 | The social surplus is finite, differentiable and convex, and its gradient is the vector of shares | `lemma_10_4` |
| p. 143 | Direct check for logit; Euler's constant is missing in the printed surplus | `claim_10_4_logit`, `claim_10_4_logit_surplus` |
| p. 143 | Hotelling's lemma and Roy's identity as analogues | Text |

## 10.5 The WDZ theorem (pp. 143-145)

| Source | Claim | Lean |
| --- | --- | --- |
| Conditions (i)-(v), p. 143 | The five conditions | `TranslationInvariance`, `ZeroLimitDemand`, `SymmetricPartials`, `GrossSubstitutes`, `AlternatingSigns` |
| Theorem 10.5, p. 143 | Corrected: simple IARU iff (i), full limit demand, (iii) and the weak forms of (iv) and (v) | `theorem_10_5`, `simpleIARURep_of_conditions` |
| Theorem 10.5, p. 143 | Corrected, strict signs: simple IARU with a continuous positive density iff (i), full limit demand, (iii), (iv), (v) | `theorem_10_5_strict`, `theorem_10_5_printed_conditions` |
| Theorem 10.5, p. 143 | "If" as printed fails for every set with three or more goods | `theorem_10_5_printed_false_if` |
| Theorem 10.5, p. 143 | "If" as printed holds for two goods | `theorem_10_5_two_goods` |
| Theorem 10.5, p. 143 | "Only if" as printed fails: the signs need not be strict, and (ii) fails for one good | `theorem_10_5_printed_false_only_if`, `theorem_10_5_printed_false_one_good` |
| Section 10.5.2, p. 144 | Why the conditions are necessary | `SimpleIARURep.translationInvariance`, `SimpleIARURep.zeroLimitDemand`, `SimpleIARURep.symmetricPartials`, `SimpleIARURep.weak_signs`, `SimpleIARURep.strict_signs` |
| p. 144 | Symmetric partials are equivalent to `ρ = ∇V` | `claim_10_5_symmetric_iff_gradient` |
| p. 144 | Condition (i) follows from condition (iii) | `SymmetricPartials.translationInvariance` |
| p. 144 | Logit satisfies all conditions; its mixed partial derivatives | `claim_10_5_logit`, `mixedPartial_softmax` |
| Section 10.5.3, p. 144 | Symmetric partials and gross substitutes give a positive semi-definite Jacobian | `claim_10_5_posSemidef` |
| p. 144 | Symmetric partials and positive semi-definiteness iff `ρ` is the gradient of a convex function | `claim_10_5_convex_gradient` |
| Footnote 8, p. 144 | The conditions do not imply finite moments; without them the shares are the gradient of another function | `claim_10_5_infinite_moments`, `claim_10_5_footnote_8` |
| Definition 10.6, p. 144 | Cyclic monotonicity | `CyclicMonotonicity` |
| p. 145 | GEV models and related conditions (Smith) | Not formalised: cited |
| p. 145 | Perturbed utility satisfies (i)-(iii) and positive definiteness, but not (iv) and (v) | `theorem_10_11_only_if`, `claim_10_8_not_grossSubstitutes` |
| Section 10.5.4, p. 145 | Empirical tests of the conditions | Not formalised: survey |
| Footnote 9, p. 145 | The signs of the conditions in terms of prices | `claim_10_5_footnote_9` |

## 10.6 Patterns of substitution (pp. 145-148)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 145 | With quasilinear utility all goods are gross substitutes | `priceDemand`, `claim_10_6_substitutes`, `claim_10_6_strict_substitutes` |
| p. 145 | Proportional substitution in logit; equal elasticities | `claim_10_6_logit`, `claim_10_6_logit_elasticity` |
| Proposition 10.7, p. 145 | With i.i.d. shocks goods with equal demand have the same elasticity in the price of a third good | `proposition_10_7` |
| Section 10.6.1, p. 146 | Random coefficients are a mixed logit over linear utility functions | `RandomCoefficients`, `claim_10_6_random_coefficients`, `claim_10_6_random_coefficients_exists`, `claim_10_6_deterministic_coefficients` |
| p. 146 | Nonparametric identification and estimators (Fox and coauthors) | Not formalised: cited |
| Definition 10.8, p. 146 | Mixed polynomial logit | `HasMixedPolynomialLogit`, `HasMixedPolynomialLogitOfDegree`, `claim_10_6_linear_polynomials` |
| p. 146 | Saito's axioms for mixed polynomial logit of degree at most `d` | Not formalised: cited, the axioms are not stated |
| p. 146 | McFadden and Train: random utility is a limit of mixed polynomial logits; pointwise version | `claim_10_6_mcfadden_train_pointwise` |
| p. 146 | McFadden and Train: uniform version for compact `E` and continuous utility, with an instance | `claim_10_6_mcfadden_train_uniform`, `claim_10_6_mcfadden_train_instance` |
| p. 146 | The uniform version needs continuity | `claim_10_6_uniform_limit_continuous`, `claim_10_6_uniform_needs_continuity` |
| p. 146 | Chang, Narita and Saito: no uniform bound on the degrees, even if `E` is finite | `claim_10_6_bounded_degree` |
| p. 146 | Mixed probit with normal random intercepts is a probit | `claim_10_6_probit_intercepts` |
| Section 10.6.2, p. 147 | Pure characteristics models as the limit of vanishing noise | `PureCharacteristics`, `claim_10_6_pure_characteristics_limit` |
| p. 147 | Dominated products: positive demand in mixed logit, zero demand in pure characteristics models | `claim_10_6_dominated_positive`, `claim_10_6_dominated_zero` |
| p. 147 | The connection drawn by Lu and Saito; address models | Not formalised: cited |
| Section 10.6.3, p. 147 | Random coefficient models are quasilinear IARU, so that all goods are gross substitutes | `claim_10_6_mixed_is_iaru`, `claim_10_6_mixed_substitutes` |
| Example 10.9, p. 147 | Attention creates complementarities, corrected: the cost lies strictly between 1/2 and 1 | `example_10_9`, `claim_10_6_attention_not_iaru` |
| Example 10.9, p. 147 | With the printed cost 1/2 the agent is indifferent | `example_10_9_printed_false` |
| Footnote 10, p. 148 | Bregman divergences (Fosgerau and coauthors) | Not formalised: cited |

## 10.7 Dealing with endogeneity (pp. 148-149)

| Source | Claim | Lean |
| --- | --- | --- |
| (10.2), p. 148 | Inversion of the logit shares | `claim_10_7_logit_inversion`, `claim_10_7_logit_inversion_onto` |
| p. 148 | The naive regression, corrected: the price coefficient is biased towards zero but not zero | `claim_10_7_naive_regression`, `claim_10_7_naive_regression_bias`, `claim_10_7_naive_regression_printed_false` |
| p. 149 | Instrumental variables, population version | `claim_10_7_valid_instrument`, `claim_10_7_instrumental_variables`, `claim_10_7_instrument_relevance`, `claim_10_7_cost_shock` |
| p. 149 | Nested logit, (10.3) and the estimator of Berry, Levinsohn and Pakes | Not formalised: cited estimation methods, no claim proved in the text |

## 10.8 Perturbed utility (pp. 149-150)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 149 | With menu variation the general form of perturbed utility has no bite | `claim_10_8_no_bite`, `claim_10_8_no_bite_unique` |
| Definition 10.10, p. 149 | Simple perturbed utility | `IsSimpleCost`, `SimplePURep`, `HasSimplePU` |
| Theorem 10.11, p. 150 | Corrected: simple PU iff (i), full limit demand, (iii) and positive definiteness on the vectors with sum zero | `theorem_10_11`, `hasSimplePU_of_conditions` |
| Theorem 10.11, p. 150 | "Only if" as printed holds for two or more goods | `theorem_10_11_only_if` |
| Theorem 10.11, p. 150 | "If" as printed fails for every set with three or more goods | `theorem_10_11_printed_false` |
| p. 149 | Simple PU is weaker than simple IARU | `claim_10_8_posDef`, `claim_10_8_of_grossSubstitutes`, `claim_10_8_iaru`, `claim_10_8_not_grossSubstitutes` |
| p. 149 | Logit is a simple PU | `claim_10_8_logit` |
| p. 150 | Allen and Rehbeck: average demand comes from a representative agent | `HeterogeneousPU`, `claim_10_8_representative_agent`, `claim_10_8_heterogeneous_instance` |
| p. 150 | Allen and Rehbeck: the generalised WDZ lemma | `claim_10_8_generalised_wdz`, `claim_10_8_generalised_wdz_gradient` |
| p. 150 | Allen and Rehbeck: identification of utility indices and counterfactual bounds | Not formalised: cited, no statement given |

## Appendix A.10 (pp. 174-175)

| Source | Claim | Lean |
| --- | --- | --- |
| A.10.1, p. 174 | Versions of Theorem 10.5 without derivatives, and the reduction to Anderson, de Palma and Thisse | Not formalised: cited; `theorem_10_5` is proved directly |
| A.10.2, p. 174 | The formula for the shares with i.i.d. shocks | `claim_A_10_2_formula` |
| A.10.2, p. 174 | Equal shares imply equal net utilities: true for positive shares, false for zero shares | `claim_A_10_2_equal_utilities`, `proposition_10_7_step_printed_false` |
| A.10.3, p. 174 | Rockafellar's theorem for correspondences | Not formalised: cited |
| Theorem A.10.1, p. 175 | Cyclic monotonicity, symmetric and positive semi-definite Jacobian, gradient of a convex function | `theorem_A_10_1`, `theorem_A_10_1_continuous` |
