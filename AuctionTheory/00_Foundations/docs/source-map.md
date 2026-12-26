# Source map: Foundations (Appendices A-D and F)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Appendices A-D (pp. 269-288) and F (pp. 295-298). Lean names are relative to `Krishna.Foundations`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Appendix A, Continuous Distributions (pp. 269-273)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 269 | Distributions with support `[0, ω]`, `ω = ∞` allowed (footnote 1) | `ValueDist`, `openSupport`, `closedSupport`, `upperEnd` |
| (A.1) | `F(x) = Prob[X ≤ x]` | `ValueDist.F_eq_measureReal`, `ValueDist.F_eq_cdf` |
| p. 269 | `F` nondecreasing, `F(0) = 0`, `F(ω) = 1`, `F(x) → 1` if `ω = ∞` | `ValueDist.F_mono`, `ValueDist.F_zero`, `ValueDist.F_eq_one`, `ValueDist.F_tendsto_atTop`, `ValueDist.F_tendsto_upperEnd` |
| p. 269 | `F` increasing and continuous; `f = F'`; `f` positive on `(0, ω)` | `ValueDist.F_strictMonoOn`, `ValueDist.F_continuous`, `ValueDist.hasDerivAt_F`, `ValueDist.f_pos_of_mem` |
| pp. 269-270 | `E[X] = ∫ x f(x) dx`, `E[γ(X)] = ∫ γ(x) f(x) dx = ∫ γ dF` | `ValueDist.mean_eq`, `ValueDist.integral_law_openSupport` |
| p. 270 | `E[X \| X < x] = (1/F(x)) ∫₀ˣ t f(t) dt` is the conditional expectation | `ValueDist.condMeanBelow`, `ValueDist.condMeanBelow_eq_cond`, `ValueDist.condBelow_eq_cond` |
| (A.2) | `F(x) E[X \| X < x] = ∫₀ˣ t f(t) dt = x F(x) - ∫₀ˣ F(t) dt` | `ValueDist.equation_A_2`, `ValueDist.condMeanBelow_eq` |
| Figure A.1 | `F(x) E[X \| X < x]` is the area above the curve `F` | `ValueDist.figure_A_1` |
| p. 270 | Hazard rate, as an instantaneous conditional probability | `ValueDist.hazardRate`, `ValueDist.hazardRate_eq_limit` |
| p. 271 | `λ(x) → ∞` as `x → ω`: false as printed (correction 1) | `ValueDist.hazardRate_tendsto_printed_false`, `hazardRate_tendsto_printed_false_finite`, `ValueDist.hazardRate_unbounded`, `ValueDist.hazardRate_tendsto_atTop` |
| p. 271 | `-λ(x) = d/dx ln(1 - F(x))` | `ValueDist.hasDerivAt_log_one_sub_F` |
| (A.3) | `F(x) = 1 - exp(-∫₀ˣ λ(t) dt)` | `ValueDist.equation_A_3` |
| (A.4) | `∫₀ˣ λ(t) dt` is finite for `x < ω` and diverges as `x → ω` | `ValueDist.integral_hazardRate`, `ValueDist.equation_A_4` |
| p. 271 | Every function satisfying these conditions is the hazard rate of the distribution (A.3) | `ValueDist.exists_dist_of_hazardRate`, `ValueDist.density_of_nonneg_hazardRate`, `ValueDist.F_eq_of_hazardRate_eq` |
| p. 271 | `E[X] = E[1/λ(X)]` | `ValueDist.mean_eq_integral_inv_hazardRate`, `ValueDist.lintegral_inv_hazardRate` |
| p. 271 | A constant hazard rate gives the exponential distribution, with mean `1/λ` | `ValueDist.F_of_const_hazardRate`, `ValueDist.expDist_F`, `ValueDist.expDist_hazardRate`, `ValueDist.expDist_mean` |
| p. 271 | Reverse hazard rate, `σ(x) = d/dx ln F(x)` | `ValueDist.reverseHazardRate`, `ValueDist.hasDerivAt_log_F` |
| Footnote 2 | Alternative name of the reverse hazard rate | Terminology, not formalised |
| (A.5) | `F(x) = exp(-∫ₓ^ω σ(t) dt)` | `ValueDist.equation_A_5` |
| (A.6) | `∫ₓ^ω σ(t) dt` is finite for `x > 0` and diverges as `x → 0` | `ValueDist.integral_reverseHazardRate`, `ValueDist.equation_A_6` |
| p. 272 | Every function satisfying these conditions is the reverse hazard rate of the distribution (A.5) | `ValueDist.exists_dist_of_reverseHazardRate`, `ValueDist.density_of_nonneg_reverseHazardRate` |
| p. 272 | Joint density: `Prob[x' ≤ X ≤ x'', y' ≤ Y ≤ y''] = ∫∫ f(x, y) dx dy` | `JointDist`, `JointDist.prob_rectangle` |
| p. 272 | Marginal densities | `JointDist.margX`, `JointDist.margY`, `JointDist.map_fst_law`, `JointDist.map_snd_law`, `JointDist.margX_eq` |
| p. 272 | `X`, `Y` independent if and only if `f(x, y) = f_X(x) f_Y(y)` | `JointDist.indepFun_iff`, `JointDist.product_indepFun`, `JointDist.sumDist_not_indep` |
| p. 272 | Conditional density of `Y` given `X = x` | `JointDist.condDensity`, `JointDist.condDist`, `JointDist.condDensity_of_indep` |
| p. 272 | Conditional expectation `E[Y \| X = x]` | `JointDist.condMean`, `JointDist.condDist_mean`, `JointDist.condExpect_eq_condExp` |
| p. 273 | Law of iterated expectation `E_X[E_Y[Y \| X]] = E_Y[Y]` | `JointDist.iterated_expectation`, `JointDist.iterated_expectation_fun` |
| p. 273 | Extension to any finite number of variables | `iterated_expectation_general` (iterated expectation, for σ-finite spaces such as `Fin n → ℝ`) |
| p. 273, Notes | Bibliographic remarks | Not formalised |

## Appendix B, Stochastic Orders (pp. 275-279)

| Source | Claim | Lean |
| --- | --- | --- |
| Footnote 1 | Each order is reflexive and transitive | `ValueDist.FirstOrderDominates.refl`, `ValueDist.FirstOrderDominates.trans`, `ValueDist.HazardRateDominates.refl`, `ValueDist.HazardRateDominates.trans`, `ValueDist.ReverseHazardRateDominates.refl`, `ValueDist.ReverseHazardRateDominates.trans`, `ValueDist.LikelihoodRatioDominates.refl`, `ValueDist.LikelihoodRatioDominates.trans`, `ValueDist.SecondOrderDominates.refl`, `ValueDist.SecondOrderDominates.trans` |
| (B.1) | First-order stochastic dominance, `F(z) ≤ G(z)` on `[0, ω]` | `ValueDist.FirstOrderDominates`, `ValueDist.firstOrderDominates_iff` |
| p. 275 | `E[γ(X)] - E[γ(Y)] = -∫ γ'(z)(F(z) - G(z)) dz` | `ValueDist.integral_sub_integral_eq`, `ValueDist.integral_eq_tail` |
| p. 275 | `E[γ(X)] ≥ E[γ(Y)]` for increasing `γ`; `E[X] ≥ E[Y]` | `ValueDist.FirstOrderDominates.integral_mono`, `ValueDist.FirstOrderDominates.mean_le`, `ValueDist.firstOrderDominates_of_integral`, `ValueDist.FirstOrderDominates.coupling` |
| p. 276 | Hazard rate dominance implies first-order dominance | `ValueDist.HazardRateDominates`, `ValueDist.HazardRateDominates.firstOrderDominates` |
| p. 276 | Reverse hazard rate dominance implies first-order dominance | `ValueDist.ReverseHazardRateDominates`, `ValueDist.ReverseHazardRateDominates.firstOrderDominates` |
| (B.2) | Likelihood ratio dominance; `f/g` nondecreasing | `ValueDist.LikelihoodRatioDominates`, `ValueDist.likelihoodRatioDominates_iff_monotoneOn` |
| p. 276, Figure B.1 | Under likelihood ratio dominance `f` and `g` cross only once | `ValueDist.LikelihoodRatioDominates.single_crossing` |
| p. 277 | Equivalent forms of (B.2) | `ValueDist.likelihoodRatioDominates_iff_up`, `ValueDist.likelihoodRatioDominates_iff_down`, `ValueDist.likelihoodRatioDominates_iff_mul` |
| p. 277 | `(1 - F)/f ≥ (1 - G)/g`; likelihood ratio dominance implies hazard rate dominance | `ValueDist.LikelihoodRatioDominates.one_sub_div`, `ValueDist.LikelihoodRatioDominates.hazardRateDominates` |
| pp. 277-278 | `F/f ≤ G/g`; likelihood ratio dominance implies reverse hazard rate dominance | `ValueDist.LikelihoodRatioDominates.F_div`, `ValueDist.LikelihoodRatioDominates.reverseHazardRateDominates` |
| Figure B.2 | The implications among the four orders; none can be reversed | `ValueDist.figure_B_2`, `ValueDist.figure_B_2_strict_reverse`, `ValueDist.figure_B_2_strict_hazard`, `ValueDist.powerDist_likelihoodRatioDominates` |
| p. 278 | Mean-preserving spreads; `E[X] = E[Y]` | `ValueDist.IsSpreadOf`, `ValueDist.IsSpreadOf.mean_eq` |
| pp. 278-279 | `E[U(Y)] ≤ E[U(X)]` for concave `U` if `G` is a mean-preserving spread of `F` | `ValueDist.IsSpreadOf.secondOrderDominates` |
| p. 279 | Second-order dominance is equivalent to being a mean-preserving spread (stated without proof) | `ValueDist.SecondOrderDominates`, `ValueDist.secondOrderDominates_iff_isSpreadOf`, `meanPreservingSpread_of_min` |
| p. 279 | Second-order dominance is equivalent to `∫₀ˣ G ≥ ∫₀ˣ F` with equality at `ω` (stated without proof) | `ValueDist.secondOrderDominates_iff_integralCondition`, `ValueDist.secondOrderDominates_iff_of_finite`, `ValueDist.peakedDist_secondOrderDominates` |
| p. 279, Notes | Bibliographic remarks | Not formalised |

## Appendix C: Order statistics (pp. 281-284)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 281 | order statistics as a decreasing rearrangement | `orderStat`, `orderStats`, `exists_orderStat_rearrangement`, `orderStat_le_iff` |
| p. 281 | the law and the distribution function `F_k` of `Y_k` for `n` independent draws | `orderStatLaw`, `orderStatCDF`, `map_orderStat_pi`, `orderStatCDF_eq` |
| p. 281 | `Y₁ ≤ y` iff every `X_k ≤ y` | `orderStat_one_le_iff` |
| (C.1), p. 281 | `F₁ = F^n` | `equation_C_1`; any law: `orderStatCDF_one` |
| p. 281 | density of `Y₁` | `claim_C_c`; any law without atoms: `orderStatLaw_one`; expectations: `integral_orderStat_one_eq` |
| p. 281 | dominance of `F` over `G` implies that of `F₁` over `G₁` | `claim_C_b` (every `k`); any laws: `orderStatCDF_le_of_cdf_le` |
| p. 282 | probability that exactly a given set of draws exceeds `y` | `orderStat_measure_filter_eq` |
| (C.2), p. 282 | `F₂`, both lines | `equation_C_2`; any law: `orderStatCDF_two'`, `orderStatCDF_two`; every `k`: `orderStatCDF_eq_sum` |
| (C.3), p. 282 | density of `Y₂` | `equation_C_3`; expectations: `integral_orderStat_two_eq` |
| p. 282 | dominance of `F` over `G` implies that of `F₂` over `G₂` | `claim_C_b` |
| p. 282 | `F₂^{(n)} = n F₁^{(n-1)} - (n-1) F₁^{(n)}` | `claim_C_a`; as measures: `orderStatLaw_two_add` |
| (C.4), p. 282 | the same relation between densities | `equation_C_4` |
| p. 282 | the same relation between expectations | `claim_C_d`; any law with a finite mean: `integral_orderStat_two`; without a finite mean: `lintegral_orderStat_two` |
| (C.5), p. 282 | `f₂^{(n)} = n (1 - F) f₁^{(n-1)}` | `equation_C_5` |
| p. 282 | the order statistics are not independent | `claim_C_j` |
| pp. 282-283 | joint density of all `n` order statistics | `claim_C_i`; any law without atoms: `map_orderStats_pi` |
| p. 283 | joint density of `(Y₁, Y₂)` | `claim_C_f`; any law without atoms: `lintegral_orderStat_one_two` |
| p. 283 | conditional density of `Y₂` given `Y₁ = y` as a ratio | `claim_C_e` |
| p. 283 | density of `Y₁^{(n-1)}` conditional on `Y₁^{(n-1)} < y` | `claim_C_g` |
| (C.6), p. 283 | the two conditional laws agree | `equation_C_6`; any law without atoms: `condDistrib_orderStat_two`, `map_orderStat_one_two_eq_compProd` |
| pp. 283-284 | joint density of the order statistics of symmetric nonindependent variables | `claim_C_h`; without densities: `map_orderStats_of_symmetric` |
| Notes, p. 284 | references, and the reversed convention in statistics | not formalised (verbal) |

## Appendix F: Games of incomplete information (pp. 295-298)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 295 | game, Nash equilibrium | `Game`, `IsNash`, `isNash_iff` (MWG's definitions) |
| p. 295 | game of incomplete information, strategies, distribution of signals | `SignalStructure`, `IsPosterior`, `IncompleteGame`, `playAt`; existence: `exists_signalStructure`; independent signals: `SignalStructure.indep`, `iidSignals` |
| p. 296 | dominance, dominant strategy, dominant strategy equilibrium, undominated strategy | `IncompleteGame.Dominates`, `IncompleteGame.IsDominant`, `IncompleteGame.IsDominantEq`, `IncompleteGame.IsUndominated` |
| p. 296 | what the definition of dominance implies | `IncompleteGame.isDominant_iff`, `IncompleteGame.IsDominant.unique`, `IncompleteGame.IsDominant.isUndominated`, `claim_F_g` |
| (F.1), p. 296 | Bayesian-Nash equilibrium | `IncompleteGame.interim`, `IncompleteGame.IsBNE`, `IncompleteGame.IsBNEOn` |
| (F.2), p. 296 | (F.1) implies ex ante optimality | `IncompleteGame.IsExAnteEq`, `IncompleteGame.equation_F_2`, `IncompleteGame.equation_F_2_on` |
| p. 296 | (F.2) implies (F.1) almost surely | `IncompleteGame.equation_F_1_ae`, `IncompleteGame.equation_F_1_ae_countable`, `IncompleteGame.equation_F_1_ae_continuous` |
| p. 296 | the definitions with finitely many signals: MWG, Section 8.E | `IncompleteGame.isExAnteEq_iff_toMWG`, `IncompleteGame.toMWG_isBNE_iff`, `IncompleteGame.isBNE_iff_toMWG`, `IncompleteGame.exists_toMWG_eq` |
| p. 297 | ex post equilibrium | `IncompleteGame.NoRegret`, `IncompleteGame.IsExPost` |
| p. 297 | the actions are a Nash equilibrium of `G(x)` for every `x` | `IncompleteGame.claim_F_a` |
| p. 297 | an ex post equilibrium does not depend on the distribution of signals | `IncompleteGame.claim_F_b`, `IncompleteGame.NoRegret.isExPost` |
| p. 297 | every dominant strategy equilibrium is an ex post equilibrium | `IncompleteGame.claim_F_c` |
| p. 297 | every ex post equilibrium is a Bayesian-Nash equilibrium | `IncompleteGame.claim_F_d` |
| p. 297 | the chain of inclusions; both can be strict | `IncompleteGame.claim_F_e`, `matchGame_isDominantEq`, `claim_F_e_strict_left`, `claim_F_e_strict_right` |
| p. 297 | undominated equilibrium | `IncompleteGame.IsUndominatedEq`, `IncompleteGame.IsDominantEq.isUndominatedEq` |
| Notes, pp. 297-298 | history of the concepts and references | not formalised (verbal) |
| Notes, p. 298 | interim dominance is weaker than dominance | corrected: `IncompleteGame.InterimDominates`, `IncompleteGame.claim_F_f`; as printed: `claim_F_h_printed_false`; the converse fails: `claim_F_i` |

## Appendix D: Affiliated random variables (pp. 285-288)

| Source | Claim | Lean |
| --- | --- | --- |
| (D.1), p. 285 | affiliation inequality, on a product of intervals and on the whole space | `Affiliated`, `AffiliatedOn`, `affiliated_indicator_iff` |
| p. 285, fn. 1 | `f` is affiliated iff `ln f` is supermodular | `affiliatedOn_iff_log_supermodular` |
| (D.2), p. 285 | for positive `C²` densities (D.1) is equivalent to nonnegative off-diagonal second derivatives of `ln f` | `equation_D_2_iff`, `equation_D_2_iff_closure`, `affiliated_prod_iff_deriv` |
| p. 285, consequence of (D.1) | it is enough to vary two coordinates at a time (positive densities) | `affiliatedOn_pi_iff_pairwise`, `affiliated_prod_iff` |
| p. 285, consequence of (D.1) | independent variables are affiliated; products; nondecreasing transformations | `affiliated_of_independent`, `affiliated_of_independent_two`, `Affiliated.mul`, `affiliated_finset_prod`, `Affiliated.comp_monotone`, `Affiliated.change_of_variables`, `AffiliatedLaw.map_monotone` |
| Figure D.1, p. 286 | picture of the join and the meet | not formalised (figure) |
| pp. 285-288, used without statement | four functions theorem on `ℝⁿ` | `affiliatedLaw_of_linearOrder`, `AffLE.prod`, `AffLE.pi`, `integral_mul_integral_le_of_four` |
| pp. 286-288, used without statement | a subset of affiliated variables is affiliated | `Affiliated.integral_right`, `AffiliatedOn.integral_right`, `Affiliated.marginal_pi`, `Affiliated.integral_Iic_right`, `map_fst_withDensity_ofReal`, `AffLE.map` |
| p. 286, display | joint density of `X₁, Y₁, ..., Yₙ₋₁` is `(n-1)! f` on the ordered region | `orderStatDensity`, `map_orderStat_withDensity` |
| p. 286, bullet | `X₁, Y₁, ..., Yₙ₋₁` are affiliated | `affiliated_orderStatDensity` |
| p. 286 and p. 88 | `X₁` and `Y₁` are affiliated; their joint density | `affiliated_firstOrderStatDensity`, `affiliatedOn_firstOrderStatDensity`, `map_firstOrderStat_withDensity`, `firstOrderStatDensity_eq` |
| p. 286, display before (D.3) | cross inequality for two variables | `affiliated_prod_iff`, `Affiliated.cross_le` |
| (D.3), p. 286 | ratio `f(x, y')/f(x, y)` nondecreasing in `x`, and the converse | `equation_D_3`, `equation_D_3_iff` |
| (D.4), p. 287 | the same for conditional densities, and the converse | `equation_D_4`, `equation_D_4_iff`, `condDensity_cross_le` |
| p. 287 | monotone likelihood ratio property | `condDensity_likelihood_ratio_monotoneOn` |
| p. 287, first bullet | hazard rate dominance | `condDensity_hazard_rate_le`, `condDensity_mul_integral_Ioi_le` |
| p. 287, second bullet; (6.1), p. 88 | reverse hazard rate dominance | `condDensity_reverse_hazard_rate_le`, `condDensity_mul_condCdf_le` |
| p. 287, third bullet | first-order stochastic dominance | `condCdf_antitone` |
| p. 287, last paragraph | several conditioning variables | the same theorems, whose conditioning variable is in any lattice `α`; `affLE_condDensity` |
| p. 288 | `E[Y \| X = x]` is nondecreasing | `condMean_id_mono` |
| p. 288 | `X` and `Y` are nonnegatively correlated | `covariance_nonneg_of_affiliated`, `affiliated_integral_mul_le` |
| p. 288; (6.2), p. 88 | `E[γ(Y) \| X = x]` is nondecreasing | `condMean_mono`, `condMean_mono_real` |
| p. 288, bullet | `E[γ(X) \| xᵢ' ≤ Xᵢ ≤ xᵢ'' for all i]` is nondecreasing in every endpoint | `boxMean_mono`, `boxMean_monotoneOn`, `boxMean_mono_of_pos`, `AffiliatedLaw.integral_cond_le` |
| p. 288, form used in Chapters 6-8 | some variables fixed, the others in a set or box | `condMeanOn_mono`, `condMeanOn_Iio_mono` |
| Notes, p. 288 | FKG inequality | `AffiliatedLaw.integral_mul_integral_le`, `affiliated_integral_mul_le` |
| Notes, p. 288 | history and terminology | not formalised (verbal) |
| p. 87 | affiliation is stronger than positive correlation | `correlation_not_affiliation` |
| Examples 6.1 and 6.2, pp. 90, 96 | the signals are affiliated (instances) | `affiliated_mineralRights`, `affiliated_commonValue`, `affiliated_sharedNoise` |

## Appendix D joined to Appendices A, B, C and F (`AffiliationBridge`)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 286; Appendix C | `orderStats` sorts in decreasing order | `isDecreasingSort_orderStats` |
| pp. 88, 286 | density of `Xᵢ` and the order statistics of the others, any bidder `i` | `map_orderStats_tail_withDensity`, `map_orderStats_others_withDensity` |
| pp. 88, 286 | density of `(Xᵢ, Y₁)`, any bidder `i` | `map_orderStat_one_others_withDensity`, `condMass_firstOrderStatDensity` |
| pp. 88, 286 | these variables are affiliated | `affiliated_orderStats_others`, `affiliated_orderStat_one_others` |
| p. 287; Appendices A, B | conditional distribution as a `ValueDist` | `condValueDist`, `valueDist_cond_eq`, `JointDist.cond_eq` |
| p. 287; Appendix B | all four stochastic orders between conditional distributions | `likelihoodRatioDominates_of_affiliated`, `condValueDist_orders_of_affiliated`, `condValueDist_likelihoodRatioDominates`, `JointDist.condDist_orders_of_affiliated` |
| pp. 87-88, 295-296 | signal structure of a joint density, conditional expectations as integrals | `densitySignals`, `isPosterior_densityPost`, `integral_densitySignals_post`, `setIntegral_densitySignals_post` |
| (F.1), p. 296 | interim payoffs under a joint density | `interim_densitySignals` |
| p. 88 | `G(· \| x)` and `g(· \| x)` of the highest signal of the others | `map_orderStat_one_densitySignals_post`, `integral_orderStat_one_densitySignals_post`, `measureReal_orderStat_one_densitySignals_post` |
| p. 288; (6.2), p. 88 | interim expectations of nondecreasing functions are nondecreasing | `integral_densitySignals_post_mono` |
| instance | dependent, symmetric, affiliated signals satisfy the hypotheses | `pairSquareDensity_spec`, `mem_positiveSignals_pairSquareDensity` |
