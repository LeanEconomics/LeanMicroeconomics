# Source map: Dynamic mechanism design (Chapter 11)

Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015), Chapter 11 (pp. 204-234). Lean names are relative to `Borgers.DynamicDesign`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 11.1 Introduction (pp. 204-205), claims on Section 11.2.1

| Source | Claim | Lean |
| --- | --- | --- |
| p. 204 | Aims of the chapter; dynamic information against dynamic allocations | not formalised (verbal) |
| p. 204 | A revenue-maximising seller benefits from screening sequentially | `claim_11_1_static_feasible`, `claim_11_1_sequential_ge_static`; strictly, `1/2` against at most `3/8`: `claim_11_1_sequential_gt_static`, `linModel_static_profit` |
| p. 204 | He does so with a menu of option contracts | `claim_11_2_option_menu` |

## Section 11.2.1 Sequential screening (pp. 205-218)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 205 | Ex ante type `τ` with `G`, `g > 0`; ex post type `θ` with `F(θ\|τ)`, `f(θ\|τ) > 0` on an interval that does not depend on `τ` | `SeqModel`, `SeqModel.F`, `SeqModel.post`; joint law `SeqModel.law`, `SeqModel.isProbabilityMeasure_law` |
| p. 205 | `F`, `f` continuously differentiable in `τ` with bounded derivatives; first-order stochastic dominance | `SeqModel.IsPrinted`; the parts used in the proofs `SeqModel.IsSmooth`, `SeqModel.IsStrictFOSD`, `SeqModel.HasContinuousDF`; instances `linModel_isPrinted`, `tieModel_isPrinted` |
| p. 205 | A higher `τ` is good news about `θ` | `SeqModel.IsSmooth.antitoneOn_F`, `claim_11_2_good_news` |
| pp. 205-206 | A payoff-relevant first signal is no gain in generality; formulas for `G` and `F` | `reducedKernel`, `claim_11_2_payoff_relevant_cdf`, `claim_11_2_payoff_relevant_law`, `claim_11_2_payoff_relevant_choice` |
| p. 206 | Private information is multidimensional, but the model is tractable (Section 2.4) | not formalised (verbal) |
| Definition 11.1, p. 206 | Direct mechanism | `SeqMechanism`, `SeqMechanism.IsUnitAlloc` |
| p. 206 | Domain of a direct mechanism if the support of `F(·\|τ)` depends on `τ` | not formalised (remark on another model) |
| pp. 206-207 | Decision rule `(σ₁, σ₂)` of the buyer; general dynamic mechanisms | `DynGame`, `DynStrategy`, `DynGame.IsOptimal`, `DynGame.IsExAnteOptimal` |
| Proposition 11.1, p. 207 | Dynamic revelation principle | `proposition_11_1`; if `σ` is only optimal ex ante `proposition_11_1_ex_ante` |
| p. 208 | The principle does not give truth-telling after a false first report | not formalised (verbal); that it holds anyway: `claim_11_2_truth_off_path` |
| p. 208 | `u(τ, θ)`, `Û(τ'\|τ)`, `U(τ)` | `SeqMechanism.u`, `SeqMechanism.Uhat`, `SeqMechanism.U` |
| Definition 11.2, pp. 208-209 | Incentive compatibility with respect to `θ` and `τ` | `SeqMechanism.IsICPost`, `SeqMechanism.IsICAnte`, `SeqMechanism.IsIC`; it says that truth-telling is optimal: `isIC_iff_truth_optimal`, `isExAnteOptimal_truth_iff` |
| Definition 11.3, p. 209 | Individual rationality | `SeqMechanism.IsIR` |
| Proposition 11.2, p. 209; (11.1), (11.2) | IC iff (11.1) and (11.2) | `proposition_11_2` |
| p. 210 | IC with respect to `τ` does not imply that `q` is increasing in `τ` | `claim_11_2_not_monotone` |
| Proposition 11.3, p. 210 | IC with respect to `θ`: monotonicity, envelope formula, transfers | `proposition_11_3`; slices of the mechanism are static ones: `SeqMechanism.isICPost_iff_slice` |
| pp. 210-211 | Why single crossing has no bite in the first period | not formalised (verbal); see `claim_11_2_not_monotone` |
| (11.3), p. 211 | `Û(τ'\|τ) = ∫ q(τ', θ)[1 - F(θ\|τ)] dθ` | corrected: `claim_11_2_equation_11_3`; `claim_11_2_equation_11_3_printed_false` |
| Lemma 11.1, pp. 211-212; (11.4) | `U` is increasing, Lipschitz, absolutely continuous | `lemma_11_1` |
| p. 212 | `Û(τ'\|τ)` is differentiable in `τ` under the integral | `SeqModel.IsSmooth.hasDerivAt_surplus` |
| Proposition 11.4(i), pp. 212-213; (11.5)-(11.7) | `U` is differentiable except at countably many points, with the envelope formula | `proposition_11_4_i_countable`, `proposition_11_4_i`; almost everywhere `proposition_11_4_i_ae`; at the lowest type `proposition_11_4_i_printed_false_at_end`; the general tools `envelope_countable`, `envelope_lipschitz_ftc` |
| pp. 212-213 | `U` is the integral of its derivative | `proposition_11_4_payoff` |
| Proposition 11.4(ii), pp. 212-213 | Revenue equivalence for the expected transfer | `proposition_11_4_ii` |
| p. 214 | `q` and one number determine all transfers | `claim_11_2_transfers_unique` |
| Proposition 11.5, p. 214 | Formula for `t(τ, θ)` and `t₀(τ)` | `proposition_11_5`, `SeqModel.fee`, `SeqModel.transfer` |
| Proposition 11.6, p. 215 | `q` increasing in both types is implementable | `proposition_11_6`, `proposition_11_6_transfer` |
| p. 214 | Monotonicity in `τ` is sufficient, not necessary | `claim_11_2_not_monotone` |
| p. 215 (not in the book) | Exact condition for incentive compatibility | `claim_11_2_ic_iff`; a sufficient condition weaker than that of Proposition 11.6: `SeqModel.implement_isIC` |
| Proposition 11.7, pp. 215-216 | IR iff `U(τ̲) ≥ 0` | `proposition_11_7` |
| (11.8), p. 216 | The seller's expected revenue as a function of `q` and `U(τ̲)` | `claim_11_2_equation_11_8` (with an opportunity cost `c`) |
| pp. 216-217 | `ψ(τ, θ)`; the hazard rate and the informativeness measure | `SeqModel.virt`, `SeqModel.virt_mul_density`, `SeqModel.IsSmooth.virt_le`; the interpretation is verbal |
| (11.9), pp. 216-217 | Pointwise maximisation | `SeqMechanism.IsFeasible.profit_le`, `claim_11_2_equation_11_9`, `SeqMechanism.IsPointwiseMax` |
| p. 216 | At an optimum `U(τ̲) = 0` | `proposition_11_8_iff` |
| Assumption 11.1, p. 217 | `ψ` is increasing in both types | `SeqModel.IsRegular`; instances `linModel_isRegular`, `linModel_isStrictRegular`, `tieModel_isRegular` |
| p. 217 | `ψ` is continuous | `claim_11_2_psi_continuous` (instance `linModel_continuousOn_virt_joint`); `claim_11_2_psi_continuous_printed_false` |
| p. 217 | The cut-off `p(τ)` exists; it is decreasing | `SeqModel.cutoff`, `claim_11_2_cutoff`, `claim_11_2_cutoff_antitone` |
| Proposition 11.8, pp. 217-218; (11.10)-(11.12) | The optimal mechanism, "if" | `SeqMechanism.IsCutoffMechanism`, `proposition_11_8`, `proposition_11_8_exists`; among all dynamic mechanisms `proposition_11_8_all_mechanisms` |
| Proposition 11.8, "only if" | Every optimal mechanism has this form | corrected: `proposition_11_8_iff`, `proposition_11_8_only_if`; `proposition_11_8_printed_false`, `proposition_11_8_ties_printed_false` |
| p. 218 | Implementation by a menu of option contracts | `optionMenu`, `optionStrategy`, `claim_11_2_option_menu` |

## Section 11.4 Remarks on the literature (pp. 231-232), claims on Section 11.2.1

| Source | Claim | Lean |
| --- | --- | --- |
| p. 231 | Section 11.2.1 follows Courty and Li (2000) | not formalised (attribution) |
| p. 232 | Regularity conditions that make the local approach valid are hard to satisfy in general (Battaglini and Lamba) | not formalised (remark on models with many periods) |
| pp. 231-232 | Other models and surveys | not formalised (attributions) |

## Section 11.5 Problems (a) and (b) (p. 233)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem (a) | The model: `τ` uniform, `F(θ\|τ) = θ + τ((θ - 1/2)² - 1/4)` | `problemModel`, `problemModel_F`, `problemModel_virt` |
| Problem (a)(i) | `ψ` is increasing in `τ` and `θ` | `problem_11_a_i` |
| Problem (a)(ii) | Without an opportunity cost the optimal mechanism is ex post efficient | `problem_11_a_ii` |
| Problem (a)(iii) | With an opportunity cost: the optimal mechanism; it is not ex post efficient | `problem_11_a_iii`, `problemCutoff`, `lt_problemCutoff` |
| Problem (b) | Characterisation of deterministic incentive compatible mechanisms | corrected: `problem_11_b`, `problem_11_b_monotone`; `problem_11_b_only_if_printed_false`, `problem_11_b_if_printed_false` |

## Endnotes of Chapter 11 (p. 238), Section 11.2.1 part

| Source | Claim | Lean |
| --- | --- | --- |
| Endnote 2 (p. 233) | Problem (b) illustrates an observation of Krähmer and Strausz (2011) | not formalised (attribution) |

## Section 11.2.2 The role of private information (pp. 219-224)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 219 | Information rents accrue only from the ex ante information | made precise by Propositions 11.9 and 11.10: `claim_11_2_same_payoffs`, `claim_11_2_no_private_information` |
| p. 219 | If the first signal is the true type plus noise, then the noise is the additional information | not formalised (motivating remark) |
| p. 219 | `θ = F⁻¹(γ\|τ)`: the payoff type is a compound of `τ` and `γ = F(θ\|τ)` | `SeqModel.quant`, `claim_11_2_type_from_signal` |
| p. 219 | The formulations with `(τ, θ)` and with `(τ, γ)` are isomorphic | `SeqModel.signal`, `SeqMechanism.toSignal`, `SeqMechanism.ofSignal`, `SeqMechanism.IsICSignal`, `claim_11_2_isomorphic` |
| p. 219 | `γ` is uniform on `[0, 1]` for every `τ`; `Pr(γ < γ₀ \| τ) = γ₀` | `claim_11_2_signal_uniform` |
| p. 219 | `γ` is stochastically independent of `τ` | `claim_11_2_signal_independent` |
| (11.13), (11.14), (11.16), p. 220 | The objective after the change of variables; `q*` maximises (11.13) iff `q̃*` maximises (11.16) | `objective`, `signalObjective`, `claim_11_2_equation_11_16` |
| (11.15), p. 220 | `ψ̃(τ, γ) = ψ(τ, F⁻¹(γ\|τ))` | `SeqModel.signal_virt` |
| pp. 220-221 | The derivative of `F⁻¹(γ\|τ)` in `τ` | `claim_11_2_quantile_deriv` (for almost every `γ`) |
| (11.17), p. 221 | `ψ̃` in terms of the quantile function | `claim_11_2_equation_11_17` |
| p. 221 | The model with an observable `γ`; `U(τ)`; incentive compatibility with observable `γ` | `SignalModel`, `SignalModel.U`, `SignalModel.Uhat`, `SignalModel.IsICObs`, `SignalModel.IsFeasibleObs`, `claim_11_2_utility_observable` |
| Proposition 11.9, pp. 221-222 | The envelope formula with observable `γ` | `proposition_11_9` |
| Proposition 11.9, proof, p. 222 | "Hence, `U` is differentiable" with the derivative `U'(τ)` | corrected: `proposition_11_9_deriv`; `proposition_11_9_proof_printed_false` |
| (11.18), (11.19), p. 222 | The seller's payoff is the expected virtual surplus minus `U(τ̲)` | `claim_11_2_equation_11_19` |
| p. 223 | A mechanism that is feasible with a private `γ` is feasible with a public `γ` | `claim_11_2_a_fortiori` |
| Proposition 11.10, p. 223 | Optimal with a private `γ` implies optimal with a public `γ` | `proposition_11_10`, `proposition_11_10_types` |
| p. 223 | The seller and the buyer get the same expected payoffs in both cases | `claim_11_2_same_payoffs` |
| p. 223 | Without private information at the contracting stage the seller extracts all gains from trade | `claim_11_2_no_private_information` |
| p. 223 | The result may fail without Assumption 11.1, if the optimal `q̃(τ, γ)` is not monotone in `γ` | `claim_11_2_public_optimum`, `claim_11_2_private_loss`; an explicit model `failModel`: `claim_11_2_extension_fails` |
| p. 223 | The result may fail with discrete ex ante types | `problem_11_c_vii` |
| p. 223 | The reverse of Proposition 11.10 is not true: transfers are pinned down only in expectation | `claim_11_2_reverse`, `claim_11_2_reverse_false` |
| p. 224 | The seller wants to disclose as much information as possible | `claim_11_2_disclosure` |
| p. 224 | The seller wants to contract as early as possible | `claim_11_2_contract_early` |

## Section 11.2.3 Sequential mechanism design (pp. 224-228)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 224 | `N` buyers with independent pairs of types | `profileLaw`, `profileSet`; the distributions and the supports may depend on the buyer |
| p. 225 | The revelation principle applies | `SeqAuctionGame.claim_11_2_many_revelation` |
| p. 225 | Direct mechanism `q : 𝒯 × Θ → Δ`, `t_i`; `Q_i`, `T_i`; incentive compatibility | `SeqAuction`, `SeqAuction.interim`, `SeqAuction.IsFeasible` |
| p. 225 | Propositions 11.3-11.7 carry over | `SeqAuction.claim_11_2_many_one_buyer` |
| p. 225 | The expected payment of buyer `i` | `SeqAuction.claim_11_2_many_payment` |
| p. 226 | The seller's total expected revenue | `SeqAuction.claim_11_2_many_revenue` |
| p. 226 | The allocation rule that gives the good to the largest positive `ψ_i` maximises the objective | `strictAlloc`, `topAlloc`, `topAlloc_optimal`, `pointwiseOpt_unique` |
| p. 226 | There are transfers for this rule if `Q_i` is increasing in both arguments | `SeqAuction.claim_11_2_many_implementable` |
| Assumption 11.2, p. 226 | `ψ_i` is increasing in `τ_i` and `θ_i` | `Assumption112`; instance `claim_11_2_many_instance` |
| p. 226 | Assumption 11.2 implies that `Q_i` is increasing in both arguments | `SeqAuction.claim_11_2_many_Q_monotone` |
| Proposition 11.11, pp. 226-227 | The optimal mechanisms | corrected: `SeqAuction.proposition_11_11`, with ties `SeqAuction.proposition_11_11_iff`; existence `SeqAuction.claim_11_2_many_optimal_exists`; `SeqAuction.claim_11_2_many_no_ties`; `proposition_11_11_printed_false`, `proposition_11_11_ties_printed_false` |
| Proposition 11.11(ii), p. 227 | The expected payments; `T_i(τ̲, θ̲)` is pinned down by `U_i(τ̲) = 0` | `SeqAuction.HasOptimalPayments`, `SeqAuction.claim_11_2_many_pinned_down` |
| p. 227 | Transfers that make the rule incentive compatible exist | `SeqAuction.implementRule`, `SeqAuction.claim_11_2_many_implementable` |
| p. 227 | The special case `(∂F_i/∂τ_i)/f_i = φ_i(τ_i)` | empty under the assumptions of p. 224: `claim_11_2_handicap_printed_false`; with supports that move with `τ_i`: `HandicapBuyer`, `claim_11_2_handicap_location` |
| p. 227 | The virtual valuation in the special case | `HandicapBuyer.claim_11_2_handicap_virtual` |
| p. 227 | Second round: bidding the valuation minus the premium is weakly dominant | `claim_11_2_handicap_dominant` |
| p. 227 | With `p_i(τ_i) = -(1 - G_i)/g_i · φ_i` and suitable fees the handicap auction implements the optimal rule | `HandicapBuyer.premium`, `handicapFee`, `claim_11_2_handicap_equilibrium`, `claim_11_2_handicap_optimal`; instance `claim_11_2_handicap_instance` |

## Section 11.3 Dynamic allocations (pp. 228-231)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 228 | One buyer with a constant valuation, `T` periods, discount factor `δ`; the utilities | `RepeatedMechanism.report`, `RepeatedMechanism.revenue` |
| Definition (without number), pp. 228-229 | Dynamic direct mechanism | `RepeatedMechanism` |
| Definition 11.5, p. 229 | Incentive compatibility | `RepeatedMechanism.IsIC` |
| Definition 11.6, p. 229 | Individual rationality | `RepeatedMechanism.IsIR` |
| p. 229 | The static optimum is the posted price `p*` (Proposition 2.5) | `Borgers.Screening.proposition_2_5_general` |
| Proposition 11.12, pp. 229-230 | Repeating the static optimum is optimal; the seller's utility is `p*(1 - F(p*))β` | `proposition_11_12`; for any static optimum `proposition_11_12_repeat`; different optima in different periods `proposition_11_12_general`; all optimal mechanisms `proposition_11_12_iff`; instance `proposition_11_12_uniform` |
| p. 230 | `β = (1 - δ^T)/(1 - δ)` | `discountSum`, `claim_11_3_beta` |
| Proposition 11.12, proof, p. 230 | The averages `(q̂ˢ, t̂ˢ)` are incentive compatible and individually rational; the payoff | `RepeatedMechanism.average`, `RepeatedMechanism.average_isFeasible_iff`, `RepeatedMechanism.revenue_eq` |
| p. 230 | The optimal mechanism does not respond to the buyer's behaviour | `claim_11_3_no_response` (unique optimal price, `δ > 0`) |
| p. 231 | After a refusal it is in the seller's interest to lower the price; both sides gain | `claim_11_3_lower_after_refusal` |
| p. 231 | After a purchase it is profitable to raise the price | false: `claim_11_3_raise_printed_false` |
| p. 231 | Any mechanism that responds to the buyer's behaviour is suboptimal | `claim_11_3_no_response`; no selling procedure earns more: `proposition_11_12_all_procedures` |
| p. 231 | The buyer takes into account how current behaviour affects future prices | `claim_11_3_waiting` |
| p. 231 | The mechanism is time inconsistent; both sides gain from renegotiation if `θ < p*` | `claim_11_3_lower_after_refusal` |
| p. 231 | The role of full commitment in applications | not formalised (verbal) |
| p. 231 | With several buyers the optimal static auction is repeated | `RepeatedAuction`, `claim_11_3_many_repeat` |
| p. 231 | The optimal auction is a second-price auction with a reserve price | corrected: `claim_11_3_many_second_price` for identically distributed types and an increasing virtual valuation, instance `claim_11_3_many_uniform`; `claim_11_3_many_printed_false` |

## Section 11.4 Remarks on the literature (pp. 231-232), claims on Sections 11.2.2-11.3

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 231-232 | Eső and Szentes (2007a, b): the decomposition of the information | not formalised (attribution); the decomposition is `claim_11_2_type_from_signal` |
| p. 232 | The decomposition is inverse transform sampling: `F⁻¹(γ\|τ)` with a uniform `γ` has the distribution `F(·\|τ)` | `SeqModel.map_quant` |
| p. 232 | Baron and Besanko (1984), Laffont and Tirole (1988, 1990, 1993), Bester and Strausz (2001, 2007): false dynamics, models without commitment, revelation principle | not formalised (attributions); the result on false dynamics is `proposition_11_12` |
| p. 232 | Mixed models, efficiency, dynamic populations | not formalised (attributions) |

## Section 11.5 Problems (c) and (d) (pp. 233-234)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem (c), p. 233 | Two ex ante types; printed `F(θ\|τ_H) = F(θ\|τ_L) = θ` | corrected to `F(θ\|τ_L) = √θ`: `TwoScheme`, `TwoScheme.IsFeasibleObs`, `TwoScheme.IsFeasiblePriv`; `problem_11_c_printed_false` |
| Problem (c)(i) | `γ` is uniform and independent of `τ` | `problem_11_c_i`, `problem_11_c_i_instance` |
| Problem (c)(ii) | The optimal allocation with observable `γ` | `problem_11_c_ii` (up to probability zero), `obsScheme` |
| Problem (c)(iii) | Type `τ_H` has the expected utility `1/12` | `problem_11_c_iii` |
| Problem (c)(iv), p. 234 | The payments `t̃_L` with a private `γ` | `problem_11_c_iv` |
| Problem (c)(v) | Type `τ_H` misreports `γ ∈ (1/4, 1/2)` after the report `τ_L` | `problem_11_c_v`, `problem_11_c_best` |
| Problem (c)(vi) | The utility exceeds that of `τ_L` by `11/96 > 1/12` | `problem_11_c_vi` |
| Problem (c)(vii) | The higher rent with a private `γ`; relation to Proposition 11.10 | `problem_11_c_vii`, `privScheme`, `TwoScheme.IsFeasiblePriv.rent_ge` |
| Problem (d), p. 234 | Discrete types `τ, σ ∈ {1, 3}`, opportunity cost `1/2` | `SignalScheme`, `SignalScheme.IsFeasible`, `SignalScheme.IsOptimal` |
| Problem (d)(i) | Lying off the path | `problem_11_d_i` |
| Problem (d)(ii) | The optimal mechanism | corrected: `problem_11_d_ii`, `fourScheme`; `problem_11_d_ii_printed_false` |
| Problem (d)(iii) | Without the signal `σ` always selling is optimal | `NoSignalScheme`, `problem_11_d_iii_values`, `problem_11_d_iii` |
| Problem (d)(iv) | The buyer is worse off with the private signal | `problem_11_d_iv` |

## Endnotes of Chapter 11, Sections 11.2.2-11.5

| Source | Claim | Lean |
| --- | --- | --- |
| Endnote 1 (p. 228) | With different discount factors the gains from trade are infinite | `endnote_11_1` |
| Endnote 3 (p. 234) | Problem (c) illustrates an observation of Krähmer and Strausz (2014) | not formalised (attribution) |
| Endnote 4 (p. 234) | Problem (d) illustrates an observation of Krähmer and Strausz (2008) | not formalised (attribution) |
