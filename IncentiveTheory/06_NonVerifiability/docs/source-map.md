# Source map: Non-verifiability (Chapter 6)

Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001, Chapter 6 (pp. 231-254). Lean names are relative to `Incentives.NonVerifiability`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 6.1 Introduction (pp. 231-232)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 231 | two states of nature, common probabilities, state not verifiable | the model `BasicModel` of Chapter 2 is reused |
| p. 231, quotation of Williamson | transaction costs from non-verifiability | not formalised (verbal) |
| p. 231, footnote 1 | bargaining power in Chapter 2 | not formalised (verbal) |
| p. 232 | summary of the results | proved in the sections below |

## 6.2 No contract at date 0 and ex post bargaining (pp. 233-234)

| Source | Claim | Lean |
| --- | --- | --- |
| Figures 6.1, 6.2 | timing | not formalised (illustration) |
| p. 233 | take-it-or-leave-it offers give the first-best outputs and no rent | `claim_6_offer_spe`, `firstBest_spec` |
| p. 234, problem (P) | the Nash bargaining problem; needs the participation constraints | `IsRational`, `equation_6_1_printed_false` |
| (6.1), (6.2) | transfer and output of the Nash solution, unique | `equation_6_1_2` |
| (6.3) | equal shares of the first-best surplus | `equation_6_3` |
| p. 234 | waiting is detrimental if bargaining power is lost | `claim_6_waiting_detrimental` |
| p. 234, Remark | any efficient bargaining gives the first-best output | `claim_6_efficient_bargaining` |
| p. 234, Remark | Rubinstein's alternating offers | not formalised here; the solution is in `GameTheory/06_BargainingGames` |

## 6.3 Incentive compatible contract (pp. 234-236)

| Source | Claim | Lean |
| --- | --- | --- |
| (6.4), p. 235 | nonlinear prices and truthful menus are equivalent | `equation_6_4` |
| Figure 6.3 | timing | not formalised (illustration) |
| p. 235 | with two types and a risk-neutral agent the first best is attained ex ante | `claim_6_exAnte_firstBest` |
| pp. 235-236, footnote 2 | the ex post transfers are not incentive compatible | `footnote_6_2` |
| p. 236 | generalisation to several types and costs `C(q, θ)` "only if" `C_θq > 0` | `claim_6_residual_claimant`, `claim_6_spenceMirrlees_printed_false`, `claim_6_implementable_two_types` |
| p. 236 | inefficiency under non-responsiveness | `claim_6_nonresponsive` |
| p. 236 | ex ante contracting fails to be efficient with a risk-averse agent | `claim_6_riskAverse_inefficient` |

## 6.4 Nash implementation (pp. 236-246)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 6.1 | mechanism | `TwoPartyMechanism` |
| (6.5), (6.6) | first-best rule | `firstBestRule`, `firstBest_spec`; general utilities: hypotheses `OutputMax` of `proposition_6_2_general` |
| (6.7), (6.8) | Nash equilibrium of a mechanism | `IsNash`, `equation_6_7_8` |
| p. 237 | implementation in Nash equilibrium | `Implements` |
| p. 237, footnote 3 | pure strategies without loss of generality | true for implementation: `footnote_6_3`; false for uniqueness: `footnote_6_3_unique_printed_false` |
| Definition 6.2 | direct mechanism | `TwoPartyDirect` |
| Definition 6.3 | truthful mechanism | `Truthful` |
| Definition 6.4 | implementation by a direct mechanism | `ImplementsDirect` |
| (6.9), (6.10) | Nash incentive constraints | `equation_6_9_10` |
| Proposition 6.1 | revelation principle for Nash implementation | `proposition_6_1` |
| p. 239 | few restrictions on implementable rules | `claim_6_implementable_iff`, `claim_6_noTrade_implements` |
| Figure 6.4, p. 240 | the no-trade mechanism: all its equilibria | `noTradeMech`, `claim_6_figure_6_4` |
| p. 240 | the two equilibria are not Pareto ranked | `claim_6_not_pareto_ranked` |
| p. 240, footnote 4 | Demski and Sappington | not formalised (citation) |
| Definition 6.5 | unique implementation | `UniquelyImplements` |
| p. 241 | extended message spaces | not formalised (verbal); mechanisms are general in Definition 6.5 |
| Figure 6.5, (6.11)-(6.16) | mechanism with general punishments | `boxMech`, `BoxConditions` |
| p. 242 | (6.15), (6.16) are the only way to break the other equilibria | `equation_6_15_iff`, `equation_6_16_iff` |
| p. 242 | (6.11)-(6.16) suffice for unique implementation | `BoxConditions.unique`, `BoxConditions.unique_mixed` |
| Proposition 6.2 | unique Nash implementation of the first best | `proposition_6_2`, `proposition_6_2_mixed`; instance `proposition_6_2_instance` |
| Figure 6.6, p. 243 | regions `C`, `E`, `D` | `regionC`, `regionE`, `regionD`, `box_basic_iff`, `claim_6_E_nonempty_iff`, `claim_6_C_output`, `claim_6_D_subset`, `claim_6_D_above` |
| p. 236 | the mechanism also works for `S(q, θ)`, `C(q, θ)` and under non-responsiveness | `box_exists_iff`, `proposition_6_2_general`, `proposition_6_2_reverse`, `proposition_6_2_nonresponsive` |
| Definition 6.6 | monotonic rule | `CondP`, `CondA`, `Monotonic` |
| p. 244, footnote 5 | the equivalent definition by preferences | `footnote_6_5` |
| p. 244 | the first best is monotonic; (P) cannot hold when `V` does not depend on the state | `claim_6_firstBest_monotonic`, `claim_6_no_condP` |
| Proposition 6.3, (6.17)-(6.20) | unique Nash implementation implies monotonicity | `proposition_6_3`, `proposition_6_3_full` |
| p. 245 | the mechanism contains an allocation "worse for both agents" | `claim_6_worse_for_both_printed_false` |
| pp. 245-246 | sufficiency with three or more agents (Maskin) | not formalised here; `proposition_23_BB_3` in `MWGMechanismDesign`, `proposition_187_2` in `ORImplementation` |
| p. 246 | conditions of Dutta and Sen, Moore and Repullo for two agents | not formalised (cited without statement) |

## 6.5 Subgame perfect implementation (pp. 246-251)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 246 | unique implementation in subgame perfect equilibrium | `IsSPE`, `SPEUniquelyImplements`, `SPEUniquelyImplements.extSImplements` |
| p. 246 | first-best outputs `(μ - θ1)/(λ + θ2)` | `BidimModel.output_iff` |
| p. 246 | three first-best outputs iff `μ - λ = θ_ + θ̄` | `BidimModel.claim_6_balance_iff`; instance `bidimExample_balanced` |
| Figure 6.7 | outputs, transfers, profits | `BidimModel.claim_6_figure_6_7` |
| p. 247 | tangent indifference curves through `C*` | `BidimModel.claim_6_tangency` |
| p. 247, footnote 7 | second derivatives of the indifference curves | `BidimModel.footnote_6_7` |
| p. 247 | the first best is not monotonic | `BidimModel.claim_6_not_monotonic`, `BidimModel.claim_6_weak_reading` |
| pp. 247-248 | no unique Nash implementation; persistence of the equilibrium | `BidimModel.claim_6_no_nash`, `BidimModel.claim_6_persistence`, `BidimModel.claim_6_no_reversal` |
| p. 248 | the states `(θ_, θ_)` and `(θ̄, θ̄)` cause no problem | `BidimModel.claim_6_spe_four_states`, `claim_6_spe_general` |
| Figure 6.8 | the three-stage game | `figure_6_8`, `challengeGame`, `Challenge.challenge_spe_iff` |
| (6.21)-(6.26) | conditions on the off-path allocations; they suffice | `ChallengeConditions`, `ChallengeConditions.spe` |
| pp. 249-250, Figure 6.9 | such allocations exist | `BidimModel.equations_6_21_to_6_26`, `BidimModel.claim_6_figure_6_8` |
| p. 250, Remark | criticism of subgame perfection | not formalised (verbal) |
| pp. 250-251 | Moore and Repullo, general environments | not formalised (cited without statement); an example is `example_23_BB_1` in `MWGMechanismDesign` |
| p. 251 | virtual implementation (Abreu and Matsushima) | not formalised here; `proposition_193_1` in `ORImplementation` proves it for subgame perfect equilibrium with three or more players, lotteries and fines |

## 6.6 Risk aversion (pp. 251-252)

| Source | Claim | Lean |
| --- | --- | --- |
| 6.6.1 | risk-averse agent: first best with full insurance; incentive contracts are worse | `claim_6_riskAverse_agent`, `claim_6_riskAverse_agent_bound`, `claim_6_spe_basic`; instance `claim_6_utility_instance` |
| 6.6.2 | without a contract a risk-averse principal bears risk | `claim_6_riskAverse_principal_no_contract` |
| 6.6.2 | the residual claimant contract is optimal | `claim_6_riskAverse_principal_incentive` |
| (6.27), (6.28) | the transfers with full insurance of the principal, and the agent's utilities | `equation_6_27_28`, `claim_6_insurance_optimal` |
| (6.29)-(6.34), Figure 6.10 | the sets `E` and `F` are nonempty; unique Nash implementation | `equations_6_29_to_6_34`, `box_split_iff`, `claim_6_any_split` |

## 6.7 Concluding remarks (p. 253)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 253, footnote 8 | non-verifiability alone creates no transaction cost | not formalised (verbal); the formal content is Propositions 6.1, 6.2 and Section 6.6 |
