# Source map: Dominant strategy mechanisms (Chapter 7)

Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015), Chapter 7 (pp. 130-140). Lean names are relative to `Borgers.DominantDesign`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Sections 7.1 and 7.2: Dominant strategy incentive compatibility (pp. 130-132)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 130, text | Every dominant strategy mechanism is Bayesian incentive-compatible for every prior | `claim_7_1_bayesian` |
| p. 130, text | Agents, alternatives, utilities `uᵢ(a, θᵢ) - tᵢ`, type vectors, `θ₋ᵢ` | the arguments `u`, `q`, `t` of `IsDSIC`; `Others`, `others`, `exists_others_iff`, `sectionRule` |
| p. 130, text | The setup includes lotteries with expected utilities | `claim_7_2_lotteries` |
| p. 131, text | The revelation principle | `claim_7_2_revelation_principle`, `claim_7_2_revelation_principle_iff` |
| Definition 7.1, p. 131 | Direct mechanism `(q, t₁, …, t_N)` | the arguments `q`, `t` of `IsDSIC` |
| p. 131, text | Deterministic payments are without loss of generality for incentives and individual rationality | `claim_7_2_deterministic_payments` |
| p. 131, text | For budget balance this is more delicate | `claim_7_2_mean_balance`, `claim_7_2_balance_delicate` |
| Definition 7.2, p. 131 | Dominant strategy incentive compatibility | `IsDSIC`, `DSImplementable`; agent by agent: `isDSIC_iff_sections`, `dsImplementable_iff_sections` |
| Proposition 7.1, p. 131 | Implementable if and only if cyclically monotone in every type | `proposition_7_1`, with the sum written out `proposition_7_1_sum` |
| Proposition 7.2, p. 132 | One-dimensional type spaces: implementable if and only if monotone | `proposition_7_2`; without finiteness and boundedness `proposition_7_2_general`; instance `proposition_7_2_instance` |
| Proposition 7.3, p. 132 | Transfers are unique up to functions `τᵢ(θ₋ᵢ)`: false as printed | `proposition_7_3_printed_false`; `jumpUtility_convexOn`, `jump_isDSIC` |
| Proposition 7.3, p. 132 | Corrected statement: utilities convex and continuous in the type | `proposition_7_3`; continuity along segments `proposition_7_3_segment`; open type spaces `proposition_7_3_isOpen`; `transfers_unique_of_sections` |

## Section 7.3: Implementing efficient decision rules (pp. 132-134)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 132, text | Relation between utilitarian welfare and Pareto efficiency | Not formalised: the book leaves it open |
| Definition 7.3, p. 132 | Efficient decision rule | `IsEfficient`, `exists_isEfficient`, `isEfficient_iff_efficientProject` |
| Definition 7.4, p. 133 | VCG mechanism | `HasVCGTransfers`, `IsVCG`, `isVCG_of_efficient`, `hasVCGTransfers_iff_groves` |
| p. 133, text | Special cases of VCG mechanisms are in Chapter 4 | `claim_7_3_second_price` |
| Proposition 7.4, p. 133 | VCG mechanisms are dominant strategy incentive-compatible | `proposition_7_4`; display of the proof `vcg_report_utility` |
| (7.1), p. 134 | Difference of the payments after two reports | `equation_7_1` |
| p. 134, text | A false report costs the agent the externality on the others | `claim_7_3_externality` |
| p. 134, text | Efficient decision rules can be implemented | `claim_7_3_efficient_implementable`; by Proposition 7.1 `problem_7_a_implementable` |
| Corollary 7.1, p. 134 | Only VCG mechanisms implement efficient rules: false as printed | `corollary_7_1_printed_false` |
| Corollary 7.1, p. 134 | Corrected statement: utilities convex and continuous in the type | `corollary_7_1`; variants `corollary_7_1_segment`, `corollary_7_1_isOpen`, `vcg_of_transfers_unique` |
| Corollary 7.1, variant | Unrestricted domain (Green and Laffont) | `corollary_7_1_unrestricted`, `isDSIC_iff_strategyProof` |
| p. 134, proof | Adding constants to a VCG mechanism gives a VCG mechanism | `HasVCGTransfers.add` |

## Section 7.4: Positive association of differences (pp. 134-137)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 7.5, p. 135 | Positive association of differences (PAD) | `SatisfiesPAD` |
| Proposition 7.5, p. 135 | Weak monotonicity in every type implies PAD | `proposition_7_5`, `WeaklyMonotoneInEach` |
| p. 135, text | PAD is weaker than monotonicity | `claim_7_4_pad_weaker` |
| Definition 7.6, p. 135 | Flexible rule | `IsFlexible`, `isFlexible_of_three` |
| p. 135, text | Flexible rules need at least three alternatives | `claim_7_4_three_alternatives` |
| Proposition 7.6, p. 135 | PAD is sufficient for flexible rules on the unrestricted domain: false as printed | `proposition_7_6_printed_false`; `dictatorRule_pad`, `dictatorRule_isFlexible`, `dictatorRule_not_weaklyMonotone` |
| Proposition 7.6, p. 135 | Corrected statement, under the hypothesis `RobertsStatement`; without it in `../10_RobertsHylland` | `Borgers.RobertsHylland.proposition_7_6`, `Borgers.RobertsHylland.proposition_7_6_influential`; here `proposition_7_6`, `proposition_7_6_influential`; `IsInfluential`, `isInfluential_iff`; instance `proposition_7_6_instance` |
| Proposition 7.6, variant without Roberts' theorem | On the unrestricted domain weak monotonicity in every type is necessary and sufficient | `dsImplementable_iff_weaklyMonotoneInEach` |
| p. 136, text | The result does not cover lotteries; the domain condition is restrictive | Not formalised: verbal. Expected utilities of lotteries are not a rich domain: `Borgers.IncentiveCompatibility.claim_5_7_lotteries_not_richDomain` |
| Proposition 7.7, p. 136 | Roberts' characterisation: false as printed | `proposition_7_7_printed_false`; weights `proposition_7_7_positive_weights_false`; range `proposition_7_7_range_needed` |
| Proposition 7.7, p. 136 | Corrected statement, from the maximisation to PAD | `proposition_7_7_converse` |
| Proposition 7.7, p. 136 | Corrected statement, from PAD to the maximisation (cited in the book without proof) | Proved in `../10_RobertsHylland`: `Borgers.RobertsHylland.robertsStatement`, `Borgers.RobertsHylland.proposition_7_7`. Here stated as the definition `RobertsStatement`; reduced to surjective rules on utility functions in `robertsStatement_of_surjective`; equivalence under this hypothesis `proposition_7_7_of_roberts` |
| p. 136, text | Example of a status quo alternative | `claim_7_4_status_quo` |
| p. 136, text | PAD is necessary for implementability | `claim_7_4_pad_necessary` |
| Proposition 7.8, pp. 136-137 | Maximisers of the weighted criterion are implementable | `proposition_7_8_printed`; maximum over the range `proposition_7_8` |
| (7.2), p. 136 | The payments | `affineTransfer` |
| (7.3), (7.4), p. 137 | The utility from a report, multiplied by the weight | `equation_7_4`, `affine_section_incentiveCompatible` |
| Proposition 7.8 with weights `kᵢ ≥ 0` | Fails; exact condition on the tie-breaking; sufficient conditions | `proposition_7_8_zero_weight_fails`, `proposition_7_8_iff`, `proposition_7_8_iff_unrestricted`, `proposition_7_8_ignoring`, `proposition_7_8_lexicographic` |

## Section 7.5: Individual rationality and budget balance (pp. 137-140)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 7.7, p. 137 | Ex post individual rationality | `IsExPostIR`, for one agent `IsExPostIRFor` |
| p. 137, text | In the examples only the lowest type (seller: the highest type) matters | `claim_7_5_trade_individually_rational` |
| Proposition 7.9, pp. 137-138 | Individual rationality holds if and only if it holds for the lowest type | `proposition_7_9` |
| p. 138, text | Budget balance with zero sum is without loss of generality | `claim_7_5_costs` |
| Definition 7.8, p. 138 | Ex post budget balance | `IsBudgetBalanced` |
| Proposition 7.10, pp. 138-139 | Budget balanced VCG mechanism if and only if welfare is a sum of functions `fᵢ(θ₋ᵢ)` | `proposition_7_10`; false for one agent: `proposition_7_10_printed_false`; condition without unknown functions `proposition_7_10_mixed_differences`; instance `balanced_quadratic_instance` |
| (7.5)-(7.8), pp. 138-139 | Sum of the payments of a VCG mechanism | `equation_7_5`; (7.6), (7.7) inside `proposition_7_10` |
| p. 139, text | Bilateral trade: maximal welfare `max {θ_S, θ_B}` | `trade_welfare` |
| (7.9), p. 139 | The four equations are inconsistent | `equation_7_9` |
| p. 139, text | Bilateral trade: no budget balanced VCG mechanism | `claim_7_5_trade`; exact condition `claim_7_5_trade_iff` |
| p. 140, text | Where Corollary 7.1 holds, Proposition 7.10 covers all dominant strategy mechanisms | `claim_7_5_any_mechanism`; bilateral trade `claim_7_5_trade_any_mechanism`; unrestricted domain `no_balanced_dsic_unrestricted` |
| p. 140, text | The impossibility result does not use individual rationality | no such hypothesis in `claim_7_5_trade_any_mechanism`; the comparison with Proposition 4.12 is verbal |
| p. 140, text | In the models of Chapter 4 individually rational Groves mechanisms have a zero or negative budget balance | `claim_7_5_trade_no_surplus`, `claim_7_5_public_no_surplus`; the condition in the trade model is needed: `trade_surplus_if_always_efficient`; such mechanisms exist: `trade_individually_rational_vcg`, `public_individually_rational_vcg` |
| p. 140, text | No result of this kind is known to the author for more general models | Not formalised: remark. A general bound is `claim_7_5_individually_rational_deficit` |

## Sections 7.6 and 7.7: Literature and problems (p. 140)

| Source | Claim | Lean |
| --- | --- | --- |
| Section 7.6 | Origin of the results | Not formalised: attributions only |
| Problem (a) | Direct proof that efficient rules are cyclically monotone | `problem_7_a` |
| Problem (b) | Payments for the utilities `uᵢ(a, θᵢ) - μᵢ(tᵢ)` | `problem_7_b`, `problem_7_b_range`; a condition on the range of `μᵢ` is needed: `problem_7_b_onto_needed` |
| Problem (c) | No budget balanced dominant strategy mechanism gives one good to the agent with the higher value | `problem_7_c`, `problem_7_c_deterministic`; without budget balance `problem_7_c_instance` |
| Endnotes | There are no endnotes to Chapter 7 | None |
| pp. 130-140 | Computational-complexity or algorithm-correctness claims | None in these pages |
