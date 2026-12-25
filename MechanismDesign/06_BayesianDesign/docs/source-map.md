# Source map: Bayesian mechanism design (Chapter 6)

Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015), Chapter 6 (pp. 113-129). Lean names are relative to `Borgers.BayesianDesign`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 6.1 Introduction (pp. 113-114)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 113 | Motivation for general alternatives, types and distributions | not formalised (verbal) |
| p. 114 | With dependent types almost all combinations of decision rules and expected transfers can be implemented | `claim_6_4_interim_payments_free`, `claim_6_4_6_generic` |

## 6.2 Setup (pp. 114-115)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 114 | `θ₋ᵢ`, the common prior `μ` and the conditional distributions `μ(· ∣ θᵢ)` | `Others`, `others`, `IsConditional`; finite types: `interimMean`, `isConditional_finite`, `isBICFin_iff`, `isIRFin_iff`, `isExAnteBBFin_iff` |
| p. 114 | Interim and ex ante expectations | `IsConditional.integral_eq`, `sum_prior_eq` |
| p. 114, Definition 6.1 | Independent types; equivalently, the prior is a product measure | `TypesIndependent`, `TypesIndependentFin`, `typesIndependentFin_iff`, `claim_6_2_independent_iff_product` |
| p. 114, Definition 6.2 | Direct mechanism: a decision rule `q` and payment rules `t i` | the pairs `(q, t)` in all statements |
| pp. 114-115 | The revelation principle for Bayesian equilibria, in pure and in mixed strategies | `revelation_principle`, `revelation_principle_mixed`, `revelation_principle_instance` |
| p. 115, Definition 6.3 | Bayesian incentive compatibility; truth telling is a Bayesian equilibrium | `IsBIC`, `IsBICFin`, `isBIC_iff_truthful` |
| p. 115, Definition 6.4 | Individual rationality with outside options in `Δ(A)` | `IsIR`, `IsIRFin` |
| p. 115, Definition 6.5 | Ex post budget balance | `IsExPostBB` |

## 6.3 Independent types (pp. 116-118)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 116, (6.1) | The interim distribution over `A` | `interimDecision`, `equation_6_1` |
| p. 116, (6.2) | The interim expected payment | `interimPayment` |
| p. 116 | The results of Chapter 5 apply to the interim rules | `isBIC_iff_interim`, `implementable_iff_lotteries` |
| p. 116, Proposition 6.1 | `q` is part of a Bayesian incentive-compatible mechanism iff it is interim cyclically monotone | `proposition_6_1`, `proposition_6_1_display` |
| pp. 116-117 | Independence makes `Qᵢ` and `Tᵢ` functions of the report only | `claim_6_3_beliefs`, `interimUtility_eq_of_independent` |
| p. 117 | One-dimensional type sets: two alternatives, or two indifference classes; monotone rules are the implementable ones | `claim_6_3_two_classes`, `claim_6_3_two_alternatives`, `claim_6_3_monotone_iff` |
| p. 117 | The single unit auction has two indifference classes for each agent | `claim_6_3_single_unit` |
| p. 117, Proposition 6.2 | Interim payments are determined up to a constant by the interim decision rules | false as printed: `proposition_6_2_printed_false`; with continuity: `proposition_6_2`, `proposition_6_2_lineSegments`, `proposition_6_2_segment`; instance: `proposition_6_2_instance` |
| p. 118 | Individual rationality through the lowest type (Proposition 5.9) | `claim_6_3_participation` |
| p. 118 | Dominant strategy incentive-compatible mechanisms are Bayesian incentive-compatible, so the condition of Proposition 7.10 suffices here | `isBIC_of_dominant`; Proposition 7.10 itself belongs to Chapter 7 |
| p. 118 | If the individually rational mechanisms of one payment class run a deficit, no mechanism is Bayesian incentive-compatible, individually rational and ex post budget balanced | `claim_6_3_deficit` |
| p. 118, Definition 6.6 | Ex ante budget balance | `IsExAnteBB`, `IsExAnteBBFin` |
| p. 118 | Equivalent mechanisms: the same rule and the same expected payments for all types and reports | `IsEquivalent`, `IsEquivalentFin`, `IsEquivalent.isBIC_iff`, `IsEquivalentFin.isBICFin_iff` |
| p. 118, Proposition 6.3 | With independent types every ex ante budget balanced mechanism has an equivalent ex post budget balanced one | `proposition_6_3`, `proposition_6_3_bic`, `proposition_6_3_finite`; false for one agent: `proposition_6_3_one_agent_false` |

## 6.4.1 Framework (p. 119)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 119 | Finite type sets, every type vector has positive probability | hypothesis `∀ θ, 0 < P.p θ`, used only where it is needed; `marginal_pos`, `CremerMcLean.marginal_pos` |
| p. 119 | The results are also true with infinite type spaces | not formalised (remark without a statement) |

## 6.4.2 Failure of revenue equivalence (pp. 119-120)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 119-120 | Why the envelope argument needs independent beliefs | not formalised (verbal); the independent case is `proposition_6_2` |
| p. 120 | The same decision rule can be incentive-compatible with interim payments that differ by more than a constant | `claim_6_4_revenue_equivalence_fails` |

## 6.4.3 Characterizing Bayesian incentive compatibility (pp. 120-124)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 120, Definition 6.7 | The Crémer-McLean condition | `CremerMcLean`, `cremerMcLean_iff_subtype` |
| pp. 120-121 | No belief is a convex combination of the others; the weights add up to one | `claim_6_4_convex_hull`, `sum_weights_eq_one` |
| p. 121 | The condition holds if the rank of the beliefs is the number of types | `claim_6_4_rank` |
| p. 121 | The condition fails if two types have the same beliefs, and so for independent types | `claim_6_4_identical`, `claim_6_4_independent_violates` |
| p. 121, Proposition 6.4 | Every direct mechanism can be made Bayesian incentive-compatible with the same rule and the same interim expected payments | `proposition_6_4`, `proposition_6_4_scheme` |
| p. 121 | The condition is necessary for this (not claimed in the book) | `proposition_6_4_converse` |
| p. 121, note 1 | "Equivalent" as in Proposition 3.6 | false with that notion: `proposition_6_4_strong_false`; the notion used is `IsInterimEquivalentFin` |
| p. 121 | Every combination of a decision rule and interim payments can be implemented | `claim_6_4_interim_payments_free` |
| p. 121 | Full extraction of the surplus in the single unit auction; no individually rational mechanism earns more | `claim_6_4_full_extraction`, `revenue_le_expectedSurplus`, `full_extraction_of_equivalent`, `exists_efficient_allocation` |
| pp. 122-123 | Strong incentives to reveal beliefs override all other incentives | `scheme_isBIC` |
| p. 122, (6.3), (6.4) | The payment `k - ln π(ω)`: the expected payment is smallest at the true probabilities | `logPayment`, `claim_6_4_log_rule` |
| pp. 122-123, (6.5), (6.6) | The Lagrange function, the first-order conditions and their only solution | `logLagrangian`, `equation_6_6`, `equation_6_6_solution` |
| p. 123 | Adding `c (k - ln μ(θ₋ᵢ ∣ θᵢ))` with large `c` makes every mechanism incentive-compatible | `claim_6_4_log_mechanism` |
| p. 123 | This alters the interim payments | `claim_6_4_log_interim_payments`, `claim_6_4_log_alters_payments` |
| p. 123, Proposition 6.5 | Farkas's alternative | `proposition_6_5`; with right-hand sides: `affine_alternative` |
| pp. 123-124 | The scheme with expected payment zero for the truth and positive for all other types | `exists_beliefScheme`, `cremerMcLean_iff_scheme` |

## 6.4.4 A numerical example (pp. 124-126)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 124, Example 6.1, Figure 6.1 | The prior; it satisfies the Crémer-McLean condition | `examplePrior`, `example_6_1_cremerMcLean` |
| p. 124, Figures 6.2 and 6.3 | The decision rule and the payments | `exampleRule`, `examplePayment` |
| p. 125 | The rule is not incentive-compatible: types 2 and 3 gain from reporting lower types | `example_6_1_not_bic` |
| p. 125, Figure 6.4 | The belief revelation scheme has the required properties | `exampleRevelation`, `example_6_1_scheme`, `example_6_1_costs` |
| p. 125 | 3 is the smallest integer multiple that eliminates all incentives to lie | true for strict incentives: `example_6_1_strict_iff`, `example_6_1_smallest_integer`; false for Definition 6.3, for which it is 2: `example_6_1_bic_iff`, `example_6_1_printed_false` |
| p. 125, Figure 6.5 | The modified payments | `example_6_1_figure_6_5` |
| p. 125 | Full extraction, incentive compatibility, individual rationality at the interim but not at the ex post level | `example_6_1_final` |

## 6.4.5 Individual rationality and budget balance (pp. 126-127)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 126 | The transformation of Section 6.4.3 preserves individual rationality | `claim_6_4_individual_rationality`, `IsInterimEquivalentFin.isIRFin_iff` |
| p. 126 | Proposition 6.3 does not directly generalise to correlated types | `claim_6_4_5_no_straightforward_generalization` |
| p. 126, Definition 6.8 | Identifiability | `Identifiable`, `identifiable_iff`, `reproducible_iff_joint`, `identifiable_iff_all` |
| pp. 126-127 | Interpretation by randomised reports | `claim_6_4_5_randomized_reports` |
| p. 126 | Identifiability and independence: independent types are identifiable, and with two agents only these are | `independent_identifiable`, `identifiable_two_agents_iff`, `cremerMcLean_identifiable_two_agents` |
| p. 127, Proposition 6.6 | Under both conditions every ex ante budget balanced mechanism has an equivalent one which is Bayesian incentive-compatible and ex post budget balanced (the book gives no proof) | `proposition_6_6`, `proposition_6_6_individual_rationality`; instance: `proposition_6_6_instance` |
| p. 127 | The two conditions are necessary for this (not claimed in the book) | `proposition_6_6_iff` |
| p. 127 | "Equivalent" with the same meaning as in Proposition 6.3 | false with that notion: `proposition_6_6_strong_false` |

## 6.4.6 Discussion (pp. 127-128)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 127, note 3 | If the prior is close to a product measure, the belief revelation scheme requires large payments | `claim_6_4_6_payment_bound`, `claim_6_4_6_near_independence`, `claim_6_4_6_two_buyers` |
| p. 127 | Consequences for risk-averse or liquidity-constrained agents (Robert 1991) | not formalised (survey of the literature) |
| p. 127 | Collusion (Laffont and Martimort 2000) | not formalised (survey of the literature) |
| pp. 127-128 | The construction needs a one-to-one relation between preferences and beliefs | `claim_6_4_beliefs_injective` (beliefs determine the type, and so the preferences) |
| p. 128 | For fixed finite type spaces generic priors satisfy the condition | `claim_6_4_6_dense`, `claim_6_4_6_open`, `claim_6_4_6_generic`, for `#Θᵢ ≤ #Θ₋ᵢ` |
| p. 128, note 4 | Such priors are rare in the space of all information structures (Neeman 2004; Heifetz and Neeman 2006), or not (Chen and Xiong 2011) | not formalised (survey of the literature) |

## 6.5 Remarks on the literature and notes (pp. 128-129)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 128 | Sources of Propositions 6.4, 6.5 and 6.6 | not formalised (historical) |
| p. 129, notes 1, 3, 4 | See the rows for Proposition 6.4 and Section 6.4.6 | see there |
| p. 129, note 2 | Reference for Farkas's alternative | not formalised (reference) |

## 6.6 Problems (pp. 128-129)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 128, Problem (a), Figure 6.6 | The joint distribution of the valuations of two buyers | `buyersPrior` |
| p. 128, Problem (a)(i) | The Crémer-McLean condition holds for buyer 1 (and for buyer 2) | `problem_6_a_i` |
| p. 128, Problem (a)(ii) | A payment scheme that reveals buyer 1's beliefs with expected payment zero | `buyersScheme`, `problem_6_a_ii` |
| p. 129, Problem (a)(iii) | The selling mechanism that always sells to buyer 1 for the expected valuation; it is optimal | `buyersPayment`, `buyersPayment_values`, `problem_6_a_iii` |
| p. 129, Problem (a)(iv) | As `ε → 0` the payments tend to `±∞`; every mechanism as in (iii) has large payments | `problem_6_a_iv`, `problem_6_a_iv_necessary` |
