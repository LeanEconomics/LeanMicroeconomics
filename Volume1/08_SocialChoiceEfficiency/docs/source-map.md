# Chapter 8 source map

Printed pages refer to Kreps, *Microeconomic Foundations I*. COMPLETE means the mathematical
claim stated in that row has a proof. PARTIAL and OPEN identify remaining chapter work.
Inherited MWG numbering in prerequisite modules records attribution and supplies proof
infrastructure. The Kreps entry points below identify the scope claimed for this chapter.

| Source | Claim | Lean and status |
| --- | --- | --- |
| Assumption 8.1, p. 167 | Rational social rankings on every rational individual profile | COMPLETE — `SocialPreference` in [SocialPreference](../SocialChoiceEfficiency/SocialPreference.lean). |
| Definition 8.2(a–c), p. 168 | Unanimity, literal IIA, dictatorship | COMPLETE — `Unanimity`, `PrintedIIA`, `Dictatorship` and `printedIIA_pairwise`. The literal one-direction condition is stronger than standard pairwise IIA. |
| Proposition 8.3, pp. 169–171 | Arrow’s dictatorship theorem | COMPLETE — `proposition_8_3` and `proposition_8_3_pairwise`, using the full decisive-set proof in [Arrow](../SocialChoiceEfficiency/Arrow.lean). The finite-household theorem allows arbitrary alternative sets with three distinct alternatives. |
| Majority discussion, p. 171 | Exact weak-vote rule and literal Condorcet cycle | PARTIAL — `KrepsMajority` and `kreps_condorcet_cycle`. General unanimity, literal IIA, completeness and nondictatorship wrappers for the printed rule remain to be added. |
| Borda discussion, p. 172 | Four-alternative reversal under unchanged comparisons of a and b | COMPLETE — `KrepsBordaFirst`, `KrepsBordaSecond`, `kreps_borda_pair_agreement`, `kreps_borda_reversal`, `kreps_borda_not_independent` in [LiteralExamples](../SocialChoiceEfficiency/LiteralExamples.lean). Reused Borda points count rank from best to worst, and the social comparison reverses that score, giving the printed high-score ranking. |
| Definition 8.4, p. 173 | No-valley single-peaked preference | COMPLETE — `NoValley` in [SinglePeakedDomain](../SocialChoiceEfficiency/SinglePeakedDomain.lean). Rationality and antisymmetry appear explicitly as hypotheses in the result. |
| Proposition 8.5, p. 173 | Odd-household majority is complete and transitive on single-peaked antisymmetric profiles | COMPLETE — `proposition_8_5`. The proof restricts to three alternatives and proves a peak exists there. It requires no global peak and therefore covers arbitrary subsets of the real line. |
| Definition 8.6, p. 175 | Pareto dominance, strict dominance, efficiency and frontier | COMPLETE — `ParetoDominates`, `StrictlyParetoDominates`, `ParetoEfficient`, `ParetoFrontier` in [Pareto](../SocialChoiceEfficiency/Pareto.lean). |
| Proposition 8.7, p. 175 | Both dominance relations are transitive and asymmetric, and strict dominance implies dominance | COMPLETE — `paretoDominates_trans`, `paretoDominates_asymm`, `strictlyParetoDominates_trans`, `strictlyParetoDominates_asymm`, `strictlyParetoDominates_paretoDominates`. Society is explicitly nonempty where needed. |
| Proposition 8.8(a), pp. 175–176 | Finite nonempty feasible sets have an efficient state | COMPLETE — `proposition_8_8_finite`. The omitted nonemptiness condition is explicit. |
| Proposition 8.8(b), pp. 175–176 | Compact nonempty feasible sets and continuous preferences have an efficient state | COMPLETE — `proposition_8_8_compact` in [CompactPareto](../SocialChoiceEfficiency/CompactPareto.lean). Closed upper contours suffice; nonemptiness is explicit and `empty_pareto_frontier` proves necessity. |
| Sequential selection discussion and Figure 8.1, pp. 176–177 | Sequential maxima can miss frontier points; six-state dominance diagram | OPEN — exact finite witness for the figure and the two selection orders. |
| Utility imputations, pp. 176–177 | Dominance and frontier expressed in utility coordinates | COMPLETE — `UtilityImputation`, `paretoDominates_utility_iff`, `efficient_iff_utility_frontier`. |
| Proposition 8.9, pp. 177–178 | Strictly increasing social-welfare maxima are efficient | COMPLETE — `proposition_8_9`, including arbitrary feasible domains and arbitrary household types. |
| Converse and finite-continuous remark, p. 178 | Every efficient utility imputation is selected by a strictly increasing functional | COMPLETE — `problem_8_5` constructs a strictly increasing functional on the whole utility-vector space. `finite_efficient_continuous_welfare` gives the continuous finite-menu refinement in [WelfareConstruction](../SocialChoiceEfficiency/WelfareConstruction.lean). |
| Proposition 8.10, pp. 178–180 | Supporting nonnegative nonzero welfare weights and convexity from concavity | COMPLETE — `proposition_8_10_weights`, `proposition_8_10_convex` in [UtilityPossibilities](../SocialChoiceEfficiency/UtilityPossibilities.lean). The separation proof is explicit in [ParetoSeparation](../SocialChoiceEfficiency/ParetoSeparation.lean). |
| Weight normalization and Figures 8.2–8.3, pp. 179–183 | Scaling weights, nonconvex unsupported frontier points, necessary zero weights and inefficient tied maxima | OPEN — explicit normalization and counterexample statements. `positive_weights_efficient` proves the positive-weight sufficiency direction. |
| Syndicate primitives and constraints, pp. 184–188 | Endowments, state probabilities, sharing rules, optional constraints and change of variables | COMPLETE — `SyndicateAllocation`, `SyndicateUtility`, `SyndicateFeasible`, `syndicate_change_of_variables`, `syndicate_private_bounds` and `net_consumption_feasible_iff`. Coordinates are indexed by state then household. Probability weights are arbitrary nonnegative values where normalization is unnecessary. |
| Proposition 8.11, p. 186 | Feasible sharing rules are convex and expected utilities concave under every subset of optional constraints | COMPLETE — `proposition_8_11` covers all eight choices of private lower bounds, nonnegative net consumption and participation constraints. `syndicate_efficient_weights` supplies supporting weights directly from primitive concavity. |
| Participation and transfer discussion, pp. 187–189 | Post-analysis participation constraints, binding resources, zero weights and existence | COMPLETE — `efficient_participation_iff`, `sharing_maximum_binding`, `sharing_efficient_binding`, `problem_8_8a`, `zero_weight_zero_consumption`, `nonnegative_sharing_maximum`, and `nonnegative_sharing_efficient_exists`. Nonnegative state resources and continuous utilities supply the existence theorem. Unrestricted existence is not asserted. |
| Proposition 8.12, p. 190 | Global optimum iff independent statewise optima at fixed weights | COMPLETE — `proposition_8_12` for both principal constraint domains, proved through the reusable product-domain theorem `separable_maximum_iff`. |
| First-order conditions, pp. 190–191 | Necessary and sufficient conditions with and without nonnegative shares | COMPLETE — `unrestricted_optimum_iff_foc` and `nonnegative_optimum_iff_foc` prove necessity and sufficiency, including zero total wealth. `sharing_efficient_iff_foc` derives the entire frontier characterization from concavity, increasing utility, differentiability, positive subjective probabilities and primitive feasibility. |
| Five conclusions, p. 191 | Uniqueness, total-endowment dependence, common-probability invariance, risk-neutral absorption and CARA sharing | COMPLETE — `sharing_maximum_unique` (existence qualification documented), `endowment_frontier_invariant`, `common_beliefs_efficient_iff`, `risk_neutral_absorption`, `cara_efficient_affine` and `cara_affine_efficient`. Risk-neutral absorption permits individual optional bounds and requires the insurer to be unbounded; CARA uses the exact risk-tolerance coefficients and zero-sum intercepts. |
| Efficiency discussion, pp. 192–194 | Efficiency does not order efficient versus inefficient policies; subjective ex ante gains can coexist with resource destruction | PARTIAL — `pillow_bob_expected_gain`, `pillow_joe_expected_gain`, `pillow_realized_cost` prove the literal pillow arithmetic for risk-neutral utilities. An explicit ex ante Pareto statement and policy comparison counterexample remain. Other commentary identifies normative judgments rather than mathematical assertions. |

## Exercises

| Source | Claim | Lean and status |
| --- | --- | --- |
| 8.1(a), p. 194 | Existence of an aggregator satisfying all printed assumptions | COMPLETE — `problem_8_1a`, a pure dictatorship. |
| 8.1(b), pp. 194–195 | Sequential dictatorship and Arrow properties | COMPLETE — `problem_8_1b` and `exercise_21_C_3_arrow` prove rationality, unanimity, standard pairwise independence and dictatorship. `sequential_not_printedIIA` proves the literal printed independence statement can fail. |
| 8.1(c), p. 195 | Whether sequential dictatorships exhaust the admissible functions | OPEN — distinguish the literal printed and usual pairwise conditions and provide a four-alternative witness. |
| 8.2, p. 195 | Two alternatives | OPEN — exhibit a nondictatorial rational unanimous IIA aggregator. |
| 8.3(a), p. 195 | Single-peaked majority theorem | COMPLETE — `proposition_8_5`. |
| 8.3(b), p. 195 | Pairwise winner differs from plurality winner | OPEN — concrete single-peaked profile. |
| 8.4, p. 195 | Pareto relations | COMPLETE — the five Proposition 8.7 lemmas. |
| 8.5, p. 195 | Strictly increasing welfare representation of each efficient point | COMPLETE — `problem_8_5`, using `SeparatingWelfare`, proved strictly increasing everywhere. |
| 8.6, p. 195 | Concave utilities can have a nonconvex image | OPEN — explicit convex feasible set and concave utility functions. |
| 8.7, p. 195 | Convex syndicate feasible sets and concave expected utilities | COMPLETE — `proposition_8_11`. |
| 8.8(a–c), p. 195 | Zero weights without bounds, efficiency with bounds, and strict Pareto improvement | COMPLETE — `problem_8_8a`, `problem_8_8b`, `problem_8_8c`. Part (c) uses supporting weights at a weak frontier and proves full efficiency there; its contrapositive produces a strict improvement for every household. |
| 8.9, pp. 195–196 | Disagreeing risk-neutral agents, plus strict-concavity counterexample | COMPLETE — `problem_8_9_risk_neutral` excludes any unrestricted maximum for different normalized beliefs and either neutral member having positive weight. `problem_8_9_strict_concavity` supplies an increasing, strictly concave smooth utility with marginal utility in `(1,2)` and opposing three-to-one beliefs. The result excludes attainment, as requested; it does not assert an attained maximum or assume the required first-order equalities. |
| 8.10, p. 196 | Each of the five risk-sharing conclusions | COMPLETE — all five conclusions, with exact household-specific bounds in the risk-neutral case and the documented uniqueness qualification. |
| 8.11 and Figure 8.4, p. 196 | Literal log-utility resource division maximizing twice the minimum plus the maximum | OPEN — use utilities `6 + 0.4 log x₁ + 0.6 log x₂`, `8 + log x₁ + log x₂`, resources `(15,20)`. |

## Supporting mathematics

The supporting-hyperplane argument uses the pinned Mathlib geometric Hahn–Banach theorem
and proves the nonnegative, nonzero weight conclusions. This supplies the separation used
in Proposition 8.10. It does not claim complete Appendix 3 coverage.
