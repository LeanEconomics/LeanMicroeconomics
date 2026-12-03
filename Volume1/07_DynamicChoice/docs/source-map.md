# Chapter 7 source map

This chapter is in progress. The implemented results below cover the standard menu
representation, the changing-tastes characterization with singleton antisymmetry and
the literal menu examples. Problems 7.1, 7.2 and 7.4 and Appendix 6 remain open.

Printed pages refer to Kreps, *Microeconomic Foundations I*. A finite nonempty menu
is represented by `Menu X`, a subtype of `Finset X`. Under `Finite X` this represents
every nonempty subset of the outcome space. Preference has the same orientation as
Chapter 1, with `r x y` meaning that `x` is weakly preferred to `y`.

| Source | Claim | Lean and status |
| --- | --- | --- |
| §7.1, pp. 148–150 | Menus and meal outcomes, menu values and complete contingent plans | Complete for the literal example. `Menu`, `menuValue`, `menuValue_attained`, `CondensedMealPlan`, `CompleteMealPlan`, `seven_menus`, `condensed_plan_card`, `complete_plan_card`, `fish_plan_card` and `strategic_menu_values`. |
| §7.1, pp. 150–153 | Infinite-horizon consumption and savings, optimal consumption fraction and value | Pending. Requires the exact Appendix 6 Example 2 solution and its probability/optimality proof. |
| §7.2, pp. 152–153 | Dynamic programming methods | Pending. Full development is inventoried in [Appendix 6](appendix6-source-map.md). |
| Proposition 7.1, p. 154 | Rational menu preference is represented by maximum outcome utility exactly when the union-indifference condition holds | Complete. `proposition_7_1` proves both directions from `Rational r` and `Finite X`. `menuValue_of_union_max` proves the finite-menu induction. The finite representation is the attributed Chapter 1 result `proposition_1_8`. |
| §7.3, p. 155 | Singleton menu preferences identify second-stage preferences | Complete. `singleton_ranking`. |
| §7.3, pp. 155–156 | Paying for flexibility after choosing one menu, and paying to restrict later options, conflict with stable preferences | Partial. `costly_restriction` proves the strict loss from restricting a menu and lowering a strictly valued immediate reward. The two-observation flexibility argument with a general joint outcome/reward preference remains pending. |
| §7.4, p. 156 | Anticipated changing tastes, fish/chicken/steak ranking | Complete literal construction. `temptedMeal_mem`, `temptedMeal_maximizes`, `changing_tastes_literal_values` and `changing_tastes_not_standard`. |
| §7.4, pp. 157–158 | Resisting temptation has a cost, producing the second displayed ranking | Complete literal valuation. `selfControlValue`, `self_control_literal_values`, `self_control_not_standard`. The literature's general self-control representation theorem is mentioned by the book without a formal statement. |
| §7.4, pp. 158–159 | Two possible taste states generate the displayed preference for flexibility | Complete literal valuation. `flexibilityStateUtility`, `flexibility_literal_values` and `flexibility_not_standard`. The general finite-state representation is Problem 7.4 and remains pending. |
| §7.4, pp. 159–161 | Complexity, heuristics and the standard model's behavioral assumptions | Expository discussion. It states no universal quantitative claim that a heuristic approximates an optimum. |
| Problem 7.1(a–e), pp. 162–163 | Asparagus/broccoli commitment, stable tastes, acquired tastes, naive and sophisticated changing tastes | Pending all parts, including the global optimization argument for the numerical acquired-taste solution. |
| Problem 7.2(a–c), pp. 163–164 | Hyperbolic discounting with square-root utility, commitment, naive and sophisticated plans | Pending all parts. |
| Problem 7.3, pp. 164–165 | Two complete, transitive, antisymmetric orders, unique later choices and the first-stage composition | Complete. `problem_7_3` takes rational menu preferences, union indifference to a constituent and singleton antisymmetry. `CommitmentPreference` and `RevealedLaterPreference` are exactly the two relations constructed in the book. `selectedOutcome_contraction` and `laterPreference_transitive` supply the key steps. |
| Problem 7.4, p. 165 | Flexibility and irrelevance characterize a finite subjective-state maximum representation with increasing aggregator | Pending both directions and the additional additive representation discussed in the final paragraph. |

## Library map

The implemented statements are in [Menus](../DynamicChoice/Menus.lean),
[ChangingTastes](../DynamicChoice/ChangingTastes.lean) and
[MenuExamples](../DynamicChoice/MenuExamples.lean).

The three prerequisite files are full attributed copies from Chapter 1. Their complete
copy mappings are recorded for integration into the repository's consistency inventory.
The chapter has no Lake dependency on Chapter 1.
