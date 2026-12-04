# Chapter 7 source map

Main Chapter 7 source coverage is complete. The implemented results cover the standard
menu representation, changing-tastes characterization with singleton antisymmetry, all
literal examples, general joint reward/menu restrictions, every part of Problems 7.1–7.4
including the additional additive representation, and the infinite-horizon savings example.
Appendix 6 remains partial: its inventory lists the remaining theoretical sections,
counterexamples and applications separately from the completed main chapter.

Printed pages refer to Kreps, *Microeconomic Foundations I*. A finite nonempty menu
is represented by `Menu X`, a subtype of `Finset X`. Under `Finite X` this represents
every nonempty subset of the outcome space. Preference has the same orientation as
Chapter 1, with `r x y` meaning that `x` is weakly preferred to `y`.

| Source | Claim | Lean and status |
| --- | --- | --- |
| §7.1, pp. 148–150 | Menus and meal outcomes, menu values and complete contingent plans | Complete for the literal example. `Menu`, `menuValue`, `menuValue_attained`, `CondensedMealPlan`, `CompleteMealPlan`, `seven_menus`, `condensed_plan_card`, `complete_plan_card`, `fish_plan_card` and `strategic_menu_values`. |
| §7.1, pp. 150–153 | Infinite-horizon consumption and savings, optimal consumption fraction and value | Complete. `sqrtSavings_finite_bellman` and `sqrtSavingsCoefficient_converges` prove the literal value iteration and its exact finite limit. `fixedFractionPlan` constructs the policy with consumption share `1 - k²`, where `k = (9 / 20) × (√(21 / 20) + √(28 / 25))`. `example_2_contingent_optimal` compares it against all feasible return-history plans; `example_2_path_optimal` and `example_2_conditional_path_optimal` prove actual infinite expected-utility optimality using constructed fair-return path laws. Rational bounds certify the displayed fraction, value coefficient and initial consumption. |
| §7.2, pp. 152–153 | Dynamic programming methods | Partial. Nonnegative discrete Bellman and finite-horizon optimality, positive and one-sided signed reward convergence, signed optimal-value liminf bounds, bounded-discounted optimal-value convergence, history envelopes and the delayed-loss example are implemented. General measurable conditional path laws and signed tower laws are constructed; A6.7/A6.8 verification is proved on date-indexed countable partial histories and instantiated by the constructed infinite-history laws. Signed Bellman follows from primitive feasible-law pasting; signed finite-horizon converses, finite-action conserving/optimal existence and the common-full-probability restriction are implemented. An explicit pure-action/probability-transition adapter supplies the primitive formulation. The zero-discount continuation-optimality equivalence has a documented counterexample. The literal four-period savings example and its backward-induction solution are complete. The precise restrictions and remaining development are inventoried in [Appendix 6](appendix6-source-map.md). |
| Proposition 7.1, p. 154 | Rational menu preference is represented by maximum outcome utility exactly when the union-indifference condition holds | Complete. `proposition_7_1` proves both directions from `Rational r` and `Finite X`. `menuValue_of_union_max` proves the finite-menu induction. The finite representation is the attributed Chapter 1 result `proposition_1_8`. |
| §7.3, p. 155 | Singleton menu preferences identify second-stage preferences | Complete. `singleton_ranking`. |
| §7.3, pp. 155–156 | Paying for flexibility after choosing one menu, and paying to restrict later options, conflict with stable preferences | Complete. `JointMenuPreference` starts from arbitrary rational joint outcome/reward preference and `MoreRewardBetter`; `joint_best_exists` derives attainment on finite menus using the attributed Chapter 1 theorem. `costly_flexibility_inconsistent` and `costly_restriction_joint_inconsistent` prove both arguments without a utility or separability assumption. The `observed_costly_*` wrappers express the exact choices from the printed feasible pairs. |
| §7.4, p. 156 | Anticipated changing tastes, fish/chicken/steak ranking | Complete literal construction. `temptedMeal_mem`, `temptedMeal_maximizes`, `changing_tastes_literal_values` and `changing_tastes_not_standard`. |
| §7.4, pp. 157–158 | Resisting temptation has a cost, producing the second displayed ranking | Complete literal valuation. `selfControlValue`, `self_control_literal_values`, `self_control_not_standard`. The literature's general self-control representation theorem is mentioned by the book without a formal statement. |
| §7.4, pp. 158–159 | Two possible taste states generate the displayed preference for flexibility | Complete literal valuation. `flexibilityStateUtility`, `flexibility_literal_values` and `flexibility_not_standard`. The main general finite-state representation is completed as `problem_7_4`. |
| §7.4, pp. 159–161 | Complexity, heuristics and the standard model's behavioral assumptions | Expository discussion. It states no universal quantitative claim that a heuristic approximates an optimum. |
| Problem 7.1(a,b), p. 162 | Equal-allocation commitment and stable sequential choice | Complete. `problem_7_1a`, `problem_7_1b` and `stable_future_optimal` prove global optimality of 25 for each consumption and savings 50. Boundary utility is explicitly negative infinity. |
| Problem 7.1(c), pp. 162–163 | Stable acquired-taste optimization and sequential implementation | Complete exact solution. `acquiredTaste_root_exists` constructs a root of the derived marginal value in `[25,90]`; `acquiredTasteMarginal_strictAnti` and `acquiredTasteValue_optimal` prove global reduced optimality. `acquiredTail_optimal` supplies the conditional allocation. `problem_7_1c` proves global full-plan optimality, budget and sequential consistency. The exact implicit solution is used instead of an uncertified decimal approximation. |
| Problem 7.1(d), p. 163 | Naive changing tastes | Complete. `problem_7_1d` proves initial consumption 25 of each vegetable and future consumption `100/3` asparagus and `50/3` broccoli, including later-self global optimality. |
| Problem 7.1(e), p. 163 | Sophisticated changing tastes | Complete exact solution. `sophisticatedVegetable_root_exists` constructs a root in `[22,23]` of `125000 + 2500a - 300a² - 3a³`. `sophisticatedVegetableProduct_optimal`, the optimal broccoli/savings split and `problem_7_1e` prove global optimality for every nonnegative feasible sequential plan. |
| Problem 7.2(a–c), pp. 163–164 | Hyperbolic discounting with square-root utility, commitment, naive and sophisticated plans | Complete. `problem_7_2a`, `problem_7_2b`, `problem_7_2c`, `laterConsumption_optimal` and the square-root allocation bounds prove global optima and exact plans. Commitment is `(10000,2500,1600)/141`, naive behavior is `(10000,3280,820)/141`, and sophisticated behavior is `(6250,1960,490)/87`. |
| Problem 7.3, pp. 164–165 | Two complete, transitive, antisymmetric orders, unique later choices and the first-stage composition | Complete. `problem_7_3` takes rational menu preferences, union indifference to a constituent and singleton antisymmetry. `CommitmentPreference` and `RevealedLaterPreference` are exactly the two relations constructed in the book. `selectedOutcome_contraction` and `laterPreference_transitive` supply the key steps. |
| Problem 7.4, p. 165 | Flexibility and irrelevance characterize a finite subjective-state maximum representation with increasing aggregator | Main statement complete in both directions. `problem_7_4` uses `Rational r` and `Finite X`; the constructed finite state space is `Menu X`, and the aggregator is strictly increasing on exactly the range required in the source. `union_no_gain_iff` supplies the key finite union argument. `problem_7_4_additive` and `problem_7_4_additive_iff` also complete the final additive-form remark from the original `Rational` and `MenuFlexibility` assumptions, preserving every tie. `MenuClosure` constructs rank-preserving closures; `AdditiveWeights` recursively assigns nonnegative masses to closed menus and proves the exact sum-of-maxima identity. `extendedMenuRank_flexibility` connects that construction to the primitive source axioms, including the empty-outcome case. |

## Library map

The [chapter README](../README.md) lists all 61 modules and their checked theorem counts.
The consumption problems build on the reusable logarithmic and square-root allocation
lemmas. Menu representations use the same local `Rational`, `Represents` and finite
utility definitions as the initial chapter material.

The three prerequisite files are full attributed copies from Chapter 1. Their complete
copy mappings are recorded for integration into the repository's consistency inventory.
The chapter has no Lake dependency on Chapter 1.

The literal button-machine example and Appendix Problem 8 are now complete, including
actual infinite-history probability laws and the printed policy-iteration calculations.
See the [Appendix inventory](appendix6-source-map.md) for precise scope and remaining work.

Appendix Problem 9 is also complete: `RandomReturnControl.problem_9` proves optimality
of beta at X, with exact conditional values and actual infinite expected rewards.
