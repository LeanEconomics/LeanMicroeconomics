# Dynamic Choice

This is the independent `Volume1/07_DynamicChoice` proof project in Kreps Foundations.
Its Lake package and Lean library are `DynamicChoice`, with namespace `Kreps.DynamicChoice`.

Main Chapter 7 source coverage is complete; its Appendix 6 remains in progress.
This checkpoint implements Proposition 7.1, every part of Problems 7.1–7.4 including
the additional additive representation, the general reward/menu restrictions, the literal
menu examples and the infinite-horizon consumption example.
It also develops nonnegative discrete Bellman theory, positive-reward convergence and
signed quasi-integrable convergence on general measurable path spaces. Bounded-discounted
optimal values and upper/lower history envelopes have uniform convergence proofs.
The new path-law construction works on arbitrary measurable coordinate spaces and proves
the signed tower law. A6.7 and A6.8 strategy verification use date-indexed countable partial-history spaces.
`TrajectoryOptimality` connects these results directly to the constructed path laws.
Signed Bellman now follows from constructed contingent strategies. Finite feasible action
sets yield a conserving strategy, optimal under upper convergence. A common measurable
probability-one subset suffices for the one-sided bound and convergence conditions.
The [source map](docs/source-map.md) records the main chapter coverage and the substantial
outstanding [Appendix 6 scope](docs/appendix6-source-map.md).

The library contains 579 theorems, including 27 attributed prerequisite theorems from
Chapter 1 and 552 new Chapter 7/Appendix 6 theorems. Completion of a source item is
stated separately from checking the current library's proofs.

This checkpoint passed all 14 verifier regression tests, the full Lake build, fresh source
compilation and the transitive-axiom audit of all 824 named declarations across 61 modules.
The generated verification record identifies the checked source snapshot.

| Module | Theorems | Contents |
| --- | ---: | --- |
| [RandomReturnControl](DynamicChoice/RandomReturnControl.lean) | 12 | Literal Appendix Problem 9, exact values and optimality against all history policies under constructed infinite path laws. |
| [BinaryControl](DynamicChoice/BinaryControl.lean) | 14 | State-dependent binary expectation, telescoping Bellman verification and the exact fair-expectation special case. |
| [BinaryControlPaths](DynamicChoice/BinaryControlPaths.lean) | 5 | Constructed infinite controlled path laws, finite coordinate integrals and discounted realized-reward expectation. |
| [ButtonMachine](DynamicChoice/ButtonMachine.lean) | 24 | Literal Example 6 and both Problem 8 variants: global full-history optimality, exact values and discount threshold 10/11. |
| [ButtonPolicyIteration](DynamicChoice/ButtonPolicyIteration.lean) | 9 | Exact initial and improved policies, certified printed rounding, one-step deviations and infinite expected-value improvement. |
| [Basic](DynamicChoice/Basic.lean) | 5 | Attributed Chapter 1 preference and choice definitions. |
| [Rationalization](DynamicChoice/Rationalization.lean) | 12 | Attributed Chapter 1 rationalization and utility-choice facts. |
| [FiniteUtility](DynamicChoice/FiniteUtility.lean) | 10 | Attributed finite utility representation from lower contour cardinalities. |
| [Menus](DynamicChoice/Menus.lean) | 9 | Nonempty finite menus, union maxima, Proposition 7.1 and costly restriction. |
| [MenuRewards](DynamicChoice/MenuRewards.lean) | 12 | Both general joint reward/menu restrictions and their literal observed-choice contradictions, without additive or separable utility. |
| [ChangingTastes](DynamicChoice/ChangingTastes.lean) | 13 | Union selection, contraction, pair-revealed preference and complete Problem 7.3. |
| [MenuExamples](DynamicChoice/MenuExamples.lean) | 16 | Eight condensed and 48 contingent plans, three fish plans, and the literal changing-taste, self-control and flexibility examples. |
| [Flexibility](DynamicChoice/Flexibility.lean) | 18 | Both directions of Problem 7.4's finite subjective-state representation, including strict increase on the range. |
| [LogAllocation](DynamicChoice/LogAllocation.lean) | 3 | Global weighted-log allocation and negative-infinite boundary utility. |
| [VegetableConsumption](DynamicChoice/VegetableConsumption.lean) | 10 | Exact stable and naive vegetable plans, global future allocation and Problems 7.1(a,b,d). |
| [SophisticatedVegetables](DynamicChoice/SophisticatedVegetables.lean) | 14 | Constructed cubic root, global product optimization and Problem 7.1(e). |
| [AcquiredTastes](DynamicChoice/AcquiredTastes.lean) | 19 | Constructed marginal-value root, global acquired-taste optimization and sequential consistency in Problem 7.1(c). |
| [SquareRootAllocation](DynamicChoice/SquareRootAllocation.lean) | 7 | Global and strict weighted square-root allocation, including zero consumption. |
| [HyperbolicDiscounting](DynamicChoice/HyperbolicDiscounting.lean) | 14 | Exact commitment, naive and sophisticated plans in Problem 7.2(a–c). |
| [DiscreteExpectation](DynamicChoice/DiscreteExpectation.lean) | 6 | Extended nonnegative discrete expectation, directed suprema and contingent selections. |
| [PrincipleOfOptimality](DynamicChoice/PrincipleOfOptimality.lean) | 10 | Bellman equation from tower/pasting laws, conserving/unimprovable strategies and finite-horizon converse implications. |
| [OnePeriodDecision](DynamicChoice/OnePeriodDecision.lean) | 4 | Concrete arbitrary-outcome decision model satisfying the tower/pasting interface, with a binary example. |
| [PositiveRewards](DynamicChoice/PositiveRewards.lean) | 9 | Truncation, general measurable positive-reward convergence and convergence of optimal values. |
| [ExtendedExpectation](DynamicChoice/ExtendedExpectation.lean) | 5 | Canonical signed extended expectation, quasi-integrability and decomposition with either expected component finite. |
| [SignedRewards](DynamicChoice/SignedRewards.lean) | 20 | A6.11's one-sided signed convergence, every starting date and discount normalization, plus A6.12(a) with both infinite endpoints. |
| [SignedRewardExamples](DynamicChoice/SignedRewardExamples.lean) | 8 | Mixed positive/negative reward witness whose finite-horizon expected values converge to negative infinity. |
| [HistoryEnvelopes](DynamicChoice/HistoryEnvelopes.lean) | 8 | Upper/lower envelopes, perfect recall and lower convergence for positive adapted rewards. |
| [DiscountedRewards](DynamicChoice/DiscountedRewards.lean) | 9 | Summability, geometric tail estimates, measurability and integrability on arbitrary path spaces. |
| [DiscountedValueIteration](DynamicChoice/DiscountedValueIteration.lean) | 6 | Uniform errors pass through arbitrary suprema; the bounded-discounted case of A6.12(b). |
| [BoundedSignedBridge](DynamicChoice/BoundedSignedBridge.lean) | 5 | Real discounted utilities and Bochner expectations equal their general signed extended counterparts. |
| [DiscountedEnvelopes](DynamicChoice/DiscountedEnvelopes.lean) | 6 | A6.8(c)'s upper/lower history-envelope bounds and convergence, including zero discount. |
| [DelayedLoss](DynamicChoice/DelayedLoss.lean) | 8 | Literal delayed-loss counterexample to interchanging horizon limits and optimization. |
| [OneSidedConvergence](DynamicChoice/OneSidedConvergence.lean) | 11 | Signed monotone and antitone convergence with one finite uniform bound, expectation order and infinite constants. |
| [NegativeEnvelopes](DynamicChoice/NegativeEnvelopes.lean) | 2 | Negative-reward upper convergence, including utility equal to minus infinity. |
| [ConditionalPaths](DynamicChoice/ConditionalPaths.lean) | 11 | General Ionescu–Tulcea conditional path laws, finite marginals, uniqueness, consistency and signed tower laws. |
| [SignedOptimality](DynamicChoice/SignedOptimality.lean) | 14 | Signed value recursion, optimality implies conservation, unimprovability equivalence, finite iteration and A6.7 verification on date-indexed histories. |
| [SignedRewardOptimality](DynamicChoice/SignedRewardOptimality.lean) | 4 | Positive, negative and bounded-discounted strategy-optimality implications through the signed interface. |
| [TrajectoryOptimality](DynamicChoice/TrajectoryOptimality.lean) | 5 | Constructed dependent-history model, perfect recall and direct verification theorems for strategy-dependent infinite trajectory laws. |
| [ExpectationTranslation](DynamicChoice/ExpectationTranslation.lean) | 3 | Finite translations of extended expectations under either one-sided bound. |
| [SignedSelection](DynamicChoice/SignedSelection.lean) | 4 | Cofinal and uniform epsilon contingent selections; both signed expectation/supremum interchanges. |
| [SignedBellman](DynamicChoice/SignedBellman.lean) | 4 | Signed Bellman from kernel pasting and optimality implies unimprovability. |
| [TrajectoryPasting](DynamicChoice/TrajectoryPasting.lean) | 4 | Finite and infinite trajectory locality on histories extending a given prefix. |
| [ControlledStrategies](DynamicChoice/ControlledStrategies.lean) | 7 | Primitive feasible-law strategies, constructed contingent pasting and signed Bellman. |
| [FullProbabilityRestriction](DynamicChoice/FullProbabilityRestriction.lean) | 10 | Restriction to a common measurable probability-one domain, preserving values, pasting and verification. |
| [FiniteActionExistence](DynamicChoice/FiniteActionExistence.lean) | 7 | Finite feasible-law maximizers assemble into conserving and upper-convergent optimal strategies. |
| [SignedFiniteHorizon](DynamicChoice/SignedFiniteHorizon.lean) | 4 | Terminal-history utility and both signed finite-horizon converse implications. |
| [ActionStrategies](DynamicChoice/ActionStrategies.lean) | 12 | Pure actions, probability transitions, strategy reindexing and direct signed Bellman/finite-action existence. |
| [ZeroDiscount](DynamicChoice/ZeroDiscount.lean) | 6 | Bounded counterexample to the zero-discount continuation-optimality equivalence and its positive-discount repair. |
| [FiniteLogSavings](DynamicChoice/FiniteLogSavings.lean) | 21 | Literal Example 1: budget equivalence, exact global consumption optimum and backward Bellman equations with all boundary consumptions. |
| [SquareRootSavings](DynamicChoice/SquareRootSavings.lean) | 18 | Exact square-root Bellman maxima, scalar value-iteration convergence and certified printed constants. |
| [BinaryExpectations](DynamicChoice/BinaryExpectations.lean) | 11 | Finite fair-return expectation, telescoping Bellman bounds and infinite reward summability. |
| [ContingentSavings](DynamicChoice/ContingentSavings.lean) | 12 | All feasible contingent savings plans, constructed fixed-fraction policy and exact optimal value. |
| [BinaryPathLaw](DynamicChoice/BinaryPathLaw.lean) | 9 | Ionescu–Tulcea fair-return law, finite expectation bridge and actual infinite path-utility optimality. |
| [MenuClosure](DynamicChoice/MenuClosure.lean) | 8 | Rank-preserving closure under valueless additions, monotonicity and strict ranks of larger closed menus. |
| [AdditiveWeights](DynamicChoice/AdditiveWeights.lean) | 11 | Constructed nonnegative residual masses, conservation over supersets and additive statewise maxima. |
| [AdditiveFlexibility](DynamicChoice/AdditiveFlexibility.lean) | 6 | Full additive Problem 7.4 representation in both directions from the primitive rationality and menu axioms. |
| [AlmostSureConvergence](DynamicChoice/AlmostSureConvergence.lean) | 2 | Almost-sure one-sided extended monotone convergence with common envelope bounds |
| [PolicyImprovement](DynamicChoice/PolicyImprovement.lean) | 5 | Strategy-specific transience and A6.10(a–d) with explicit matching global bounds |
| [TransienceGap](DynamicChoice/TransienceGap.lean) | 9 | Countable counterexample to the printed envelope-integral limit interchange |
| [StoppingPaths](DynamicChoice/StoppingPaths.lean) | 13 | Actual conditional path and transition laws for every deterministic stopping plan |
| [StoppingExamples](DynamicChoice/StoppingExamples.lean) | 16 | Both literal stopping examples, unattained optimal value and nonoptimal conserving/unimprovable plans |

The signed Bellman implementation allows unbounded utility on one side and retains infinite
expectations. `SignedSelection` proves contingent selection separately for each direction
of the uniform bound: increasing cofinal sequences for the lower bound and uniform
epsilon approximation for the upper bound. `ControlledStrategies` starts with feasible
next-observation probability laws, constructs every history-dependent plan, and proves
the required kernel pasting from trajectory locality. No pasting hypothesis is left in
`controlled_bellman`. Actions can be encoded in observed coordinates; the formal primitive
action set in `ControlledStrategies` is a set of feasible next-observation laws.
`ActionStrategies` supplies the exact primitive-action adapter: history-dependent action
types and their probability transitions generate those law sets, and every feasible-law
plan has a pure-action implementation. Signed Bellman and finite-action existence are
therefore available directly for action-labelled strategies.

`ConditionalPaths` constructs path laws using Mathlib's Ionescu–Tulcea theorem, with
arbitrary measurable coordinate spaces, no finite-state assumption and no attainment
assumption. It proves the signed tower law under either finite uniform utility bound.
`SignedRewards` separately proves A6.11 and identifies infinite additive utility with the
limit of finite real reward sums, allowing mixed signs and either infinite endpoint.

`SignedOptimality` derives both A6.7 sufficiency arguments from supported conditional
probability kernels and their one-step composition law. It proves finite iteration from
the conserving/unimprovable definitions, then uses one-sided monotone convergence.
Each date has its own countable partial-history type. `trajectoryProblem` supplies all
support and composition laws from Ionescu–Tulcea, and proves perfect recall. Consequently
`constructed_conserving_optimal` and `constructed_unimprovable_optimal` apply directly to
given measurable strategy transitions. Countable coordinate spaces suffice; complete
infinite trajectories may be uncountable. `signed_optimal_unimprovable` supplies the other
necessary condition. `SignedFiniteHorizon` proves both signed finite-horizon converses.
`controlled_exists_optimal_upper` proves optimal existence from finite nonempty feasible
law sets and upper convergence. `FullProbabilityRestriction` transports the signed
Bellman and verification theorems to a common measurable probability-one subset, and
`controlled_exists_optimal_on_full_set` supplies the corresponding existence result.

The bounded-discounted optimal-value estimate is `δ^N M / (1 - δ)` and the envelope
estimate is `2 M δ^N / (1 - δ)`. The real/extended bridge identifies their utilities and
expectations with the signed definitions. `proposition_A6_8a`, `proposition_A6_8b` and
`proposition_A6_8c` connect all three reward conditions to the new verification interface.

`FiniteLogSavings` completes the four-period consumption example with wealth 1000,
interest 5% and utility discount 0.9. Sequential solvency is equivalent to the printed
present-value budget. The exact plan is `1000000 / 3439 × (189 / 200)^t`.
The backward value functions and Bellman maxima are proved for every finite remaining
horizon; the plan matches the four prescribed fractions at its actual account balances.
Zero consumption and zero wealth retain negative-infinite logarithmic utility.

The infinite square-root example is also complete. Its exact consumption share is
`1 - k²`, where `k = (9 / 20) × (√(21 / 20) + √(28 / 25))`, and its value is
`√wealth / √(1 - k²)`. Rational inequalities certify the printed 12.137869% share and
2.87030984 value coefficient. The optimal plan is compared against every feasible
contingent return-history plan. The fair-return infinite path law is constructed, and
the sum of finite expected rewards is proved equal to its actual expected path utility.

Problem 7.4's additive construction assigns a natural preference rank to every menu,
extends it to a strictly inferior empty set, and closes menus under valueless additions.
An exponentially decreasing rank transform supplies nonnegative residual masses on
closed menus. Their sums reproduce an increasing transform of the original rank, giving
a sum of statewise maximum utilities. Both strict rankings and all indifferences are
preserved; `problem_7_4_additive_iff` proves both directions from the original axioms.

The source allows zero discount but later identifies original optimality with continuation
optimality. `zero_discount_optimality_counterexample` shows why this identification needs
positive discount after date zero. This does not affect the zero-discount geometric
convergence results. See the [endpoint correction](docs/corrections.md).

## Build and verification

From this chapter directory, using the pinned Lean toolchain, run

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```

The verifier freshly compiles all source and audits the transitive axioms of every
named declaration. Its generated [record](verification/verification.json) identifies
the source hashes and checked scope. See [source conventions](docs/corrections.md)
and [third-party notices](THIRD_PARTY_NOTICES.md) for attribution and interpretation.
