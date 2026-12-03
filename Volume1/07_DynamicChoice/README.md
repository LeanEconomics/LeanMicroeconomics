# Dynamic Choice

This is the independent `Volume1/07_DynamicChoice` proof project in Kreps Foundations.
Its Lake package and Lean library are `DynamicChoice`, with namespace `Kreps.DynamicChoice`.

Chapter 7 is in progress. This checkpoint implements Proposition 7.1, all parts of
Problems 7.1–7.3, the main representation in Problem 7.4, the general reward/menu
restrictions, and the literal menu examples.
It also develops nonnegative discrete Bellman theory, positive-reward convergence and
signed quasi-integrable convergence on general measurable path spaces. Bounded-discounted
optimal values and upper/lower history envelopes have uniform convergence proofs.
The new path-law construction works on arbitrary measurable coordinate spaces and proves
the signed tower law. A6.7 and A6.8 strategy verification use date-indexed countable partial-history spaces.
`TrajectoryOptimality` connects these results directly to the constructed path laws.
The [source map](docs/source-map.md) records the additional additive representation in
Problem 7.4, and the substantial outstanding [Appendix 6 scope](docs/appendix6-source-map.md).

The library contains 313 theorems, including 27 attributed prerequisite theorems from
Chapter 1 and 286 new Chapter 7/Appendix 6 theorems. Completion of a source item is
stated separately from checking the current library's proofs.

This checkpoint passed all 14 verifier regression tests, the full Lake build, fresh source
compilation and the transitive-axiom audit of all 461 named declarations across 33 modules.
The generated verification record identifies the checked source snapshot.

| Module | Theorems | Contents |
| --- | ---: | --- |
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

The original nonnegative Bellman interface permits infinite history and strategy spaces.
Its tower and pasting laws are explicit assumptions, with concrete witnesses in
`OnePeriodDecision`. Signed Bellman pasting and epsilon-optimal strategy selection remain
open. They are separate from constructing a law for a given measurable strategy.

`ConditionalPaths` constructs the latter using Mathlib's Ionescu–Tulcea theorem, with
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
infinite trajectories may be uncountable. Finite-action existence and optimality implying
unimprovability still require the pending signed Bellman/pasting development.

The bounded-discounted optimal-value estimate is `δ^N M / (1 - δ)` and the envelope
estimate is `2 M δ^N / (1 - δ)`. The real/extended bridge identifies their utilities and
expectations with the signed definitions. `proposition_A6_8a`, `proposition_A6_8b` and
`proposition_A6_8c` connect all three reward conditions to the new verification interface.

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
