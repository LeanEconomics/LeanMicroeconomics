# The Expenditure-Minimization Problem

This independent package develops Chapter 10 of Kreps I, pp. 233–257. The source inventory is complete.
The checkpoint has 746 theorems and 988 audited declarations across 63 modules.
Of these, 225 theorems are new Chapter 10 results and 521 are attributed prerequisites.
The full build, fresh compilation, axiom audit and all 14 verifier tests passed on
2026-12-03. The [source map](docs/source-map.md) lists the exact statement coverage and regularity dependencies.

The Lake package and Lean library are `ExpenditureMinimization`. Run the following
commands from this directory using the pinned Lean toolchain.

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```

The development reuses attributed local proofs from Kreps Chapters 2–3 and MWG
Chapters 2–3 and 5. All copied material is compiled and audited in this package.

| Module | Theorems | Contents |
| --- | --- | --- |
| `Basic` | 15 | Minimization, binding utility, homogeneity, concavity and unbounded expenditure |
| `ConsumerDuality` | 7 | Demand/value identities, weaker continuous duality and the modified-problem counterexample |
| `CostSupport` | 6 | Attributed compact minimization, support duality and nonconvex Shephard proofs |
| `ComprehensiveHull` | 7 | Hull construction, minimality, finite mixtures and upper-contour characterization |
| `Shephard` | 3 | Both gradient/unique-minimizer implications without a convexity assumption |
| `DemandContinuity` | 8 | Fixed-target and joint demand continuity, compact local bounds and continuous selection |
| `CandidateExpenditure` | 4 | Recovered contour geometry, strict nesting, attainment and exclusion |
| `Recovery` | 7 | Hull expenditure preservation, regular-contour recovery and uniqueness |
| `MonotonicityConvention` | 1 | Jackson's monotonicity equivalence from Chapter 2 |
| `Normality` | 3 | Equivalence of normal and Hicks-normal goods, including zero income |
| `ClosedHullCounterexamples` | 8 | Explicit closed sets with nonclosed convex or comprehensive convex hulls |
| `HullUtility` | 9 | Finite-valued hull utility, monotonicity, quasiconcavity and lower semicontinuity |
| `ClosedHull` | 9 | Closed comprehensive convex hulls, closed parameterized graphs and expenditure equivalence |
| `UtilityRecovery` | 11 | Attained utility, exact contours, continuity, local insatiability and uniqueness |
| `CandidateUtility` | 12 | Attained construction from candidate expenditure and all Proposition 10.16 properties |
| `JacksonRecovery` | 15 | Jackson's condition, continuity equivalence, inverse identities, exact range and uniqueness |
| `Semicontinuity` | 12 | Attainment, expenditure semicontinuity and duality under weaker utility assumptions |
| `DiscontinuousUtility` | 10 | Normalized unbounded jump utility, exact demand and failures of binding and strictness |
| `WeakenedDuality` | 8 | Weak demand inclusions and explicit failures under relaxed duality assumptions |
| `ModifiedExpenditure` | 13 | Reference-bundle expenditure, ordinal representation, continuity and exact recovery |
| `ParabolicContours` | 5 | Explicit quadratic minimizers and costs for the figure construction |
| `FigureExpenditure` | 16 | Continuous, strictly target-increasing candidate expenditure in Figure 10.2 |
| `FigureUtility` | 25 | Exact parabolic contours, discontinuity, strict monotonicity and exceptional-point invariance |
| `RegularityDependencies` | 9 | Separate semicontinuity assumptions for attainment, uniqueness, binding and demand |
| `RegularityExamples` | 8 | Unattained zero expenditure and loss of expenditure continuity without local insatiability |
| `ClassicalDemand/` | 236 | Attributed prerequisite modules |
| `ConsumerChoice/` | 111 | Attributed prerequisite modules |
| `ConsumerDemand/` | 60 | Attributed prerequisite modules |
| `PreferenceProperties/` | 108 | Attributed prerequisite modules |
