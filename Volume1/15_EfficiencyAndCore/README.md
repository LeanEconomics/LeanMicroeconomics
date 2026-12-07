# General Equilibrium, Efficiency, and the Core

This independent package formalizes Chapter 15 of Kreps I, pp. 358–385. Its finite-economy
results, exercises and mathematical diagram claims have completed source review.
The checkpoint contains 310 theorems and 508 declarations across 41 modules: 201 chapter
results and 109 attributed prerequisites. The [source map](docs/source-map.md)
records every numbered result, example and problem, with the scope of contextual discussions.

Both welfare theorems, quasi-equilibrium qualifications, weak-blocking core membership,
all five production-rights cases, equal treatment and Lindahl efficiency are formalized.
The literal Alice–Bob example includes the unique equilibrium allocation, a feasible strict
Pareto improvement, and Bob's failure of local insatiability. The second welfare theorem
constructs the redistribution of endowments and ownership, including zero total value.
Problem 15.4 supplies a continuous, convex, locally insatiable two-consumer economy whose
efficient boundary allocation cannot become Walrasian under any redistribution.
Both Debreu–Scarf results are proved: Proposition 15.11 retains strictly positive aggregate
endowment while allowing individual endowments to vanish; Proposition 15.12 requires no
convexity, monotonicity or positive endowment. The differential alternative, weak-to-strict
blocking construction, replica-core nesting and all explicit exercise requests are now proved.
The literal logarithmic externality example has a complete efficient frontier and ordinary
equilibrium classification, plus an exact efficient Lindahl equilibrium and global uniqueness
up to common positive price scaling and irrelevant self-transfers. No interiority or transfer
sign is assumed in that uniqueness theorem. A [source correction](docs/corrections.md) records
the omitted nonzero-price qualification in Proposition 15.4.

The Lake package and Lean library are `EfficiencyAndCore`; chapter numbers appear only in
the outer directory. Run from this directory using the pinned toolchain:

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```

The full build, fresh source compilation, all 508 declaration axiom audits and all 14 verifier
tests passed on 2026-12-03. Only `propext`, `Classical.choice` and `Quot.sound` occur in
transitive proof dependencies. The verification record identifies the exact checked snapshot.

| Module | Theorems | Contents |
| --- | --- | --- |
| `Welfare` | 10 | First welfare theorem, value separation and the two local-insatiability bridges |
| `QuasiEquilibrium` | 12 | Definition 15.3, both directions of corrected 15.4, all of 15.5 and the zero-price counterexample |
| `SeparationSupport` | 4 | Coordinate duality and three attributed finite-dimensional separation prerequisites |
| `WelfareSupport` | 7 | Convex strict improvements, aggregate separation, nonnegative nonzero prices and individual support |
| `Redistribution` | 4 | Explicit proportional endowment and ownership redistribution; exact Proposition 15.6 |
| `QuasiOnlyExample` | 11 | Problem 15.4: primitive assumptions, efficient allocation, quasi-equilibrium and impossibility of Walrasian redistribution |
| `Core` | 16 | Weak blocking, exchange core, individual rationality, all five production rights and 15.8–15.9 |
| `Replicas` | 7 | Exact 15.10, identical-budget uniqueness, Problems 15.8–15.9 and equilibrium replication |
| `ReplicaRounding` | 2 | Attributed integer approximation and finite replica-coalition sums |
| `CoreSeparation` | 1 | Equations 15.3–15.4 and nonconvex improving-trade separation from all replica cores |
| `CoreConvergence` | 5 | Exact Proposition 15.12 and Problem 15.10, including strict exclusion for interior consumption |
| `DebreuScarf` | 6 | Exact Proposition 15.11 with aggregate endowment positivity, including zero individual wealth |
| `Lindahl` | 6 | Full-plan budgets, transfer cancellation and Proposition 15.13 |
| `SatiationExample` | 13 | Literal square-root/cubic Alice–Bob example and unique equilibrium allocation |
| `WelfareExercises` | 10 | Equality-feasibility first welfare theorem, Problems 15.1 and 15.3 |
| `BlockingExercises` | 5 | Positive-donor strict blocking construction and replica-core nesting |
| `EdgeworthCore` | 4 | Exact two-person core criterion and a nonequilibrium core point |
| `DifferentialPrerequisites` | 3 | Attributed calculus and coalition prerequisites |
| `DifferentialCore` | 7 | Primitive supporting marginals and the exact excluded-copy differential proof |
| `LogSupport` | 4 | Global logarithmic supporting inequalities, including strictness |
| `LogPlanner` | 4 | Unique clipped logarithmic planner solutions including zero-weight endpoints |
| `UtilitySeparation` | 4 | Attributed Chapter 8 nonnegative supporting welfare weights |
| `ExternalityBasic` | 4 | Literal logarithmic utilities, endowments, transfers and full-plan budgets |
| `ExternalityFrontier` | 13 | Exact characterization of every efficient allocation, including boundaries |
| `ExternalityOrdinary` | 15 | All ordinary equilibria and their inefficiency, with endogenous positive prices |
| `ExternalityLindahl` | 7 | Exact algebraic Lindahl witness, global optimization and Pareto efficiency |
| `LogBudgetKKT` | 9 | Primitive global logarithmic optimization, derived price signs and boundary KKT conditions |
| `ExternalityBoundary` | 5 | Exclusion of every boundary and exact quadratic elimination |
| `ExternalityBudgets` | 8 | Full four-coordinate optimization with arbitrary signed bilateral transfers |
| `ExternalityUniqueness` | 1 | Global uniqueness at normalized prices, including zero irrelevant transfers |
| `ExternalityGlobal` | 4 | Derived positive first price, scale invariance and unrestricted-price uniqueness |
| `CoverGeometry` | 3 | Opposite net trades, zero midpoint and translated supporting budget hyperplane |
| `Averaging` | 4 | Attributed finite-averaging proofs supporting exact equal treatment |
| `GeneralEquilibrium/Basic` | 10 | Attributed Chapter 14 economy and equilibrium foundations |
| `ClassicalDemand/Basic` | 18 | Attributed preference and Euclidean-distance interfaces |
| `ConsumerChoice/` | 45 | Attributed commodities, budgets and demand foundations |
| `ConsumerDemand/` | 14 | Attributed Chapter 3 orthant and budget foundations |
| `PreferenceProperties/Basic` | 5 | Attributed preference foundations |

The economy and equilibrium objects are local copies of Chapter 14. Explicit theorems connect
its metric local insatiability to the Euclidean convention used in earlier demand theory.
All copied material is compiled and audited in this package; there is no cross-chapter Lake
dependency. Provenance is recorded in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
