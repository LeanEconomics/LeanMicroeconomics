# Aggregation

An independent Lean formalization of David M. Kreps, *Microeconomic Foundations I*,
Chapter 13, pp. 306–328. This is a verified checkpoint, **not a completed chapter**.
The [source map](docs/source-map.md) inventories the numbered results, examples and problems.

| Source | Checked result | Module |
| --- | --- | --- |
| Figure 13.1, pp. 318–319 | Proved: explicit continuous monotone utility and closed free-disposal technology, exact two-point demand/netput supply at equal prices, nonconvex preferences/technology/optimizer sets, original excess-demand correspondence, common tangencies and actual 100-agent replication. | `FigureGeometry` |
| Proposition 13.1, pp. 308–309 | Proved: extended-real profits, supply sets, and attainment aggregate. | `FirmAggregation` |
| Proposition 13.2, pp. 311–312 | Proved: identical convex homothetic preferences aggregate as full demand correspondences for every nonnegative income distribution. | `Antonelli` |
| Quasilinear example, p. 313 | Corrected and proved: finite surplus attainment yields the stated high-income affine demands and aggregate distribution independence; an explicit strictly concave counterexample shows that the threshold need not exist otherwise. | `QuasilinearBundles`, `QuasilinearThreshold` |
| Equation (13.1), pp. 312–313 | Proved: distribution independence yields common affine Engel slopes on open convex product income ranges; the converse, vector form, Walras normalization and zero-income intercept follow. | `AffineEngelCurves` |
| Proposition 13.3; Problem 13.4(a–e), pp. 314, 327–328 | Proved: the constructed weighted-product representative utility attains its maximum and rationalizes fixed-share aggregate demand; income allocation is uniquely optimal, including zero shares and zero income, and representative preferences are homothetic. | `IncomeAllocation`, `RepresentativeAggregation` |
| Proposition 13.4(a–e), p. 315 | Proved: the endowment consumer problem has optimizing solutions, the stated convexity/uniqueness and continuity properties, price homogeneity and Walras' law, including zero endowments. | `EndowmentDemand` |
| Definition 13.5; Proposition 13.6; Problem 13.5, pp. 315–316, 328 | Proved: individual and aggregate excess demand have the required existence, convexity, sequential continuity, local boundedness, homogeneity and Walras properties. | `ExcessDemand`, `CorrespondenceAggregation` |
| Corollary 13.7, p. 316 | Proved: strictly convex preferences yield continuous individual and aggregate excess-demand functions, homogeneous in prices and satisfying Walras' law. | `ExcessDemandFunction` |
| Revealed preference, p. 317 | Proved: individual net trades cannot be mutually strictly affordable at two observed prices. | `ExcessDemand` |
| Endowment-value comparative statics, p. 315 | Proved: price quasiconvexity and weak endowment monotonicity; strict endowment monotonicity under local insatiability. The separate price-antitonicity correction is below. | `EndowmentComparativeStatics` |
| Endowment-value price monotonicity, p. 315 | Corrected: a continuous locally insatiable utility and fixed endowment have indirect values 1 and 2 at componentwise increasing prices. | `EndowmentPriceCounterexample` |
| Example p. 313; Problem 13.3, p. 327 | Proved: the literal individual choices maximize explicit continuous concave locally nonsatiated utilities; their aggregates have no locally nonsatiated representative utility. | `FixedShareExample` |
| Proposition 13.10(a,b), p. 320 | Proved: convex hull commutes with finite sums, and only dimension-many summands need convexification. | `Convexification` |
| Definition 13.9, p. 320 | Corrected and proved: scalar radius is an extended nonnegative infimum; bounded sets have finite radius, convex sets have zero radius, and finite sets attain it. A Euclidean counterexample disproves unconditional attainment. | `InnerRadius`, `RadiusNonattainment` |
| Proposition 13.10(c), p. 320 | Proved with the corrected infimum convention: aggregate scalar radius is bounded by the sum of the largest individual radii, with an explicit descending-order bridge. | `InnerRadius`, `LargestRadii` |
| Corollary 13.11, p. 320 | Proved with the corrected infimum convention: every positive partial sum of a heterogeneous sequence has scalar radius at most `k × B`, and its average has radius at most `k × B / n`, in the Euclidean metric. | `InnerRadius`, `LargestRadii` |
| 100-consumer example, pp. 318–319 | Proved: exactly 101 aggregate bundles, the exact per-capita grid, and its nonconvexity. | `TwoPointReplication` |
| Problem 13.6, p. 328 | Corrected and proved: compactness supplies positive coefficients; the prescribed components sum to excess demand, obey Walras' law and satisfy strict revealed preference at distinct prices. | `DebreuDecomposition` |
| Problem 13.7, p. 328 | Proved: exact inner radii 1 for the real four-point grid and √5/2 for its Cartesian square, with explicit Euclidean-distance identification and both bounds. | `GridInnerRadius` |
| Problem 13.2(a,b), pp. 326–327 | Proved: common affine income slopes preserve the local integrability conditions; locally Gorman actual indirect values imply singleton common-affine demand, with positive income coefficient derived. | `AggregateIntegrability`, `GormanIndirectUtility` |
| Problem 13.1, p. 326 | Proved: identical continuous locally nonsatiated homothetic preferences can fail the demand-aggregation identity without convexity. | `HomotheticCounterexample` |

The package uses the same pinned Lean 4.34.0 / Mathlib 4.34.0 environment as Chapters 1–12.
Its Lake package and library are `Aggregation`, and its namespace is `Kreps.Aggregation`.
The outer directory carries the book chapter number; Lean identifiers do not.
There is no Lake dependency on another chapter. Attributed local copies retain the production,
demand, preference and finite-dimensional convexification foundations; see
[third-party notices](THIRD_PARTY_NOTICES.md).

The radius certificate uses the norm supplied by its ambient space. Specializing to
`EuclideanSpace ℝ (Fin k)` gives Kreps's Euclidean metric; it must not be confused with the
default supremum norm on `Fin k → ℝ`. The dimension-sensitive proof works for arbitrary
finite-dimensional real normed spaces.

The change from “smallest radius” to infimum is necessary for arbitrary subsets. The strict
exterior of the unit disk in the Euclidean plane has inner radius 1, but its radius certificates
are exactly the numbers greater than 1. This counterexample and the corrected scalar bounds
are formalized; see [corrections](docs/corrections.md). The proofs never assume attainment.

## Library map

| Module or directory | Purpose |
| --- | --- |
| `FigureGeometry` | Explicit qualitative realization of both Figure 13.1 panels, exact optimizer and net-trade sets, and connection to 100-agent replication. |
| `AggregateIntegrability`, `GormanIndirectUtility` | Local aggregation of actual derivatives and Slutsky conditions; the Gorman formula derived through Roy identity. |
| `AffineEngelCurves` | Distribution independence implies common affine Engel slopes on open convex income ranges. |
| `QuasilinearBundles`, `QuasilinearThreshold` | Finite-target demand, common affine slopes, actual aggregate independence and the missing-threshold counterexample. |
| `IncomeAllocation`, `RepresentativeAggregation` | Optimal income shares, attained representative utility, primitive demand aggregation and Problem 13.4. |
| `DebreuDecomposition` | Prescribed preliminary SMD construction and the distinct-price correction. |
| `EndowmentComparativeStatics` | Price quasiconvexity and weak/strict endowment monotonicity for the actual CP-E value. |
| `FirmAggregation` | Chapter-numbered profit, supply and attainment statements. |
| `Antonelli` | Full correspondence aggregation from convex homothetic preferences, including zero incomes. |
| `EndowmentDemand` | The explicit endowment-to-income bridge and all parts of Proposition 13.4. |
| `CorrespondenceAggregation` | Product and continuous-image topology, with the necessary local compact bounds. |
| `ExcessDemand`, `ExcessDemandFunction` | Net-trade definitions, aggregate correspondence properties and continuous unique selections. |
| `EndowmentPriceCounterexample` | Checked correction to price monotonicity at fixed endowment. |
| `FixedShareExample` | All four literal observations, spending identities, explicit utility witnesses and aggregate impossibility. |
| `Convexification` | Minkowski sums, Shapley–Folkman, radius certificates and heterogeneous per-capita bounds. |
| `InnerRadius` | Scalar inner radius, finite-set attainment, scalar Shapley–Folkman bounds, exact scaling and sequence bounds. |
| `GridInnerRadius` | Exact radii of the literal one-dimensional and planar grids in Problem 13.7. |
| `LargestRadii` | Descending-order sums and explicit Euclidean specializations. |
| `RadiusNonattainment` | Euclidean counterexample to unconditional existence of a smallest radius. |
| `TwoPointReplication` | Exact integer grids, their cardinality, per-capita scaling and nonconvexity. |
| `HomotheticCounterexample` | Primitive utility witness disproving aggregation without convexity in Problem 13.1. |
| `ConvexificationSupport` | Attributed general Shapley–Folkman proof, replication geometry, Hausdorff approximation and two-point approximation. |
| `Production/` | Attributed production sets, extended-real profit, supply and aggregation proofs. |
| `ClassicalDemand/` | Attributed demand, preference representation, local nonsatiation and duality foundations. |
| `ConsumerChoice/`, `Consumer/`, `Preference/` | Attributed finite-commodity and earlier Kreps foundations needed by those proofs. |

## Verification

Run from this directory:

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```

The unchanged verifier checks every library module against `proof-manifest.json`, recompiles
the source in one fresh Lean file, and checks every declaration's transitive axioms.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The verifier's JSON records
a source-specific run; it does not establish textbook completeness.
