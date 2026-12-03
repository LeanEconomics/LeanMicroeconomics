# Aggregation

An independent Lean formalization of David M. Kreps, *Microeconomic Foundations I*,
Chapter 13, pp. 306–328. This is a verified checkpoint, **not a completed chapter**.
The [source map](docs/source-map.md) inventories the numbered results, examples and problems.

| Source | Checked result | Module |
| --- | --- | --- |
| Proposition 13.1, pp. 308–309 | Proved: extended-real profits, supply sets, and attainment aggregate. | `FirmAggregation` |
| Example p. 313; Problem 13.3, p. 327 | Proved: the literal individual choices maximize explicit continuous concave locally nonsatiated utilities; their aggregates have no locally nonsatiated representative utility. | `FixedShareExample` |
| Proposition 13.10(a,b), p. 320 | Proved: convex hull commutes with finite sums, and only dimension-many summands need convexification. | `Convexification` |
| Definition 13.9; Proposition 13.10(c), p. 320 | Proved in certificate form: radii bounding every exceptional subfamily bound the aggregate; the scalar-radius and largest-radii interface remains open. | `Convexification` |
| Corollary 13.11, p. 320 | Proved in certificate form: heterogeneous finite sums have radius bound `dim × B`, and averages have bound `dim × B / n`. | `Convexification` |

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

## Library map

| Module or directory | Purpose |
| --- | --- |
| `FirmAggregation` | Chapter-numbered profit, supply and attainment statements. |
| `FixedShareExample` | All four literal observations, spending identities, explicit utility witnesses and aggregate impossibility. |
| `Convexification` | Minkowski sums, Shapley–Folkman, radius certificates and heterogeneous per-capita bounds. |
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
