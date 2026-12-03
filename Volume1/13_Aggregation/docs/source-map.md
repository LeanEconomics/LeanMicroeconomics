# Chapter 13 source map

Source: Kreps, *Microeconomic Foundations I*, Chapter 13, pp. 306–328. Printed page numbers
are used throughout. The source PDF is excluded from version control. The formulas on
pp. 308, 313 and 320 were checked against rendered page images as well as extracted text.

**This is a checkpoint.** “Proved” applies only to the stated entry, not to the chapter.
Copied supporting theorems are reusable infrastructure, not substitutes for source wrappers.

## Numbered results

| Item | Pages | Status | Formalization or outstanding obligation |
| --- | --- | --- | --- |
| Proposition 13.1 | 308–309 | Proved | `proposition_13_1_a`, `proposition_13_1_b`, `proposition_13_1_attainment`. Nonempty arbitrary firm sets, all prices, extended-real profits including `+∞`; no convexity or maximizer assumption. |
| Proposition 13.2, Antonelli | 311 | Open | Identical continuous convex homothetic preferences, correspondence-valued demands and all nonnegative income vectors, including zero components and zero total income. Prove the representative-demand equality from those primitive assumptions. |
| Proposition 13.3, Eisenberg/Chipman–Moore | 314 | Open | Continuous nonnegative degree-one homogeneous individual utilities, each nontrivial, nonnegative shares summing to one; weighted-product utility defined by feasible allocations; prove aggregate individual maximizers maximize representative utility. Handle zero shares explicitly. |
| Proposition 13.4(a–e) | 315 | Open | Endowment-budget existence, finite indirect utility, convexity/uniqueness, sequential continuity properties, homogeneity and Walras' law, with the printed hypotheses. Reuse earlier demand results through explicit endowment-budget bridges. |
| Definition 13.5 | 315–316 | Open | Individual excess-demand and aggregate excess-demand correspondences as translated demands and Minkowski sums. |
| Proposition 13.6 | 316 | Open | Aggregate excess-demand sequential upper behavior and local boundedness, degree-zero homogeneity, Walras' law, and convex-valuedness. |
| Corollary 13.7 | 316 | Open | Strictly convex preferences yield individual and aggregate continuous excess-demand functions with homogeneity and Walras' law. |
| Theorem 13.8, Sonnenschein–Mantel–Debreu | 317 | Open | Full realization of continuous homogeneous Walras-law functions on the prescribed normalized positive-price region by `k` consumers, with continuous strictly convex nondecreasing preferences. A proof assuming rationalization is not acceptable. |
| Definition 13.9 | 320 | Partial | `InnerRadiusBound X r` is the exact radius-certificate condition via `convexHull (X ∩ closedBall x r)`. Convex sets have certificate zero. Define scalar inner radius, prove the infimum/certificate bridge and bounded-set finiteness, and resolve the printed “smallest” convention. |
| Proposition 13.10(a) | 320–324 | Proved | `proposition_13_10_a`: convex hull of a finite Minkowski sum equals the sum of the hulls; arbitrary finite index type and empty-set endpoints included. |
| Proposition 13.10(b) | 320–324 | Proved | `proposition_13_10_b`: every convexified sum has a decomposition with at most `finrank ℝ E` components outside the original sets. Uses the full lifted Carathéodory proof in `ConvexificationSupport`. |
| Proposition 13.10(c) | 320–324 | Partial | `proposition_13_10_c`: individual certificates and a bound for sums over every subfamily of size at most dimension yield an aggregate certificate. Finish the scalar inner-radius and sorted-largest-radii interface; do not identify inner radius with Hausdorff distance. |
| Corollary 13.11 | 320 | Partial | `corollary_13_11_sum`, `innerRadiusBound_smul`, `corollary_13_11_average`: full heterogeneous finite-sum and per-capita certificate bounds. Scalar-radius/sequence wrappers remain open. No identical-set or diameter assumption replaces the uniform inner-radius assumption. |

## Examples, figures and unnumbered arguments

| Item | Pages | Status | Formalization or outstanding obligation |
| --- | --- | --- | --- |
| Why representative consumer aggregation differs from firm aggregation | 306–310 | Partial | Complete firm aggregation is proved; the distinct consumer aggregation criteria below remain open. |
| Distribution independence and common affine income slopes | 312–313 | Open | Prove local affine Engel curves and a common slope from differentiability and invariance to income transfers, with `p · b(p) = 1`; prove the converse and the quasilinear local example. |
| Literal fixed-share counterexample | 313 | Proved | `FixedShareExample`: prices `(1,2)` and `(2,1)`, each income 20; choices `(7,6.5)`, `(7,6)`, `(6,7)`, `(6.5,7)`. Totals `(13,13.5)` and `(13.5,13)` cost 40 at their own price and 39.5 at the other. Explicit continuous concave locally nonsatiated utilities rationalize individual observations; no locally nonsatiated aggregate utility rationalizes both totals. |
| Indirect-utility comparative-statics paragraph | 315 | Open source review | Check the claimed nonincreasing-price property when income is the value of endowments. Do not import the fixed-money-income monotonicity theorem without this check. See `corrections.md`. |
| Individual excess-demand revealed preference | 316 | Open | Prove the two-price incompatibility for strictly affordable net trades from primitive consumer hypotheses. |
| Figure 13.1 and the 100-consumer/101-point example | 318–319 | Partial | Copied `twoPoint_mem_perReplica`, `sum_fin_ite_lt`, `exists_nat_near`, `twoPoint_near` prove two-point replication and quantitative approximation. The literal equality and exact 101-point cardinality, per-capita grid, nonconvexity and figure interpretations remain open. |
| General replication convexification | 319–324 | Partial | Full finite-dimensional Shapley–Folkman and heterogeneous radius certificates proved. Copied bounded-identical-set Hausdorff convergence is separately available; it is not the scalar inner-radius theorem. |
| Aumann aggregation and measurable selections | 324–326 | Open | Define the integral of a measurable set-valued map through integrable selections, state precise nonatomicity/measurability/integrable-bound hypotheses, and prove convexity. A finite population approximation does not complete this result. |

## Problems

| Problem | Pages | Status | Formalization or outstanding obligation |
| --- | --- | --- | --- |
| 13.1 | 326 | Open | Analyze aggregation of identical homothetic preferences when convexity is removed; give the required counterexample or qualified result. |
| 13.2(a) | 326–327 | Open | Derive the aggregate integrability conditions from common affine income slopes, preserving the local hypotheses. |
| 13.2(b) | 327 | Open | Derive the Gorman indirect-utility form using Roy's identity and the precise regularity/normalization conditions. |
| 13.3 | 327 | Proved | `firstUtility_rationalizes`, `secondUtility_rationalizes`, their continuity, concavity and local-nonsatiation proofs provide explicit utility witnesses for the literal p. 313 observations. |
| 13.4(a–e) | 327–328 | Open | Complete all steps of the prescribed proof of Proposition 13.3: scaling of unit-income demand, weighted-product income allocation and feasible allocation comparisons, including zero-share endpoints. |
| 13.5 | 328 | Open | Transfer Proposition 13.4 to excess demands and prove Proposition 13.6. |
| 13.6 | 328 | Open | The prescribed SMD preliminary construction: positive coordinate coefficients on normalized prices, the decomposition into `e_h - p_h p`, its aggregate and Walras identities, and the two-price revealed-preference property. |
| 13.7 | 328 | Open | Compute the exact inner radius of `{1,2,3,4}` in one dimension and of its two-dimensional Cartesian square in the Euclidean metric; prove both upper and lower bounds. |

## Reuse and consistency

The independent package contains attributed copies from the repository at commit `1d3b13b`.
The full-copy mapping is supplied to the root coordinator for integration into
`consistency/copies.json`. All copied source bodies match after the declared import and
namespace substitutions and layout changes. Chapter 17's `ShapleyFolkman` has no dependence
on its imported equilibrium definitions; that import is replaced by Mathlib tactics.

Production definitions are the same MWG foundations used in Chapter 9's checkpoint.
Demand and preference foundations are the same earlier Kreps/MWG definitions. A name match
alone is insufficient: future results must provide domain, optimizer, norm and endowment
bridges explicitly. The root coordinator owns the joint consistency audit.
