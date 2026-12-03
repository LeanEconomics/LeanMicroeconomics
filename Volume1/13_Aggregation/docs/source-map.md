# Chapter 13 source map

Source: Kreps, *Microeconomic Foundations I*, Chapter 13, pp. 306–328. Printed page numbers
are used throughout. The source PDF is excluded from version control. The formulas on
pp. 308, 313, 315, 320 and 328 were checked against rendered page images as well as extracted text.

**This is a checkpoint.** “Proved” applies only to the stated entry, not to the chapter.
Copied supporting theorems are reusable infrastructure, not substitutes for source wrappers.

## Numbered results

| Item | Pages | Status | Formalization or outstanding obligation |
| --- | --- | --- | --- |
| Proposition 13.1 | 308–309 | Proved | `proposition_13_1_a`, `proposition_13_1_b`, `proposition_13_1_attainment`. Nonempty arbitrary firm sets, all prices, extended-real profits including `+∞`; no convexity or maximizer assumption. |
| Proposition 13.2, Antonelli | 311 | Proved | `proposition_13_2`: equality of full Minkowski aggregate demand and demand at total income, from continuous utility representing convex homothetic preferences. All nonnegative incomes, zero total income and an empty finite population are included; uniqueness is not assumed. |
| Proposition 13.3, Eisenberg/Chipman–Moore | 314 | Open | Continuous nonnegative degree-one homogeneous individual utilities, each nontrivial, nonnegative shares summing to one; weighted-product utility defined by feasible allocations; prove aggregate individual maximizers maximize representative utility. Handle zero shares explicitly. |
| Proposition 13.4(a–e) | 315 | Proved | `EndowmentDemand`: existence and attained finite value, convexity and uniqueness, joint sequential closed graph/local compact bounds and continuous value, price homogeneity and Walras' law. The explicit continuous endowment-to-income map includes zero endowments. |
| Definition 13.5 | 315–316 | Proved | `ExcessDemand`, `AggregateExcessDemand`, `excessFunction` and `aggregateExcessFunction`; `mem_excessDemand_iff` proves the literal translated membership, and `aggregateExcessDemand_image` identifies the Minkowski sum with the summation image. The singleton correspondence/function bridge is proved from strict convexity. |
| Proposition 13.6 | 316 | Proved | `proposition_13_6_continuity`, `proposition_13_6_homogeneous`, `proposition_13_6_walras`, `proposition_13_6_convex`: finite products and compact subsequences prove the aggregate closed graph and local compact bounds; the algebraic conclusions follow from the primitive individual consumer hypotheses. |
| Corollary 13.7 | 316 | Proved | `ExcessDemandFunction`: strict convexity of represented preferences implies unique optimizing consumption and net trades. Individual and aggregate functions are continuous, degree-zero homogeneous in prices, and obey Walras' law. Individual continuity is joint in prices and endowment. |
| Theorem 13.8, Sonnenschein–Mantel–Debreu | 317 | Open | Full realization of continuous homogeneous Walras-law functions on the prescribed normalized positive-price region by `k` consumers, with continuous strictly convex nondecreasing preferences. A proof assuming rationalization is not acceptable. |
| Definition 13.9 | 320 | Corrected and proved | `innerRadius` is the extended nonnegative infimum of certificates. Every finite strict upper bound is a certificate; bounded sets have finite radius; convex sets have zero radius; finite sets attain their radius. `innerRadius_not_always_attained` disproves unconditional attainment in the Euclidean plane. See `corrections.md`. |
| Proposition 13.10(a) | 320–324 | Proved | `proposition_13_10_a`: convex hull of a finite Minkowski sum equals the sum of the hulls; arbitrary finite index type and empty-set endpoints included. |
| Proposition 13.10(b) | 320–324 | Proved | `proposition_13_10_b`: every convexified sum has a decomposition with at most `finrank ℝ E` components outside the original sets. Uses the full lifted Carathéodory proof in `ConvexificationSupport`. |
| Proposition 13.10(c) | 320–324 | Proved with corrected radius convention | `proposition_13_10_c_scalar` gives the scalar bound for arbitrary finite heterogeneous families, including infinite radii and fewer sets than dimensions. `largestRadiusSum_eq_initial` proves equality with the literal initial sum in descending order; `proposition_13_10_c_sorted` and `proposition_13_10_c_euclidean` expose that bound and the book's Euclidean dimension. The earlier `proposition_13_10_c` remains the certificate supporting lemma. |
| Corollary 13.11 | 320 | Proved with corrected radius convention | `innerRadius_smul` proves exact positive scaling, including infinite and nonattained radii. `corollary_13_11` and `corollary_13_11_euclidean` prove both scalar bounds for every positive partial-sum length from a uniform scalar-radius bound. No radius certificate at the bound, identical-set restriction or diameter bound is assumed. |

## Examples, figures and unnumbered arguments

| Item | Pages | Status | Formalization or outstanding obligation |
| --- | --- | --- | --- |
| Why representative consumer aggregation differs from firm aggregation | 306–310 | Partial | Complete firm aggregation is proved; the distinct consumer aggregation criteria below remain open. |
| Distribution independence and common affine income slopes | 312–313 | Open | Prove local affine Engel curves and a common slope from differentiability and invariance to income transfers, with `p · b(p) = 1`; prove the converse and the quasilinear local example. |
| Literal fixed-share counterexample | 313 | Proved | `FixedShareExample`: prices `(1,2)` and `(2,1)`, each income 20; choices `(7,6.5)`, `(7,6)`, `(6,7)`, `(6.5,7)`. Totals `(13,13.5)` and `(13.5,13)` cost 40 at their own price and 39.5 at the other. Explicit continuous concave locally nonsatiated utilities rationalize individual observations; no locally nonsatiated aggregate utility rationalizes both totals. |
| Indirect-utility comparative-statics paragraph | 315 | Corrected in part; other claims open | The rendered page confirms the price-antitonicity claim at endowment income. `EndowmentPriceCounterexample` disproves it with continuous locally insatiable utility `u(x)=x₁`, fixed endowment `(0,1)`, and prices `(1,1) ≤ (1,2)`: values rise from 1 to 2. The paragraph's other comparative-statics claims remain unformalized. See `corrections.md`. |
| Individual excess-demand revealed preference | 317 | Proved | `excessDemand_no_mutual_strict_affordability`: two optimizing net trades cannot both be strictly affordable at the other observation's prices. Derived from utility maximization and local insatiability, with no uniqueness assumption. |
| Figure 13.1 | 318 | Partial | `HomotheticCounterexample` supplies continuous locally nonsatiated homothetic preferences with opposite endpoint demands. The figure's specific indifference/production-set geometry and its netput interpretation remain open. |
| 100-consumer/101-point example | 318–319 | Proved | `twoPoint_minkowski_eq_range` proves the exact integer-grid equality, `example_100_consumers_101_points` proves the count 101, and `example_100_consumers_perCapita` proves the literal hundredth-step grid. `example_100_consumers_perCapita_not_convex` proves it remains nonconvex. Distinct endpoint bundles are the only nondegeneracy assumption. The copied two-point approximation bounds remain available separately. |
| General replication convexification | 319–324 | Proved with corrected radius convention | Full finite-dimensional Shapley–Folkman, scalar largest-radii bound, exact scaling and heterogeneous sequence bounds. Copied bounded-identical-set Hausdorff convergence is separately available and is not substituted for the scalar inner-radius theorem. |
| Aumann aggregation and measurable selections | 324–326 | Open | Define the integral of a measurable set-valued map through integrable selections, state precise nonatomicity/measurability/integrable-bound hypotheses, and prove convexity. A finite population approximation does not complete this result. |

## Problems

| Problem | Pages | Status | Formalization or outstanding obligation |
| --- | --- | --- | --- |
| 13.1 | 326 | Proved | `HomotheticCounterexample.exercise_13_1`: two consumers have the same continuous locally nonsatiated degree-one homogeneous utility `max x₁ x₂`, prices `(1,1)` and individual income 1. Endpoint choices are individually optimal, but their total `(1,1)` is not optimal at total income 2. Homotheticity is proved in the existing preference vocabulary. |
| 13.2(a) | 326–327 | Open | Derive the aggregate integrability conditions from common affine income slopes, preserving the local hypotheses. |
| 13.2(b) | 327 | Open | Derive the Gorman indirect-utility form using Roy's identity and the precise regularity/normalization conditions. |
| 13.3 | 327 | Proved | `firstUtility_rationalizes`, `secondUtility_rationalizes`, their continuity, concavity and local-nonsatiation proofs provide explicit utility witnesses for the literal p. 313 observations. |
| 13.4(a–e) | 327–328 | Open | Complete all steps of the prescribed proof of Proposition 13.3: scaling of unit-income demand, weighted-product income allocation and feasible allocation comparisons, including zero-share endpoints. |
| 13.5 | 328 | Proved | `ExcessDemand` and `ExcessDemandFunction` transfer nonemptiness, attained value, convexity/uniqueness, joint sequential closed graph/local compact bounds, homogeneity and Walras' law. The translated optimizer attains the same `EndowmentValue`, whose continuity and homogeneity are proved in 13.4. The aggregate conclusions are the four 13.6 wrappers. |
| 13.6 | 328 | Corrected and proved | `DebreuDecomposition`: explicit Euclidean normalization, compactness, constant positive coefficients, continuous prescribed components, summation and Walras identities, and strict revealed preference for distinct normalized prices. A diagonal counterexample proves that part (c) needs this qualification. The signs of own/other components are proved with the necessary nonzero-other-coordinate condition. This does not complete Theorem 13.8. |
| 13.7 | 328 | Open | Compute the exact inner radius of `{1,2,3,4}` in one dimension and of its two-dimensional Cartesian square in the Euclidean metric; prove both upper and lower bounds. |

## Reuse and consistency

The independent package contains attributed copies from the repository at commit `1d3b13b`,
plus Chapter 3's `HomotheticDemand` at `1ebcd70`. The latter retains its original
preference-scaling definitions and the zero-income endpoint proof.
The full-copy mapping is supplied to the root coordinator for integration into
`consistency/copies.json`. All copied source bodies match after the declared import and
namespace substitutions and layout changes. Chapter 17's `ShapleyFolkman` has no dependence
on its imported equilibrium definitions; that import is replaced by Mathlib tactics.

Production definitions are the same MWG foundations used in Chapter 9's checkpoint.
Demand and preference foundations are the same earlier Kreps/MWG definitions. A name match
alone is insufficient: future results must provide domain, optimizer, norm and endowment
bridges explicitly. The root coordinator owns the joint consistency audit.
