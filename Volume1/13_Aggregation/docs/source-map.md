# Chapter 13 source map

Source: Kreps, *Microeconomic Foundations I*, Chapter 13, pp. 306–328. Printed page numbers
are used throughout. The source PDF is excluded from version control. The formulas on
pp. 308, 313–315, 320 and 327–328 were checked against rendered page images as well as extracted text.

**This is a checkpoint.** “Proved” applies only to the stated entry, not to the chapter.
Copied supporting theorems are reusable infrastructure, not substitutes for source wrappers.

## Numbered results

| Item | Pages | Status | Formalization or outstanding obligation |
| --- | --- | --- | --- |
| Proposition 13.1 | 308–309 | Proved | `proposition_13_1_a`, `proposition_13_1_b`, `proposition_13_1_attainment`. Nonempty arbitrary firm sets, all prices, extended-real profits including `+∞`; no convexity or maximizer assumption. |
| Proposition 13.2, Antonelli | 311 | Proved | `proposition_13_2`: equality of full Minkowski aggregate demand and demand at total income, from continuous utility representing convex homothetic preferences. All nonnegative incomes, zero total income and an empty finite population are included; uniqueness is not assumed. |
| Proposition 13.3, Eisenberg/Chipman–Moore | 314 | Proved | `RepresentativeAggregation`: the literal allocation set and weighted-product objective define `representativeUtility`; compactness and continuity prove its maximum is attained. `proposition_13_3` derives aggregate Marshallian demand from primitive continuous nonnegative nontrivial degree-one utilities. `proposition_13_3_preferences` uses the book's original preference and representation hypotheses. Every nonnegative income/share and all optimizing individual bundles are included. The representative preferences are proved homothetic. |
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
| Why representative consumer aggregation differs from firm aggregation | 306–310 | Proved for the numbered aggregation criteria | Complete firm aggregation, Antonelli correspondence aggregation and Eisenberg fixed-share aggregation are proved; the distribution-independent affine-income criterion is proved locally below, and its integrability-preservation argument is proved in Problem 13.2. |
| Distribution independence and common affine income slopes | 312–313 | Proved; quasilinear qualification below | `AffineEngelCurves`: full distribution independence on a product of open convex income ranges implies the pairwise transfer identity, equal income derivatives, and affine Engel curves with a common slope for at least two consumers. The vector form and converse are proved. Walras' law gives `p · b = 1` and `p · aᵢ = 0`; a zero-income limit eliminates the intercept when affinity holds for all positive incomes. The quasilinear example is settled below; Problem 13.2 is proved separately below. |
| Quasilinear high-income example | 313 | Corrected and proved | `QuasilinearThreshold` uses strictly concave `v(t)=t+1−exp(−t)` and prices `(1,2)`: unique demand is `(income,0)` at every income, despite relative prices bounded by two. Thus no finite threshold follows from the printed assumptions. `QuasilinearBundles` derives the corrected result for arbitrary nonseparable strictly concave nonmoney utility when its surplus maximum is attained: unique residual-numeraire demand above its cost, the exact common affine slope, and distribution independence of actual aggregate demands. The bundle construction retains attributed Chapter 3 definitions and proofs. |
| Literal fixed-share counterexample | 313 | Proved | `FixedShareExample`: prices `(1,2)` and `(2,1)`, each income 20; choices `(7,6.5)`, `(7,6)`, `(6,7)`, `(6.5,7)`. Totals `(13,13.5)` and `(13.5,13)` cost 40 at their own price and 39.5 at the other. Explicit continuous concave locally nonsatiated utilities rationalize individual observations; no locally nonsatiated aggregate utility rationalizes both totals. |
| Indirect-utility comparative-statics paragraph | 315 | Corrected and proved | `EndowmentComparativeStatics` proves quasiconvexity in prices at fixed endowment, monotonicity in the endowment, and strict monotonicity under local insatiability. Every mixed-price affordable bundle is affordable at one original price, while larger endowments expand the budget. The rendered page's price-antitonicity claim is disproved by `EndowmentPriceCounterexample`: continuous locally insatiable `u(x)=x₁`, fixed endowment `(0,1)`, and prices `(1,1) ≤ (1,2)` give values 1 and 2. All explicit claims in this paragraph are now settled. |
| Individual excess-demand revealed preference | 317 | Proved | `excessDemand_no_mutual_strict_affordability`: two optimizing net trades cannot both be strictly affordable at the other observation's prices. Derived from utility maximization and local insatiability, with no uniqueness assumption. |
| Figure 13.1 | 318–319 | Proved | `FigureGeometry` realizes both qualitative panels with explicit formulas, exact two interior consumer optima and two second-quadrant netput optima at unit prices, nonconvex preferences/technology, continuous monotone locally nonsatiated utility, a closed free-disposal technology without free output, actual excess demand, common tangencies and 100-agent aggregation of the derived optimizer sets. |
| 100-consumer/101-point example | 318–319 | Proved | `twoPoint_minkowski_eq_range` proves the exact integer-grid equality, `example_100_consumers_101_points` proves the count 101, and `example_100_consumers_perCapita` proves the literal hundredth-step grid. `example_100_consumers_perCapita_not_convex` proves it remains nonconvex. Distinct endpoint bundles are the only nondegeneracy assumption. The copied two-point approximation bounds remain available separately. |
| General replication convexification | 319–324 | Proved with corrected radius convention | Full finite-dimensional Shapley–Folkman, scalar largest-radii bound, exact scaling and heterogeneous sequence bounds. Copied bounded-identical-set Hausdorff convergence is separately available and is not substituted for the scalar inner-radius theorem. |
| Aumann aggregation and measurable selections | 324–326 | Open | Define the integral of a measurable set-valued map through integrable selections, state precise nonatomicity/measurability/integrable-bound hypotheses, and prove convexity. A finite population approximation does not complete this result. |

## Problems

| Problem | Pages | Status | Formalization or outstanding obligation |
| --- | --- | --- | --- |
| 13.1 | 326 | Proved | `HomotheticCounterexample.exercise_13_1`: two consumers have the same continuous locally nonsatiated degree-one homogeneous utility `max x₁ x₂`, prices `(1,1)` and individual income 1. Endpoint choices are individually optimal, but their total `(1,1)` is not optimal at total income 2. Homotheticity is proved in the existing preference vocabulary. |
| 13.2(a) | 326–327 | Proved | `AggregateIntegrability`: actual aggregate derivatives and the Slutsky sum identity under local common affinity imply symmetry and negative semidefiniteness. Nonnegativity, Walras law, homogeneity at compared points and continuous differentiability are preserved. `problem_13_2a_local` keeps the local mapped domains; the global positive-income corollary is separate. The common-affine identity connects fixed-share evaluation to all income distributions in the region. This proves preservation of the Chapter 11 conditions, not the general utility-construction theorem. |
| 13.2(b) | 327 | Proved | `GormanIndirectUtility.problem_13_2b`: actual indirect values locally of the printed Gorman form, with differentiable coefficients, yield singleton demand correspondences with consumer-specific intercepts and a common slope. Roy identity is derived from local optimality; continuity and local nonsatiation imply a strictly positive common income coefficient. No strict-convexity, smooth-demand, nonzero-denominator or demand-formula assumption is added. |
| 13.3 | 327 | Proved | `firstUtility_rationalizes`, `secondUtility_rationalizes`, their continuity, concavity and local-nonsatiation proofs provide explicit utility witnesses for the literal p. 313 observations. |
| 13.4(a–e) | 327–328 | Proved | `IncomeAllocation`'s `problem_13_4a` proves unique optimal income shares by weighted AM–GM and its equality criterion, including zero shares and zero total income. `RepresentativeAggregation` supplies numbered wrappers for (b) full demand scaling and value; (c) attained allocation and expenditure-scaled product comparison; (d) both representative-value/product comparisons; and (e) equality at the representative optimum. Proposition 13.3 is derived without assuming a representative optimizer or allocation attainment. |
| 13.5 | 328 | Proved | `ExcessDemand` and `ExcessDemandFunction` transfer nonemptiness, attained value, convexity/uniqueness, joint sequential closed graph/local compact bounds, homogeneity and Walras' law. The translated optimizer attains the same `EndowmentValue`, whose continuity and homogeneity are proved in 13.4. The aggregate conclusions are the four 13.6 wrappers. |
| 13.6 | 328 | Corrected and proved | `DebreuDecomposition`: explicit Euclidean normalization, compactness, constant positive coefficients, continuous prescribed components, summation and Walras identities, and strict revealed preference for distinct normalized prices. A diagonal counterexample proves that part (c) needs this qualification. The signs of own/other components are proved with the necessary nonzero-other-coordinate condition. This does not complete Theorem 13.8. |
| 13.7 | 328 | Proved | `GridInnerRadius`: `problem_13_7_line` proves radius 1 for `{1,2,3,4}`; `problem_13_7_plane` proves radius √5/2 for its Cartesian square. The complex plane carries its Euclidean metric, identified explicitly with `EuclideanSpace ℝ (Fin 2)`. Adjacent endpoints/nearest-corner triangles give upper certificates; points near a line endpoint/above an edge midpoint rule out every smaller radius. Finite-set attainment connects the certificates to the scalar infimum. |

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

## Figure 13.1: optimizer geometry and netputs

The figure and surrounding text on pp. 318–319 were reviewed from rendered pages.
They prescribe qualitative geometry, not numerical formulas. `FigureGeometry`
uses the polynomial P(t)=t+(9-((t-1)(t-3))²)/32 and the capped frontier
G(t)=P(min(t,4)). Its derivative is positive on [0,4], with unit slopes at one
and three. This is an explicit realization of the illustrated optimization
geometry, not a claim that the drawing specifies this unique curve.

The consumer has u(x)=G(x₀)+x₁, unit prices and income four. The complete demand
set is exactly {(1,3),(3,1)}. Utility is continuous, monotone and locally
nonsatiated, but not quasiconcave. The indifference curve through both optima
is explicitly parametrized; its midpoint lies strictly above the budget line.
With endowment (2,2), the existing `ExcessDemand` correspondence is exactly
{(-1,1),(1,-1)}, with the same original utility-maximization problem.

The production set is {z | z₀≤0, z₁≤G(-z₀)}: inputs are negative, outputs positive,
and all southwest netputs are feasible. Closedness, inactivity, free disposal
and no free output are proved. At unit prices its entire supply set consists
of (-1,1+9/32) and (-3,3+9/32), each with profit 9/32. The midpoint is infeasible.
Both optimizer sets and the excess-demand set are explicitly nonconvex. The
existing replication theorems yield exactly 101 aggregate choices for one
hundred copies of either actual optimizer set and the literal consumer grid.
