# Candidates for upstreaming to Mathlib

This inventory follows the evidence-based practice in the inspected
[LeanEconomics UPSTREAM.md](https://github.com/LeanEconomics/LeanEconomics/blob/8295256bbd64ab488c8cb436d68e7064db560dfc/UPSTREAM.md).
It records possible reusable contributions, not novelty, acceptance or submission claims.
Searches below were made on 21 October 2026 against the project's pinned Mathlib revision
`5ed2965256430c3649e86755f9576b54eca72435` (`v4.34.0`). Repeat the search before preparing
an upstream change, since names and coverage can change.

## Candidate: compact convex hulls in finite dimension

Local result:
[proposition_A3_6](Volume1/02_PreferenceProperties/PreferenceProperties/AppendixConvexHullCompact.lean).

For a finite-dimensional real normed vector space and an arbitrary compact set `S`,
the theorem proves `IsCompact (convexHull ℝ S)`. It includes empty sets.
The proof uses Carathéodory to bound the number of points in a mixture, then takes a
finite union of continuous images of compact sets of weights and point tuples.

The local Mathlib search inspected `Analysis/Convex/Caratheodory.lean`,
`Analysis/Convex/Combination.lean`, `Analysis/Convex/Topology.lean`,
`Analysis/Convex/TotallyBounded.lean`, and `Analysis/Convex/KreinMilman.lean`, and searched
the whole library for compactness/convex-hull combinations. Related existing results are:

- `Set.Finite.isCompact_convexHull`: compact hull of a **finite** set;
- `totallyBounded_convexHull`: preservation of total boundedness, which by itself does
  not establish closedness of the convex hull;
- `closure_convexHull_extremePoints`: the closed-hull form of Krein–Milman;
- Carathéodory's finite affine-independent representation and cardinality bounds.

No direct theorem for the compact hull of an arbitrary compact set was found in that
search. This is a candidate for review, not a guarantee that no equivalent theorem exists.
Before an upstream proposal:

1. Recheck current Mathlib and ask whether an existing result already supplies the API.
2. Move the theorem out of the Kreps namespace, give it a Mathlib-style name, and use
   only mathematical imports. Replace the chapter-numbered Carathéodory wrapper with
   its underlying Mathlib proof.
3. Review whether the fixed-length mixture helpers should reuse the `StdSimplex` API
   or remain private implementation details, and determine suitable generality.
4. Check empty sets, dimension zero, and the necessity of the finite-dimensional
   assumption. Build and audit the proposed standalone module with the target version.

## Useful local APIs, not established gaps

`concaveOn_finite_sum`, `convexOn_finite_sum`, and the weighted affine-composition
interfaces in `AppendixConvexFunctions.lean` package short inductions and existing
`ConcaveOn.add`, `ConvexOn.add`, `smul` and `comp_affineMap` lemmas. Their convenience
does not establish a substantive Mathlib gap. If proposed, discuss naming and whether
the composition belongs in the existing API first.

The polygonal interpolation in `PolygonalCurve.lean` is more general than its economics
application, but it has not received a comprehensive duplication search. It remains a
local helper, not a listed upstream theorem.

## Additional reusable constructions under review

The additive-existence proof also separates several purely mathematical APIs:

- [Interval chart continuation](Volume1/02_PreferenceProperties/PreferenceProperties/AffineIntervalContinuation.lean)
  globalizes a positive affine atlas on a real interval, with a specified seed chart.
  The translation specialization preserves slope one on every chart.
- [Endpoint extension](Volume1/02_PreferenceProperties/PreferenceProperties/MonotoneEndpointExtension.lean)
  extends a continuous monotone real function from a dense domain whose only missing
  points are extreme elements. Finite one-sided bounds suffice at attained ends;
  strict monotonicity is preserved on densely ordered domains.
- [Dense comparison transport](Volume1/02_PreferenceProperties/PreferenceProperties/DenseProductRepresentation.lean)
  shows that continuous strictly increasing utilities on products of densely ordered
  blocks have identical comparisons everywhere when they agree on a dense subset.
- [Local comparison transport](Volume1/02_PreferenceProperties/PreferenceProperties/LocalToGlobalOrder.lean)
  turns local agreement along monotone paths into global order agreement.

The endpoint search inspected `Topology/DenseEmbedding.lean`,
`Topology/Order/MonotoneConvergence.lean`, `Topology/Order/MonotoneContinuity.lean`,
`Order/Monotone/Extension.lean`, and order-topology closure results. The local proofs
reuse `Dense.extend`, `Dense.continuous_extend`, `tendsto_atBot_ciInf`, and
`tendsto_atTop_ciSup`. Mathlib's bounded monotone extension theorem does not by itself
supply the required continuous extension on possibly unbounded intervals. The path
proof reuses `exists_monotone_Icc_subset_open_cover_unitInterval`.

These are reusable local results, not established Mathlib omissions. Before proposing
any of them, perform a broader duplication search, remove the economics namespace,
review minimal imports and hypotheses, and discuss whether the combined interfaces
are useful beyond this application. No upstream submission has been made.

## Already available in Mathlib

The appendix wrappers for closure of convex sets, closed convex hulls, finite convex
combinations, contour convexity, hypographs, and interior continuity of finite-dimensional
convex/concave functions reuse existing Mathlib theorems. The wrappers improve the book's
source map; they are not candidates merely because the Kreps-numbered names are new.

## Economics-specific material

Preference rationality, revealed choice, ordinal representations, weak and strong
separability, quasi-linear preferences and the recursive utility algorithm are currently
expressed in chapter structures. They belong in the economics formalization. A future
shared economics library may reuse them after comparing definitions and hypotheses;
they are not ready-made Mathlib additions.

## Candidates from Chapters 3–4

The Chapter 3 maximum theorem separates sequential graph closure, feasible recovery,
local compact bounds, nonempty maxima and continuous supremum values. Its auxiliary
correspondence version follows Kreps A4.7. Search at Mathlib revision
`5ed2965256430c3649e86755f9576b54eca72435` found useful sequential bridges in
`Topology/Semicontinuity/Hemicontinuity.lean`, compact subsequences in
`Topology/Sequences.lean`, and `Filter.tendsto_of_subseq_tendsto`. These are used
rather than re-proved. A broader search and a review of filter-based formulations
are required before proposing an upstream interface.

`ConcaveSupport` specializes the scalar concave slope inequality along an affine
segment to obtain a Fréchet derivative support inequality within a convex domain,
including boundary points. Existing `Analysis/Convex/Deriv.lean` slope results and
`Analysis/Calculus/LocalExtr/Basic.lean` tangent-cone necessity supply the main
analysis. Any upstream proposal should first check duplication and harmonize the
interface with existing convex analysis. No upstream submission has been made.

### ODE parameter differentiability and uniform Taylor remainders

On 17 December 2026 we searched the pinned Mathlib `5ed2965256430c3649e86755f9576b54eca72435`
and the then-current Mathlib master, including `Analysis/ODE`, calculus Taylor and mean-value
results, and open pull requests. The local
[ODEParameter](MicroeconomicTheory/03_ClassicalDemand/MWGClassicalDemand/ODEParameter.lean)
module generalizes the Frobenius argument to arbitrary proper normed state spaces and closed
intervals, while retaining a caller-supplied solution of the variational equation. No directly
applicable parameter-differentiability theorem or compact-convex uniform first-order Taylor
remainder was found. Open PRs #34288 (autonomous local smooth flow) and #44681 (linearization at
a fixed point of an autonomous flow) have different hypotheses and conclusions and are unmerged.
These are candidates for API review, not novelty or acceptance claims. Before an upstream
proposal, recheck the PRs and current library, review whether `ProperSpace` can be weakened,
compare the endpoint formulation with `IsIntegralCurveOn`, and build a standalone module with
Mathlib-style names. No upstream submission has been made.

## Candidates from Chapters 5–6

The mixture-space theorem and its economic preference axioms belong to this project.
The underlying construction of a convex-space structure on probability measures and
the weak approximation by finite lotteries may be useful independently. At Mathlib
revision `5ed2965256430c3649e86755f9576b54eca72435`, the implementation uses
`StdSimplex`, `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, continuous
Dirac embedding, strong measurability of the identity, and dominated convergence.
See [measure mixtures](Volume1/05_ChoiceUnderUncertainty/ChoiceUnderUncertainty/MeasureMixtures.lean)
and [weak approximation](Volume1/05_ChoiceUnderUncertainty/ChoiceUnderUncertainty/WeakApproximation.lean).

Chapter 6 derives a finite supermartingale coupling from increasing concave order.
The proof uses compactness of a finite simplex, Mathlib's strict separation theorem, and a
finite minimum of affine functions already used in Chapter 4. A reuse review should
compare the probability and convex-order APIs and the existing Hahn–Banach interfaces
before proposing any generalization. See the [separation theorem](Volume1/06_UtilityForMoney/UtilityForMoney/CouplingSeparation.lean)
and [coupling construction](Volume1/06_UtilityForMoney/UtilityForMoney/SupermartingaleCoupling.lean).

## Candidates from the continuing Kreps chapters

Chapter 12 proves that a real correspondence ordered across distinct arguments has
at most countably many nontrivial fibers, without continuity or single-valuedness
assumptions. The proof reduces the exceptional arguments to disjoint nonempty open
intervals and uses Mathlib's second-countability theorem. See
[CountableExceptions](Volume1/12_ProducerConsumerSurplus/ProducerConsumerSurplus/CountableExceptions.lean).
A possible upstream API should be checked against the existing monotone-function and
ordered-correspondence results before proposing a generalization.

Chapter 10 proves that comprehensive convexification preserves closed sets in the
nonnegative orthant and preserves closed graphs for parameterized families. Its proof
uses fixed-size Carathéodory representations and compact weighted coordinates, retaining
nonnegative residuals from weights tending to zero. The explicit counterexamples separate
the roles of upward comprehensiveness and a nonnegative domain. See
[ClosedHull](Volume1/10_ExpenditureMinimization/ExpenditureMinimization/ClosedHull.lean). Its cost-envelope and
separation support reuse the existing MWG formalization; those proofs are attributed
prerequisites, not new upstream candidates. No submission has been made.

Chapter 11 derives a constrained value derivative at a degenerate feasible set:
at zero income, budget-feasible selections are bounded by the parameter displacement,
so the primitive utility remainder stays little-o along optimizing selections. The
value derivative is the optimized linearized utility. See
[ZeroIncomeEnvelope](Volume1/11_ClassicDemandTheory/ClassicDemandTheory/ZeroIncomeEnvelope.lean).
The proof uses the pinned Mathlib's asymptotic composition and constrained derivative
APIs. A reusable result should first separate the budget-specific bound from a general
moving-set envelope theorem and compare existing optimization envelope interfaces.

Chapter 7 extends the project's one-sided extended-expectation convergence to
almost-sure limits in
[AlmostSureConvergence](Volume1/07_DynamicChoice/DynamicChoice/AlmostSureConvergence.lean).
The pinned Mathlib already provides almost-sure monotone convergence for nonnegative
integrals; the addition transports it through signed extended utility and explicit
one-sided bounds. An upstream review should assess whether a general extended-integral
interface would subsume these wrappers. The economic transience counterexample and
the Hessian proofs copied from the MWG formalization are not novelty claims.

Chapter 13 derives a common affine form for differentiable component functions from
invariance of their finite sum under redistribution of the arguments. See
[AffineEngelCurves](Volume1/13_Aggregation/Aggregation/AffineEngelCurves.lean).
The proof uses the pinned Mathlib's derivative chain rules and
`IsOpen.is_const_of_deriv_eq_zero`; a search found no result named for Pexider or
distribution independence. A broader functional-equation search and review of
weaker regularity assumptions are needed before any upstream proposal. The weighted
income-product proof uses Mathlib's existing AM–GM inequality and equality criterion;
those results are reused, not claimed as new. No upstream submission has been made.

Chapter 16 proves that a nonzero real multivariate polynomial has a null zero set
under a finite product of sigma-finite laws with null singletons. See
[PolynomialNull](Volume1/16_TimeAndUncertainty/TimeAndUncertainty/PolynomialNull.lean)
and [GenericMatrixRank](Volume1/16_TimeAndUncertainty/TimeAndUncertainty/GenericMatrixRank.lean).
The pinned Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435` was searched
for polynomial zero-set, measure and analytic-function results. The proof uses
`Polynomial.finite_setOfPred_isRoot`, `MvPolynomial.finSuccEquiv`,
`MvPolynomial.continuous_eval`, product-measure Fubini and measure-preserving
finite-product reindexing. No existing multivariate polynomial null-set theorem
was located in that search. The block-minor application provides an explicit
identity-matrix evaluation and simultaneous almost-sure full rank. An upstream
review should check broader existing zero-set APIs and the appropriate generality
and namespace; this is a reuse candidate, not a novelty claim or submission.

Chapter 7 packages binary controlled transitions and Bellman verification in
[BinaryControl](Volume1/07_DynamicChoice/DynamicChoice/BinaryControl.lean) and
[BinaryControlPaths](Volume1/07_DynamicChoice/DynamicChoice/BinaryControlPaths.lean).
The pinned Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435` was searched
for Bellman-named declarations; none were found. The path construction reuses
`Kernel.traj`, its finite marginal and composition theorems, and `lintegral_tsum`.
The additions provide a reusable bridge from elementary branching expectations
to actual infinite-path reward integrals and prove bounded-candidate verification
for arbitrary history dependence. A broader Markov-reward API review, general
transition kernels and an appropriate namespace should precede any upstream
proposal. This is a reuse candidate, not a novelty claim or submission.
