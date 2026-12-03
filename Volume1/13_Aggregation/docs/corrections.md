# Domain conventions and outstanding source checks

## Inner radius: bounds versus a minimum

Definition 13.9, p. 320, calls the radius the “smallest” scalar satisfying the convex
combination condition, for arbitrary subsets. A smallest scalar need not exist.

`RadiusNonattainment.lean` proves a Euclidean counterexample: let `X` be the strict exterior
of the unit disk in the complex plane with its Euclidean norm. Its convex hull is the whole
plane. For every `r > 1` and every point `x`, choose a perpendicular vector of length `r`;
the two points `x + v` and `x - v` belong to `X`, are distance `r` from `x`, and have midpoint
`x`. Thus every `r > 1` is a certificate. No `r ≤ 1` is a certificate, because the unit
closed ball about zero contains no point of `X`. The scalar infimum is 1 and is not attained.
All of these assertions are formalized, including the perpendicular-vector construction.

The corrected definition `innerRadius X` is the infimum of nonnegative certificates in
the extended nonnegative reals. A set without a finite certificate has radius infinity.
Bounded sets have finite radius; convex sets have radius zero. Every finite radius strictly
above the infimum is a certificate. Finite sets attain the infimum, proved by the positive
gap to the next excluded point at each convexified point.

Proposition 13.10(c) and Corollary 13.11 are proved for this corrected scalar definition,
including nonattained and infinite individual radii. Their proofs pass through positive
enlargements, not an assumed certificate at the infimum. The largest-subfamily bound is
proved equal to the first `k` terms of a descending list, and exact positive scaling and
the sequence quantifiers are explicit. The original certificate theorems remain useful
supporting statements; they are no longer the sole coverage of these results.

The ambient norm is explicit. Kreps's numerical radius problems require Euclidean space;
the standard function-space supremum norm on `Fin k → ℝ` is not interchangeable with it.

## Endowment income and price monotonicity

A rendered-page check confirms that the unnumbered paragraph following Proposition 13.4,
p. 315, claims that indirect utility is nonincreasing in prices, after income has been defined
as the value of a fixed endowment. This claim is false.

`EndowmentPriceCounterexample.lean` uses continuous locally insatiable utility `u(x)=x₁`
and endowment `(0,1)`. At prices `(1,1)`, `(1,0)` is optimal and value is 1. Raising only
the second price to obtain `(1,2)` makes `(2,0)` optimal and value 2. The endowment
becomes more valuable; both optimizer statements, exact values, price ordering and the
failure of antitonicity are proved. The fixed-money-income price-monotonicity result
from Chapter 3 remains unaffected. The paragraph's remaining explicit claims are proved separately in
`EndowmentComparativeStatics`: quasiconvexity in prices, weak monotonicity in endowment,
and strict endowment monotonicity under local insatiability.

## Extended-real profit

Proposition 13.1 is stated using nonempty production sets and extended-real suprema, so
unbounded profits are included and each individual profit is greater than negative infinity.
There is no covert finiteness, convexity or attainment restriction. The supply identity
also holds for empty production sets; the attainment equivalence treats zero firms correctly.

## Problem 13.6(c): distinct prices

The rendered p. 328 states a weak cross-affordability premise and a strict reverse
conclusion without requiring different prices. At identical prices, the Walras identity
in part (b) makes the premise true and the conclusion false. The formal theorem
`problem_13_6c_needs_distinct_prices` records this contradiction. The corrected
`problem_13_6c` proves the strict conclusion for distinct Euclidean-normalized prices.

The price region uses coordinates **at least** epsilon, as printed, and Euclidean
unit norm. Compactness supplies a constant positive shift; no coefficient selection
or rationalization is assumed. The own coordinate is strictly positive only when
another price coordinate is nonzero (in particular, with positive prices and at least
two goods). In one dimension the component is zero. The assembled `problem_13_6`
includes the decomposition, continuity, Walras identities and corrected two-price
property. Theorem 13.8's full preference realization remains open.

## Quasilinear income thresholds on p. 313

The rendered page claims that strict concavity of the nonmoney utility and uniformly
bounded relative prices ensure an income level above which nonmoney demand is fixed.
This needs an additional hypothesis. `QuasilinearThreshold` proves the counterexample
`v(t)=t+1−exp(−t)`, quasilinear utility `v(x₁)+x₂`, prices `(1,2)`. The nonlinear
component is strictly concave and increasing; total utility is continuous and locally
insatiable. All price ratios are at most two, yet unique demand is `(income,0)` for
every nonnegative income. No finite high-income threshold exists.

This agrees with Chapter 3's existing treatment of Problem 3.9: finite nonmoney
targets need not exist when limiting marginal utilities stay positive. The general
corrected result in `QuasilinearBundles` requires attainment of the income-independent
nonmoney surplus maximum. Strict concavity then proves uniqueness. At and above
the target's purchase cost, the full demand set is the residual-numeraire formula.
Its slope is zero on all nonmoney goods and reciprocal numeraire price on the last
good, giving the source's aggregate distribution independence. The theorem permits
arbitrary nonseparable nonmoney utility; separability is not added as a restriction.
