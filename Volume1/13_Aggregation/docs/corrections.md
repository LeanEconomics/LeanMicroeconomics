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

The unnumbered paragraph following Proposition 13.4, p. 315, includes a price-monotonicity
claim for indirect utility after introducing income as the value of endowments. Fixed-money
income monotonicity does not automatically transfer to this setting. This requires a direct
page-image review and either a faithful theorem with the proper fixed arguments or an explicit
counterexample. The checkpoint makes no price-monotonicity claim for endowment income.

## Extended-real profit

Proposition 13.1 is stated using nonempty production sets and extended-real suprema, so
unbounded profits are included and each individual profit is greater than negative infinity.
There is no covert finiteness, convexity or attainment restriction. The supply identity
also holds for empty production sets; the attainment equivalence treats zero firms correctly.
