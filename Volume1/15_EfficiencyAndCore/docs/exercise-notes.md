# Chapter 15 exercise interpretations

## Problem 15.11: exact formulas and boundary coverage

Write `L(A,B) = max(0, min(4, (5A−B)/(A+B)))`. For `A,B ≥ 0` with `A+B > 0`,
Alice receives `(L(A+B/2,B), L(A,B))` and Bob receives its complement in `(4,4)`.
`problem_15_11a` proves that these are exactly all efficient allocations. The clipping
includes every boundary allocation and both zero-weight endpoints. Scalarization and
unique weighted-logarithmic maximization are derived, not premises of the characterization.

All ordinary equilibria have prices `c(1,1)`, `c > 0`, and allocation `((2,2),(2,2))`.
The external term is constant under Bob's own-consumption deviations. Positive prices,
exhausted budgets, exact clearing and equal relative prices are derived before the
unique bundle optimization. This allocation is proved inefficient using the full frontier.

For the Lindahl construction, put

- `α = (5 + √109)/12`, the positive solution of `12α²−10α−7 = 0`;
- `a = (10α+3)/(2α+3)` and `b = (5α−1)/(α+1)`;
- ordinary prices `p = (1, 2(α+1)/(2α+3))`;
- Alice-to-Bob transfer prices `r_AB = (−1/(2α+1),0)`, with all other transfers zero.

The allocation is `((a,b),(4−a,4−b))`. `problem_15_11c_lindahl` proves feasibility,
budgets and each consumer's global optimization over the entire individually admissible
plan domain. `problem_15_11c_efficient` proves its efficiency via the planner frontier.
No decimal approximation is used in these proofs.

The witness, efficiency and the parenthetical uniqueness assertion are all proved.
`problem_15_11c_unique` starts with unrestricted real ordinary prices and arbitrary bilateral
transfers. Both consumers' full-plan optimization derives the relevant price signs and KKT
conditions. These exclude all boundary allocations and reduce Alice's first consumption
coordinate to `35a²−74a−73 = 0`, which has a unique positive root. The first ordinary price
is derived to be positive before normalization. The resulting allocation and relevant
transfers equal the displayed witness up to a common positive price scale. Diagonal
self-transfers remain irrelevant because the printed budgets exclude them. This is the
appropriate meaning of uniqueness, not a substantive source correction.

## Problem 15.12: the front-cover picture

The author's [public Chapter 15 student guide](https://pup-assets.s3.amazonaws.com/public/resources/9780691155838/microeconomic-foundations-1-chap15guide.pdf),
pp. SG15.8–9, identifies the cover as an Edgeworth-box diagram alongside its translated
improving-net-trade picture. Alice's improving bundles are translated by her endowment;
Bob's are also rotated to use common commodity axes. Their convex hull and its supporting
line illustrate the core-convergence separation argument. At a nonwasteful allocation the
two net trades are opposites, so their midpoint is zero. A supporting line through zero in
net-trade coordinates corresponds to a budget line through the original endowment.

`cover_opposite_trades`, `cover_zero_midpoint` and `cover_budget_translation` prove those
identities. `CoreSeparation` supplies the chapter's substantive convex-hull separation
argument. The guide's prose and cover artwork are not redistributed. The source PDF's
first scanned page is a half-title, so the cover identification uses the author's guide.

## Diagram and continuum scope

Figure 14.2(b), reused on pp. 367 and 370, supplies no literal numerical utility formula.
`twoConsumer_core_iff` formalizes its content: the two-person core is the efficient set
satisfying both endowment utility bounds, under nondecreasing preferences. An explicit
nonequilibrium core point is supplied separately.

The continuum discussion on pp. 379–380 is an informal externally referenced extension.
It omits the technical nonatomic hypotheses and provides no self-contained theorem
statement. A full formalization of Aumann's theorem would be additional source work;
this chapter does not silently substitute a finite economy for that result.
