# Source qualifications and corrections

This inventory is provisional while Chapter 9 remains in progress.

- On p. 227, the second branch of the displayed cost formula says `r > 1`.
  The input requirement formula and surrounding text require `y > 1`.
  The page image confirms the typo. `JumpingInputCosts` now formalizes the
  corrected literal formula, closed graph, nesting and discontinuity.
- Visual review of p. 198 corrects an earlier inventory error: decreasing
  returns allow `0 ≤ α < 1` and constant returns allow `α ≥ 0`.
  `DecreasingReturns` now preserves the printed zero endpoint, and the bridges
  `decreasingReturns_iff` and `constantReturns_iff_book` connect the book's
  conventions to the attributed MWG definitions. `PositiveDecreasingReturns`
  and `PositiveConstantReturns` are explicitly auxiliary strict-scale notions.
  Increasing returns can equivalently use `α > 1` or `α ≥ 1`, because scale
  one changes nothing; `increasingReturns_iff` proves this equivalence.
- Proposition 9.23e is stated for the ambient output domain with empty input
  sets at infeasible outputs, an alternative explicitly permitted on p. 224.
  A closed graph relative only to a nonclosed feasible-output domain need not
  be closed in the ambient space; the domain convention is therefore explicit.
- Proposition 9.26 is proved more generally on any feasible parameter domain.
  Positive input prices and nonnegative inputs bound sequences with bounded
  cost. Together with the stated sequential continuity assumptions, these
  bounds prove the conclusions without nesting or the restriction to `Y°`.
  Taking the parameter space to be the book's `Y°` gives its stated domain.
- Propositions 9.21–9.22 require a careful local finiteness/attainment formulation.
  The text on p. 220 explicitly assumes solutions near the reference price in
  its proof. `proposition_9_21`, `proposition_9_22` and `proposition_9_22_iff`
  now prove the exact local-finiteness versions for arbitrary closed technologies.
  Attainment, local boundedness and continuity are derived; convexity and global
  recession are not assumed. This proviso matters because the real-valued
  `sSup` alone does not distinguish an unbounded objective from a finite one.
- The p. 212 text layer reads homogeneity degree 2. The page image correctly
  prints degree 1. This is an OCR error, and `proposition_9_14` uses degree 1.
- The nonattainment discussion on p. 201 lists a nonclosed feasible set and
  infinite profit as possible mechanisms. These are not exhaustive: the closed set
  `z₀ ≥ 0`, `z₀(z₀ + z₁) ≤ −1` has profit supremum zero at prices `(1, 1)`
  without any maximizing plan. `ClosedUnattainedTechnology` proves this explicitly.
  This does not contradict Proposition 9.7, which additionally requires recession.
- Problem 9.10(c)'s square-root example permits all outputs below `sqrt |z₀|`,
  including arbitrarily negative outputs. It is not the squared-output constraint.
  Its exact finite domain is `{p | p₀ > 0 and p₁ ≥ 0} ∪ {0}`; along `(t², t)`
  with positive `t` profit is `1/4`, while profit at zero is zero. Thus even
  continuity relative to the finite domain can fail at its boundary. Extended
  lower semicontinuity and continuity at infinite-profit prices still hold.
- The upper-identified-set recession failure on p. 210 requires at least two goods
  (and a nonempty identified set). `productionUpperSet_not_recession` proves this
  for arbitrary finite strictly positive-price observations by constructing a ray
  with one positive coordinate. In one dimension the observation `(p,z)=(1,0)`
  yields the negative half-line, which satisfies recession; the exception is proved.

## The supporting-price qualification on p. 221

An efficient straight segment need not be supported at a strictly positive price.
`BoundarySegmentTechnology` is the set of triples satisfying
`z₀ ≤ 1`, `z₁ ≤ 1`, and `z₂ ≤ -max(0, z₀ + z₁)²`.
It is closed, convex, free-disposal and satisfies the recession condition.
Every `(t, -t, 0)` with `-1 ≤ t ≤ 1` is feasible and strongly Pareto efficient.
Yet for `-1/2 ≤ t ≤ 1/2` none maximizes profit at any strictly positive price:
raising the first coordinate by a small ε and reducing the third by ε² improves
profit. The nonnegative price `(0, 0, 1)` does support the segment.

Thus the prose can yield boundary-price support without the strictly positive
support needed to invoke the open-price differentiability discussion. The formal
counterexample also fails the exact `ImprovedCombination` condition of 9.5.
Other segments of this same technology can have positive-price multiple optima.
The corrected implication starts with a supporting price at a segment midpoint;
it proves both endpoints optimal and every convex combination a subgradient,
even when that combination is not feasible. Nondifferentiability follows at
prices where the real profit function is locally finite.

## Problem 9.15: fibers and the production-function domain

The literal nonnegative-output supremum defines a finite nonnegative production
function only for nonempty bounded output fibers. Closedness then supplies
attainment, and output disposal supplies the whole recovered fiber. These
requirements are explicit rather than hidden in a real-valued supremum default.
The output-first hypograph includes negative output for free disposal; the
supremum formula itself includes only nonnegative outputs, exactly as printed.
All function properties are restricted to nonnegative input quantities.
The differentiable specialization uses an ambient differentiable extension at
the input optimum; the geometric and optimization equivalences need no such
extension regularity.
