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
