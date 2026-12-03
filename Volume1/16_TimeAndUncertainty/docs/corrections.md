# Source review and conventions

No textbook correction is claimed by this checkpoint. The source was reviewed through
printed pp. 386–436, with image checks for Definitions 16.6–16.7, Proposition 16.8 and the
constrained welfare statement. Extracted text is only a navigation aid.

- Contingencies retain date tags, even when two successive information cells are equal.
- Securities are held after trading; dividends are paid to inherited holdings, including
  zero inherited holdings at the root. This is the ex-dividend convention in Assumption 16.5.
- Viability quantifies over an actual finite pure-exchange economy with nonnegative
  endowments and all of Assumption 16.1'. It is not defined as existence of a pricing vector.
- No arbitrage excludes all nonzero nonnegative transfers, including transfers positive
  only in a single contingency. Pricing vectors are strictly positive in every coordinate.
- The dimension of the positive pricing cone is the dimension of its linear span.
- Completeness is `finrank M = card N - 1`. Budget equivalence is derived from this condition.
- Local insatiability with `dist < ε` is explicitly equivalent to the printed `dist ≤ ε`
  convention. Function spaces use their standard finite-dimensional topology.
- Constrained prices are linear functionals on the actual subspace of trades, rather than
  arbitrary ambient-price extensions. No continuity of utility is added to Proposition 16.15.
- Market clearing follows the printed weak commodity inequalities and exact zero net
  supply of financial securities. The Problem 16.4 example genuinely uses permitted disposal.
- The information-tree representation is not yet linked by a constructor to the securities
  predecessor field. Financial theorems apply more generally to any finite predecessor data.

The remaining construction and example obligations are listed in `source-map.md`.
