# Source review and conventions

Source qualifications and boundary conventions are recorded explicitly. The source was reviewed through
printed pp. 386–436, with image checks for Definitions 16.6–16.7, Proposition 16.8 the constrained welfare statement, the pricing formulas on pp. 411–412, Figure 16.1 on p. 388, Table 16.1 on p. 415, and the real-dividend construction on p. 419. Extracted text is only a navigation aid.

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
- `informationEventTree` constructs the predecessor tree from the original information
  partitions. Finiteness of contingencies is proved from finite states and the finite horizon.
- Formula (16.4) sums strictly future dividends. The current dividend is paid to inherited
  holdings and is excluded from the ex-dividend purchase price.
- The full cash-flow telescoping identity is proved by ancestral holdings and finite sum
  interchange. It does not assume the desired price formula or a portfolio valuation identity.
- The reverse equilibrium proof derives Walrasian budget equality from local insatiability,
  proves aggregate required transfers vanish, and constructs portfolios whose sum is zero.
- Proposition 16.12 requires completeness at every viable price system, as printed. A viable
  price system is then explicitly constructed from state prices equal to one.

- Contingent futures use the printed wheat payoff and unrestricted long/short positions;
  monetary claims pay one unit of future currency. These are separate budget definitions,
  not an unexplained substitution of the later general financial-security model.
- The futures correspondence needs positive wheat prices, which are derived from Assumption
  16.1. The monetary counterpart uses only Assumption 16.1'; its proof divides by no commodity
  price. Claim positivity is itself proved from contingency-specific global insatiability.

The remaining construction and example obligations are listed in `source-map.md`.

- The real-dividend version of Proposition 16.12 uses π(n) = p(n,w), not the unit
  state-price vector of the financial proof. `RealEPPPE` includes the explicit
  unit-wheat spot-price normalization and values dividends at the spot wheat price.
- Proposition 16.2 now has both exchange and full production wrappers. The latter
  uses the exact Chapter 14 economy and Chapter 15 welfare notions through attributed
  local copies and an explicit contingency-coordinate bijection. Both start with
  unrestricted prices; neither assumes the desired price signs or welfare conclusion.
- Figure 16.1's counts are the cardinalities of its quotient information cells.
  Table 16.1 is computed from these partitions; the numerical counting theorem
  does not stand in for the open completeness proofs of the securities constructions.

- Financial price indeterminacy is proved in both the literal claims vocabulary and
  the general EPPPE vocabulary. The bridge derives constant holdings from the absence
  of later trading, rather than assuming equivalent budgets or equilibrium notions.
- Rolling-claim completeness uses actual locally attainable transfers. No spanning
  condition is substituted for the source's predecessor-to-node security construction.

- Proposition 16.13 counts securities with a strictly positive future dividend, as
  printed. An intermediate nonzero-dividend bound is separate; nonnegativity bridges
  the two. The proof derives liquidation and successor spanning from completeness.

- Problem 16.3 uses the same path utility at every state and nonnegative state
  probabilities. Full support is derived as necessary for insatiability at every
  contingency; it is not silently imposed on the general characterization.
- Problem 16.7 derives the local basis from linear independence and cardinality.
  Only immediate-successor dividends are allowed for the securities trading at a
  given node; the actual buy-and-hold transfers then yield completeness.
- Monetary rescaling transforms each future claim price by the ratio of initial
  to future currency units, and its quantity by the future currency unit.

- State-based claims trade only in strict ancestors of their paying terminal state,
  as printed, rather than at all preterminal nodes indiscriminately. The explicit
  state/terminal-contingency equivalence proves fidelity of the indexing.
- Fixed-date debt permits issue at date zero and maturity at the final date.
  The definitions distinguish the three trading conventions stated on p. 404.

- In the p. 401 example, the corn derivative formula requires a positive weighted
  corn total; the utility itself remains continuous and concave at zero.
- The p. 402 informal demand comparison is weak at constrained corners. The
  formalization proves weak monotonicity for every optimal choice, strict marginal
  comparison, and an exact zero-wealth boundary witness.
- The no-breach assumption is explicit. Neither feasibility nor common information
  is reported as proving a legal enforcement mechanism.

- The Alice–Bob example permits shareholder levies and negative equity prices,
  explicitly departing from the earlier nonnegative-dividend restriction. Its
  conditional firm-plan equilibrium keeps initial equity wealth and total equity
  supply one; no profit-maximization premise is imposed on the destructive plan.
- Table 16.2 is approximate. Exact rational equilibrium values are proved first,
  and every printed entry has an explicit error certificate. Utility certificates
  derive from rigorous logarithm series bounds, with no numerical axioms.
- Alice’s post-trade wish to cancel the levy is a fixed-portfolio counterfactual.
  Bob’s resulting infeasibility is proved and retained, as discussed on p. 430.

## Positive payments in Problem 16.10

The formula and indexing on printed p. 435 were checked against the rendered page.
The theorem takes “pays a dividend in every time-T contingency” to mean a strictly
positive payment there. This is stronger than the general nonnegative-dividend
convention of Assumption 16.5 and is explicit in `problem_16_10`.

The distinction is necessary. `zeroLowestDividendMarket` has two terminal states,
primary dividends (0,1), and the one prescribed call struck at zero, also (0,1).
Both initially cost one. Strictly positive state prices prove economic viability;
`zeroLowestDividendMarket_bookSecurities` verifies 16.5. Every transfer to the
zero-dividend state is zero, so the transfer space cannot have dimension N−1.
This is a counterexample to the zero-payment relaxation, rather than a claim
that the exercise's positive-payment interpretation is false.

The completed theorem has no sorted-state restriction: a finite increasing
enumeration is constructed from distinct dividends and then used only inside
the proof. Nor are terminal spanning, proportional state prices or dynamic
completeness assumed; all three are proved from the printed payoff family.

## Full support and trading in Problem 16.11

The probability language on pp. 435–436 must require strictly positive probability
for every possible state. This is the finite meaning of the source's term
“equivalent martingale measure.” The formal statements expose full support;
positive contingency masses are then proved, rather than separately assumed.

The restriction is necessary even when every security trades before maturity
and all of Assumption 16.5 holds. `twoStateBondArrow 0` has a unit-price riskless
bond and a free claim paying one only in the first terminal state. Buying that
claim is an arbitrage, so `twoStateBondArrow_zero_not_viable` disproves viability.
Nevertheless the probabilities (0,1) sum to one and satisfy every one-step
martingale equation, as `twoStateBondArrow_martingale_equations` proves.
Thus replacing full support by arbitrary nonnegative probabilities would make
the first assertion false. Terminal nodes require no further conditioning.

`UnitBondMarket` also explicitly requires every security to trade at every
nonterminal contingency, matching the exercise's use of its quote in every
conditional-mean equation. The theorem does not claim that unrestricted quotes
at nodes where an asset cannot trade characterize viability. The bond is the
numeraire, with quote one and terminal dividend one. At maturity the process
uses the dividend. Information-cell probabilities and next-date successors are
derived from the existing primitive information structure.

## Logarithmic domains and normalization in Problem 16.9

Ordinary logarithms are defined only for strictly positive consumption. Part (a)
therefore uses the positive-domain logarithmic economy, consistently with the
earlier Chapter 3 and Chapter 14 log examples. `seven_expected_utility` derives
the exact source weights from its four equiprobable state paths. “Unique
Walrasian equilibrium” is understood up to a common positive price multiplier;
`problem_16_9a_unique` proves that precise statement. Root price one fixes it.

The financial model's existing EPPPE definition permits nonnegative consumption.
`sevenOrdinalUtility` extends the positive-domain preferences by the product
x0^4*x1^2*x2^2*x3*x4*x5*x6. Its logarithm is four times source expected utility,
and `sevenOrdinalUtility_order` proves the identical ordering at positive bundles.
Any nonnegative boundary bundle has value zero and is worse than the constructed
positive equilibrium bundle. Global optimality is proved for this full domain,
then `seven_epppe_log_optimal` explicitly recovers the source log comparison for
all strictly positive alternatives. Mathlib's totalized value log(0) is never
used to rank boundary bundles economically, nor is boundary insatiability assumed.

## Probability and normalization in Problem 16.8

The source's uniform-[0,1] law is consistent with strictly positive dividends
almost surely: the zero endpoint has probability zero. `problem_16_8_uniform`
proves this and verifies that the restricted Lebesgue measure has mass one.
The generic matrix result needs only independent laws with null singletons;
absolute continuity and identical laws are recovered in the literal wrapper.
No correction of the displayed weak count inequalities is required.

Real dividends require contingent wheat prices as state prices and unit wheat
spot prices. The formal theorem first fixes the Walrasian price vector and then
proves almost-sure implementation. Its exceptional set may depend on that vector.
An uncountable interchange between "every price vector" and "almost surely"
would require another argument and is not claimed. Neither financial nor real
generic existence implies completeness at all viable security prices.
