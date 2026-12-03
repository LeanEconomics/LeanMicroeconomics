# Chapter 16 source map

Source: Kreps, *Microeconomic Foundations I*, Chapter 16, printed pp. 386–436.
Status: partial checkpoint. A proved theorem below has its displayed primitive hypotheses;
no unproved conclusion is supplied as a substitute premise. Broader book coverage remains open.

## Definitions and numbered results

| Source | Status and precise coverage |
| --- | --- |
| §16.1, pp. 386–388 | `InformationStructure`, `Contingency`, `ancestor`, `terminalEquiv`: primitive initial/terminal/refinement assumptions, date tags and unique ancestors proved. `informationEventTree` constructs the predecessor tree, and `contingency_finite` proves finiteness. `figure16Information` and `figure16Tree` instantiate the exact Figure 16.1 partitions; quotient cardinalities and the printed state history are proved. |
| §16.2; Assumption 16.1, pp. 389–390 | `WheatInsatiable` and `WheatRegularConsumers` formalize the primitive wheat-coordinate assumptions. Contingent-value arithmetic and both unrestricted-price and nonnegative-price pure-exchange equilibria are formalized. The production economy and reduction to Chapters 14–15 remain open. |
| Proposition 16.2, p. 391 | PARTIAL: `proposition_16_2_exchange` proves all four conclusions in pure exchange, starting from unrestricted prices. `optimal_price_nonnegative` derives price signs from primitive consumer optimality and preferences. The production-economy wrapper remains OPEN. |
| Definition 16.3, pp. 393–394 | COMPLETE: `FuturesBudget` is exactly both lines of (16.1), with unrestricted-sign wheat positions; `FuturesEquilibrium` includes all price, feasibility, optimality and clearing clauses. |
| Proposition 16.4, pp. 395–398 | COMPLETE: `proposition_16_4_forward` and `proposition_16_4_reverse`, including literal price/portfolio formulas, wheat/futures price positivity, budget equivalence and derived zero aggregate futures positions. |
| Assumption 16.1', p. 399 | `RegularConsumers` formalizes continuous, nondecreasing, locally insatiable consumers and a globally insatiable consumer at each contingency. `wheatRegularConsumers_regular` derives it from the stronger contingency-wheat assumption. |
| Assumption 16.5, p. 403 | COMPLETE: `BookSecurities` packages predecessor compatibility, nonnegative dividends, no terminal trading and earlier trading before each nonzero payout; the ex-dividend/zero-root-holdings convention is already part of `transfer`. `fullClaims_bookSecurities` and `rollingClaims_bookSecurities` verify the concrete source structures. |
| Definition 16.6, pp. 404–405 | `EPPPE` and `FeasiblePlan`: legitimate portfolios, every budget, consumer optimality, weak goods clearing and exact zero security supply. |
| Definition 16.7, pp. 405–406 | `transferSpace`, `NoArbitrage`, `Viable`: exact meanings, including viability as existence of a full regular economy. |
| Proposition 16.8(a), p. 406 | COMPLETE: `transferLinear`, `mem_transferSpace`, `proposition_16_8a`. |
| Proposition 16.8(b), pp. 406–407 | COMPLETE: `proposition_16_8b`, compact-simplex separation, equilibrium arbitrage exclusion and explicit one-consumer supporting economy. |
| Proposition 16.8(c), pp. 407–408 | COMPLETE: `pricing_cone`, `pricing_span_eq`, `proposition_16_8c_dimension`, `proposition_16_8c_membership`, `pricing_dimension_one_iff`, `complete_mem_iff`. |
| Proposition 16.9(a), pp. 408–409 | COMPLETE: `proposition_16_9a` and `feasiblePlan_iff_consolidated`, from the actual dimension condition and any positive pricing vector. |
| Proposition 16.9(b), p. 409 | COMPLETE: `proposition_16_9b` derives state prices from EPPPE and produces a pure-exchange Walrasian equilibrium. |
| Lemma 16.10, p. 411 | COMPLETE: `lemma_16_10` states the exact negative-root-payment/unit-node-transfer criterion in both directions. |
| Lemma 16.11(a,b), pp. 411–412 | COMPLETE: `lemma_16_11a_formula`, `lemma_16_11a_positive`, `lemma_16_11b`, and `presentValue_market`; exact ancestral telescoping, legitimate buy-and-hold witness, positive future-payout criterion, and explicit viable price construction. |
| Proposition 16.12, pp. 412–413 | COMPLETE: `proposition_16_12`; viable present-value prices are constructed, `walrasian_budget_equality` and `required_transfers_sum_zero` derive the transfer constraints, and `zeroSum_preimages`/`walrasian_to_epppe` construct market-clearing portfolios. Both implications use the primitive source hypotheses. |
| Proposition 16.13, pp. 414–416 | COMPLETE: `proposition_16_13` states the literal lower bound using securities with a strictly positive future dividend. `tradingExtension_transfer` and `tradingExtension_space_eq` derive the trading extension; `subtree_value_eq_inherited` derives the liquidation identity by cutting actual portfolios; `successorPayoff_surjective` derives the successor rank. No rank or replication certificate is assumed. |
| §16.5, pp. 418–420 | COMPLETE for the real-dividend equilibrium correspondence: `realDividendMarket` values wheat dividends at the current wheat price; `realEPPPE_iff` proves exact normalized budget/equilibrium identity. `walrasian_to_realEPPPE` and `real_complete_equivalence` derive the full allocation correspondence with state prices equal to contingent wheat prices and spot prices their commodity-price ratios. The source's financial lemmas therefore apply directly at unit wheat spot prices. |
| Definition 16.14, pp. 422–423 | `netTradeSet`, `NonnegativePrice`, `ConstrainedLNS`, `ConstrainedEquilibrium`; strict/weak radius bridge proved. The theorem holds without adding the introductory nonzero-purchasable-bundle assumption. |
| Proposition 16.15, p. 423 | COMPLETE: `proposition_16_15`, with no continuity/convexity of utility added and the actual constrained local-insatiability hypothesis. |

## Examples, constructions and discussions

| Source | Status |
| --- | --- |
| Figure 16.1 and node count 33, p. 388 | COMPLETE: `figure16Information` specifies all five literal partitions, `figure16Tree` gives their predecessor tree, and `figure16Successors` computes every immediate successor set. `figure16_cell_counts`, `figure16_node_count` and `figure16_omega4_history` prove all printed numerical and history statements. |
| Contingency-stamped storage/production, pp. 389–391 | OPEN: explicit storage/spoilage technologies, timing and no-breach model. |
| Futures rescalings, financial claims and market counts, pp. 398–400 | Wheat-futures budgets, prices and allocations are invariant under independent positive future spot rescaling (`futures_budget_rescale`, `futures_prices_rescale`, `futures_equilibrium_rescale`). The monetary claims model and both equilibrium conversions are complete in `CashClaims`. The literal market counts are proved in `MarketCounts`; explicit monetary rescaling formulas remain OPEN. |
| Nonseparable/preferences example, pp. 400–402 | OPEN: literal hypothetical-consumption preference example and dynamic-plan comparison. |
| Securities examples, p. 404 | PARTIAL: `fullClaims` and `rollingClaims` give the exact Arrow–Debreu and predecessor-to-node unit-claim families, with all Assumption 16.5 restrictions proved. The fixed-date debt variants remain OPEN. |
| Supporting economy in proof 16.8(b), p. 407 | COMPLETE: one consumer, one good, endowment/spot price one, utility weighted by strictly positive state prices, zero trade. |
| Full, state-based and rolling claims, pp. 413–414 | PARTIAL: `fullClaims_complete` and `problem_16_6_rolling` prove completeness at every viable quote vector on arbitrary finite event trees. Unit full-claim and rolling-claim markets have explicit viability witnesses; the state-based family remains OPEN. |
| Table 16.1, p. 415 | COMPLETE for the table counts: `table_16_1` computes all twenty entries from the literal partitions, remaining-state sets and immediate successors. State and rolling maxima are taken over actual histories, not postulated. The full and rolling structures are proved complete; the state-based completeness proof remains open. |
| Security-price indeterminacy, pp. 417–418 | COMPLETE: `problem_16_12` constructs arbitrary positive claim prices in the monetary-claims vocabulary; `problem_16_12_epppe` proves the literal general-security EPPPE statement on the original event tree. New spot prices and exactly clearing portfolios are explicitly constructed. |
| Hart example and Figure 16.2, pp. 420–422 | OPEN: all four equilibria, explicit utility/preference witnesses, Pareto ranking and the perturbation discussion. |
| Incomplete-market existence and welfare comparisons, pp. 423–424 | OPEN: explicit counterexamples for nonexistence and harmful market expansion where demanded by the source. |
| Complete-market firms meta-proposition, pp. 425–427 | OPEN: production/financing/dividend model, equity supply one, initial shareholder ownership and Modigliani–Miller statement. |
| Alice–Bob destruction example, pp. 427–430; Table 16.2 | OPEN: exact logarithmic preferences, endowments, equity/loan trades, equilibrium and rigorously certified numerical values. |
| Subsequent shareholder incentives and price-taking discussion, pp. 430–431 | OPEN: formal incentive comparisons and qualifications. |

## Problems

| Problem | Status |
| --- | --- |
| 16.1(a–c), p. 432 | Part (c) for contingent futures is COMPLETE: `futures_wheat_positive`, `futures_price_positive`. The Walrasian wheat-price proof is also implemented. `proposition_16_2_exchange` also proves all exchange conclusions from unrestricted prices. The production welfare wrapper and unrestricted-sign general-security-market results remain OPEN. |
| 16.2(a–c), p. 432 | Parts (b,c) COMPLETE: `problem_16_2bc_forward`, `problem_16_2bc_reverse` give exact financial-claim budgets, positive claim prices and both allocation conversions under Assumption 16.1'. Part (a) COMPLETE: `wheatRegularConsumers_regular` proves the implication, and `problem_16_2a_counterexample` proves that a corn-only consumer satisfies all of 16.1' but fails 16.1. |
| 16.3, p. 433 | OPEN: subjective expected-utility sufficient/necessary conditions for contingency-specific global insatiability. |
| 16.4, p. 433 | COMPLETE: `problem_16_4_counterexample` and `problem_16_4_budget_binds`. The explicit counterexample checks all consumer assumptions and actual equilibrium, not just budget arithmetic. |
| 16.5, p. 433 | COMPLETE: full Lemma 16.11, `transfer_presentValue_identity`, and the buy-and-hold proof of the converse and price-positivity criterion. |
| 16.6, p. 433 | PARTIAL: `problem_16_6_rolling` proves the rolling-claims result, using legitimate local unit transfers and a derived root-to-node spanning argument. The state-based family remains OPEN. |
| 16.7, p. 433 | OPEN: independent successor dividend patterns imply completeness. |
| 16.8, pp. 433–434 | OPEN: almost-sure generic matrix rank, financial-securities equilibrium construction and real-dividend qualification. |
| 16.9(a–d), pp. 434–435 | OPEN: literal seven-node logarithmic economy, unique Walrasian outcome, both financial-price vectors and real-dividend case. |
| 16.10, p. 435 | OPEN: primary security plus exact call-option family spans all terminal states and supports sequential completeness. |
| 16.11, pp. 435–436 | OPEN: martingale-measure characterization and uniqueness/completeness. Full-support and conditioning conventions need explicit source review. |
| 16.12, p. 436 | COMPLETE: `problem_16_12_epppe`, with arbitrary positive replacement quotes, unchanged consumption, explicit adjusted spot prices and portfolios. Both directions of the general-security/monetary-claims equilibrium bridge are proved. |
| 16.13, p. 436 | COMPLETE for requested exchange theorem, via `proposition_16_15`. Optional production extension is OPEN. |
| 16.14, p. 436 | OPEN: Hart phenomenon with one state of nature. |
| 16.15, p. 436 | OPEN: fully specified firms/financial plans meta-proposition and subsequent-owner caveat. |
| 16.16, p. 436 | OPEN: modified Alice–Bob example without negative equity prices or shareholder levies. |

No numerical illustration, finite special case, assumption of an equilibrium, or copied declaration
count is reported as completing one of these open source obligations.

## Contingent-claims indexing and assumptions

The futures and monetary-claims modules use `Option N` for the contingency set: `none`
is the sole initial contingency, and `some n` labels each future contingency. `N` is an
arbitrary finite type, so no numerical tree or horizon restriction is imposed. These
all-at-once contracts need no predecessor structure. Wheat has an explicit commodity
index `w`; only its contingency prices are proved strictly positive, not every good's.
Forward portfolios are the printed net expenditure divided by wheat price; monetary
positions are the net expenditure itself. The latter construction chooses unit claim
prices and proves all clearing conditions. Both conversions retain inequality goods
clearing and exact zero-supply claim clearing.

## Literal tree and real-dividend conventions

Figure 16.1 was checked visually on printed p. 388. `Fin 16` indexes the ordered
leaves from zero, so printed ω₄ is index 3. Cell labels are the least leaf index
in the cell; dates remain part of the contingency. Table 16.1 was checked visually
on printed p. 415. Its maxima count only claim markets that can still pay, and
rolling claims are counted once at issue along each realized history.

The real-dividend construction was checked visually on printed p. 419. It uses
π(n) = p(n,w), r(n,k) = p(n,k)/p(n,w), and present-value security prices. Positivity
of every denominator is derived from Assumption 16.1. The proof covers arbitrary
finite future contingencies (`Option N`), with the original event tree explicit.

## Claim structures and price indeterminacy

The full-claim family trades each security only at the root and pays at exactly one
noninitial contingency. `fullClaims_holdings` derives constant holdings from legitimacy;
`fullClaims_feasible_iff`, `fullClaims_to_cashClaims` and `cashClaims_to_fullClaims`
prove the budget and equilibrium interfaces. No desired equivalence is assumed.

For rolling claims, `rollingClaims_unit_transfer` computes the actual buy-and-hold
cash flows. Viability implies positive local quotes by their state-price ratio.
`root_claims_of_edge_claims` chains these transfers along the primitive predecessor
tree, giving completeness through the already proved Lemma 16.10. Unit rolling
quotes have a constructive viability proof, so the hypotheses have explicit witnesses.
The italicized price-indeterminacy claim was checked visually on printed p. 417.

## The lower bound in Proposition 16.13

The literal statement was checked visually on printed p. 414. `Nondefunct` first
means a nonzero strict-future dividend; `nondefunct_iff_positive` applies the source's
nonnegative-dividend assumption to recover exactly its positive-dividend count.
The more general intermediate bound remains separately named.

The proof constructs a full trading extension at present-value quotes, preserves
original legitimate cash flows, and proves equality of attainable spaces under
completeness. Cutting an arbitrary portfolio at a successor derives the subtree
liquidation equation. Root-financed unit claims then give every basis vector of the
successor payoff space; defunct securities contribute zero. Surjectivity and finite
dimension yield the bound, without assuming the desired local rank condition.
