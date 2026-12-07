# Chapter 16 source map

Source: Kreps, *Microeconomic Foundations I*, Chapter 16, printed pp. 386–436.
Status: partial checkpoint. A proved theorem below has its displayed primitive hypotheses;
no unproved conclusion is supplied as a substitute premise. Broader book coverage remains open.

## Definitions and numbered results

| Source | Status and precise coverage |
| --- | --- |
| §16.1, pp. 386–388 | `InformationStructure`, `Contingency`, `ancestor`, `terminalEquiv`: primitive initial/terminal/refinement assumptions, date tags and unique ancestors proved. `informationEventTree` constructs the predecessor tree, and `contingency_finite` proves finiteness. `figure16Information` and `figure16Tree` instantiate the exact Figure 16.1 partitions; quotient cardinalities and the printed state history are proved. |
| §16.2; Assumption 16.1, pp. 389–390 | COMPLETE: `WheatInsatiable`, `WheatRegularConsumers` and `ProductionRegularConsumers` express the primitive assumptions in the equivalent coordinate conventions. `stampedCommodity`, `relabelConsumption` and `contingentValue_relabel` identify the contingency × commodity space with the exact Chapter 14 production-economy coordinate space, preserving nonnegativity and budget values. |
| Proposition 16.2, p. 391 | COMPLETE: `proposition_16_2` proves nonnegative prices, positive wheat prices, binding budgets and Pareto efficiency for the full production economy, from primitive `ProductionRegularConsumers`. It reuses the actual Chapter 14 economy/ownership/wealth and Chapter 15 welfare definitions and proofs. `proposition_16_2_exchange` remains the direct curried-coordinate exchange specialization. |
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
| Contingency-stamped storage/production, pp. 389–391 | COMPLETE for the stated constructions: `delayedActivity` gives arbitrary delays and state-dependent outputs with exact timing; `wheatStorage` gives the literal three-period storage, costs and `(1 − spoilage) x` formula. `activityTechnology` supplies a scalable production set. `FulfilledPlan` states the no-breach assumption explicitly; realized-path fulfillment checks every contingent promise and respects common information. No enforcement mechanism is claimed to follow from feasibility. |
| Futures rescalings, financial claims and market counts, pp. 398–400 | Wheat-futures budgets, prices and allocations are invariant under independent positive future spot rescaling (`futures_budget_rescale`, `futures_prices_rescale`, `futures_equilibrium_rescale`). The monetary claims model and both equilibrium conversions are complete in `CashClaims`. The literal market counts are proved in `MarketCounts`; `cashClaims_budget_rescale`, `cashClaims_prices_rescale` and `cashClaims_equilibrium_rescale` prove explicit independent positive currency rescaling, including current currency and all future claims/holdings. |
| Nonseparable/preferences example, pp. 400–402 | COMPLETE: `hypotheticalUtility` is the exact six-coordinate function, proved continuous, strictly increasing and concave. Both printed marginal derivatives and the hypothetical-corn comparative effect are proved. `hypotheticalCornOptimal_exists`, `hypotheticalCornOptimal_spot` and `hypotheticalCornOptimal_decreasing` derive actual conditional demand and its weak comparative statics. The exact preference reversal rules out even ordinal additive state-path representation. Expected-utility terminal ranking and independence from unrealized plans are separately proved. |
| Securities examples, p. 404 | COMPLETE: `fullClaims` and `rollingClaims` give the exact Arrow–Debreu and predecessor-to-node unit-claim families. `datedDebt` covers issue-only and intervening-date trading; `subtreeDebt` covers issue in one contingency and subsequent subtree trading. All Assumption 16.5 restrictions are proved. |
| Supporting economy in proof 16.8(b), p. 407 | COMPLETE: one consumer, one good, endowment/spot price one, utility weighted by strictly positive state prices, zero trade. |
| Full, state-based and rolling claims, pp. 413–414 | COMPLETE: `fullClaims_complete`, `problem_16_6_state` and `problem_16_6_rolling` prove completeness at every viable quote vector on arbitrary finite event trees. Each family has explicit viability witnesses. `terminalStateEquiv` identifies state-based securities with the original states of nature, and the exact information-cell trading and terminal-dividend formulas are proved. |
| Table 16.1, p. 415 | COMPLETE for the table counts: `table_16_1` computes all twenty entries from the literal partitions, remaining-state sets and immediate successors. State and rolling maxima are taken over actual histories, not postulated. All three structures are separately proved complete. |
| Security-price indeterminacy, pp. 417–418 | COMPLETE: `problem_16_12` constructs arbitrary positive claim prices in the monetary-claims vocabulary; `problem_16_12_epppe` proves the literal general-security EPPPE statement on the original event tree. New spot prices and exactly clearing portfolios are explicitly constructed. |
| Hart example and Figure 16.2, pp. 420–422 | OPEN: all four equilibria, explicit utility/preference witnesses, Pareto ranking and the perturbation discussion. |
| Incomplete-market existence and welfare comparisons, pp. 423–424 | OPEN: explicit counterexamples for nonexistence and harmful market expansion where demanded by the source. |
| Complete-market firms meta-proposition, pp. 425–427 | COMPLETE for the specified financing/equity model: original Chapter 14 allocation correspondence, actual initial ownership, endogenous quotes, joint financial clearing, supply-one equity, and invariance retaining arbitrary specified cleared financing/dividend plans. Initial equity maximization equals operating NPV maximization. Subsequent-owner value and consolidated-budget comparisons use an explicit subtree-splicing technology condition and preserve realized past production and financing; a counterexample proves that the condition cannot simply be omitted. This does not quantify over every possible institutional specification in the informal meta-proposition. |
| Alice–Bob destruction example, pp. 427–430; Table 16.2 | COMPLETE for the literal example and table: `aliceBob_shutdown_equilibrium` and `aliceBob_destruction_equilibrium` prove feasibility, global utility optimality and exact goods/savings/equity clearing. `aliceBob_regular` proves all maintained consumer assumptions. `aliceBob_complete_equilibrium` supplies the exact benchmark. `EquityCompleteness` derives terminal replication and the consolidated budget. Unanimous improvement and the failure of equity-value/profit maximization are proved. All Table 16.2 prices, positions, consumptions and utility entries have explicit rational error certificates. |
| Subsequent shareholder incentives and price-taking discussion, pp. 430–431 | COMPLETE for the literal Alice–Bob incentive comparison: `alice_postTrade_cancellation` proves Alice’s strict fixed-portfolio preference, while `bob_postTrade_cancellation_infeasible` proves Bob cannot meet his state-one debt. `aliceBob_negative_value_preferred` proves the ex-ante failure of equity-value maximization. The general subsequent-owner qualification is proved separately in `SubsequentOwners` under an explicit technology condition. |

## Problems

| Problem | Status |
| --- | --- |
| 16.1(a–c), p. 432 | COMPLETE: `proposition_16_2` proves part (a), `problem_16_1b` derives nonnegative prices from unrestricted EPPPE, and `problem_16_1c` proves strict wheat prices for arbitrary securities. The underlying `spot_price_nonnegative`/`spot_wheat_positive` arguments permit arbitrary fixed available wealth, including transfers and firm income. Futures positivity is proved by `futures_price_positive`. |
| 16.2(a–c), p. 432 | Parts (b,c) COMPLETE: `problem_16_2bc_forward`, `problem_16_2bc_reverse` give exact financial-claim budgets, positive claim prices and both allocation conversions under Assumption 16.1'. Part (a) COMPLETE: `wheatRegularConsumers_regular` proves the implication, and `problem_16_2a_counterexample` proves that a corn-only consumer satisfies all of 16.1' but fails 16.1. |
| 16.3, p. 433 | COMPLETE: `expected_insatiability_iff` characterizes each contingency by positive cell probability and date-specific path-utility insatiability. `problem_16_3` gives the simultaneous characterization: full-support state probabilities and path insatiability at every date. Necessity uses actual common-history plans; sufficiency constructs an improved plan and proves the finite expected-utility inequality. |
| 16.4, p. 433 | COMPLETE: `problem_16_4_counterexample` and `problem_16_4_budget_binds`. The explicit counterexample checks all consumer assumptions and actual equilibrium, not just budget arithmetic. |
| 16.5, p. 433 | COMPLETE: full Lemma 16.11, `transfer_presentValue_identity`, and the buy-and-hold proof of the converse and price-positivity criterion. |
| 16.6, p. 433 | COMPLETE: `problem_16_6_rolling` uses legitimate local unit transfers and a derived root-to-node spanning argument. `problem_16_6_state` derives proportionality of all positive pricing vectors from actual viable security prices and uses the proved annihilator characterization. `problem_16_6_information` specializes to the exact original finite information structure. |
| 16.7, p. 433 | COMPLETE: `local_dividend_unit_claim` constructs legitimate portfolios from the basis derived from cardinality and linear independence of immediate-successor dividend vectors. Positive state prices force negative purchase costs; `problem_16_7` chains the actual edge transfers and proves completeness at every viable price system. |
| 16.8, pp. 433–434 | COMPLETE: `block_minors_ae_full_rank` proves the optional mathematical fact, with all minors simultaneously and actual Mathlib rank. `problem_16_8_iid` and `problem_16_8_uniform` prove the literal financial conclusion, positive dividends and Assumption 16.5. Local successor rank, viability and full transfer-space completeness are derived. `complete_market_security_count` gives the Proposition 16.13 comparison. `problem_16_8_real` and `problem_16_8_real_iid` implement each fixed Walrasian equilibrium with real dividends and wheat normalization; the latter derives positive wheat prices from the existing primitive consumer assumptions. |
| 16.9(a–d), pp. 434–435 | COMPLETE with logarithmic domain and price normalization explicit: the literal seven-node economy has the unique Walrasian allocation (1,4,4,9,9,9,9) per consumer and prices proportional to (1,1/8,1/8,1/36,1/36,1/36,1/36). The two financial price vectors have explicit full EPPPE certificates, including all portfolios and global optimality; part (d) is incomplete and supports a different allocation. Part (c) is proved in the existing RealEPPPE model. All securities satisfy 16.5 and all three quote systems are viable. Exact utility-order bridges preserve the book’s expected-log preferences and handle nonnegative boundary alternatives. |
| 16.10, p. 435 | COMPLETE with positive terminal payments explicit: `problem_16_10` proves dimension N−1 for the exact primary security plus calls at all nonmaximal strikes. Increasing enumeration is derived from distinct dividends, so no sorted-label premise remains. The payoff matrix is nonsingular; actual terminal replication yields proportional pricing vectors and full event-tree completeness. `callOptionMarket_viable_quotes` and `callOptionMarket_bookSecurities` provide viability and 16.5 witnesses. A separate viable two-state example with primary dividends (0,1) satisfies 16.5 but is incomplete, documenting why zero payment cannot be added to the result. |
| 16.11, pp. 435–436 | COMPLETE with full support and all-nonterminal trading explicit: viability iff martingale probabilities, and uniqueness iff completeness under viability; uniqueness alone implies viability and completeness. Original-state information-cell wrappers derive cell masses and next-date conditioning from the primitive partitions. Mathlib PMF preserves all weights and has full support. Bond-only and bond-plus-Arrow examples verify incomplete and complete viable cases. A free Arrow claim satisfies the equations under probabilities (0,1) but is an arbitrage, proving the full-support qualification necessary. |
| 16.12, p. 436 | COMPLETE: `problem_16_12_epppe`, with arbitrary positive replacement quotes, unchanged consumption, explicit adjusted spot prices and portfolios. Both directions of the general-security/monetary-claims equilibrium bridge are proved. |
| 16.13, p. 436 | COMPLETE, including the optional production extension: `proposition_16_15` proves exchange welfare, and `problem_16_13_production` proves welfare with firms using the existing Chapter 14 economy, original ownership and endogenous profit income. Full-subspace and no-firm equivalences prove compatibility with the earlier models. `constrainedExample_certificate` verifies all welfare hypotheses for a productive equilibrium in a nonzero proper subspace. The distinct dynamic firms model is handled by Problem 16.15. |
| 16.14, p. 436 | OPEN: Hart phenomenon with one state of nature. |
| 16.15, p. 436 | COMPLETE for the precise `ProductionEPPPE` model: both allocation directions, primitive-consumer implementation, initial-owner budget monotonicity, general-equilibrium financing/dividend invariance, exact equity/operating objective equivalence and the subsequent-owner technology qualification. The latter is stated as `StateSeparableTechnology`, with unchanged realized past and nonnegative current stakes for consolidated-budget inclusion. Product technologies satisfy it; the finite coupled example fails it and loses continuation optimality. |
| 16.16, p. 436 | COMPLETE: `problem_16_16` proves exact no-disposal and destructive equilibria for endowments (10.5,18,0)/(10.5,0,18) and the footnote technology. The firm finances the unit input by savings debt, pays strictly positive dividends, and clears its books without shareholder levies. Both equity prices are positive. Both initial owners prefer disposal despite its lower equity value and strictly lower discounted profit. Terminal replication, the actual Chapter-14 production benchmark, coordinate/utility bounds, Alice’s later cancellation incentive and Bob’s resulting inability to deliver are proved. |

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

## Production-economy reuse and coordinate consistency

`GeneralEquilibrium/Basic` and `GeneralEquilibrium/PriceProperties` are whole-file
local copies of Chapter 14 at commit `e95204fd561029e4aaabf3cdb3360ef1af226b77`.
`ProductionWelfare` selects the Chapter 15 definitions/proofs from `ParetoDominates`
through `proposition_15_2` at that same revision. The source predicates keep firms,
feasible production, ownership shares, endogenous profit income and disposal intact.

`stampedCommodity` is a bijection from arbitrary finite contingency × commodity
pairs to the native finite coordinate type. `relabelConsumption` is its bundle
bijection; `relabelConsumption_nonnegative` and `contingentValue_relabel` prove the
consumption-domain and budget-value interfaces. The designated wheat coordinates
are distinct across contingencies. `proposition_16_2` then uses the existing general
equilibrium and welfare results under the primitive source assumptions.

## Expected utility and local dividend bases

Problem 16.3 was checked visually on p. 433. States have nonnegative weights;
normalization to a probability distribution is unnecessary for the proof, and its
normalized special case is exactly the source statement. The common path utility
is nondecreasing on the nonnegative orthant. Date tags and the original quotient
cells determine the state paths; terminal revelation derives the full-support
necessity. No expected-utility improvement is assumed in the sufficient direction.

Problem 16.7 was checked on the same page. Its local dividend support, exact
security count and linear independence are primitive hypotheses. A basis and the
required portfolios are derived. The proof does not need the additional restriction
that each security trades only at a single date, so it covers the printed family.

## State-based claims and debt examples

The state-based trading/dividend specification was checked visually on p. 413.
`terminal_descendant` derives existence of a terminal extension of any contingency
from finiteness. Terminal unit claims determine all relative pricing-vector values;
`stateClaims_pricing_proportional` and the existing annihilator theorem give full
completeness. `stateClaims_viable` explicitly constructs supporting quotes.
`information_terminal_iff`, `terminalStateEquiv` and the trading/dividend bridges
ensure that this finite-tree formulation has exactly the source state indexing.

The three debt variants were checked visually on p. 404. Maturity can be the final
date and issue can be date zero. Their definitions preserve the issue-only versus
retradable distinction, and the subtree variant excludes branches outside its
issuing contingency. The preceding opportunity to trade every nonzero dividend is
derived from the primitive information partitions.

## Literal hypothetical preferences and production examples

The utility and derivative formulas were checked visually on p. 401. The corn
derivative is stated where the weighted corn aggregate is positive; continuity
and concavity include the zero boundary. Demand exists by compactness, and its
one-dimensional maximization is proved to supply a feasible optimal corn/wheat
bundle at positive spot prices. Increasing hypothetical corn weakly reduces every
optimal realized corn choice. At zero wealth both choices equal zero, so strict
comparative demand cannot be required at all boundaries.

The comparison with expected utility is explicit: a terminal consumption change
affects only the realized state path. The square-root example has an exact
conditional ranking reversal and cannot have any additive state-path representation
of its preferences, even with arbitrary different path utilities in the two states.

The production/storage construction was checked visually on p. 389. Outputs occur
only in the initiating node’s future branches at the prescribed delay; yields can
vary by contingency. The literal storage specialization delivers `(1 − spoilage) x`
three periods later and takes its storage-cost input at issue. The scalable/free-
disposal technology is a concrete implementation, not a restriction imposed on
every firm in Proposition 16.2. No-breach is stated as the maintained fulfillment
assumption on p. 391, rather than inferred from the model’s accounting identities.

## Alice–Bob financial and numerical verification

The utility/endowment/shutdown calculation was checked visually on p. 428, and
the exact consumption formulas and every Table 16.2 entry on p. 429.
`EquityExchangeEquilibrium` fixes the firm’s dividend/output plan, as the example
explicitly does, and preserves initial half-share ownership, zero net savings
and total equity supply one. Feasibility permits disposal and all real long/short
positions. Global consumer optimality follows from a proved logarithm tangent
bound, rather than an assumed sufficiency of first-order conditions.

The exact destructive prices are `4399/4398` and `−11/2199`. Consumption and all
portfolios are exact rationals. `terminal_equity_replication` constructs portfolios
from distinct terminal dividends; `equityFeasible_iff_consolidated` derives their
full state-price budget, including initial equity wealth. The shutdown securities
cannot equalize Alice’s terminal consumption.

All displayed prices, savings holdings, consumptions and utilities are certified
within `10⁻⁸`; the large equity holdings, printed to six decimal places, are
certified within `10⁻⁶`. Utilities use Mathlib’s rigorous logarithm series bounds
after binary range reduction, followed only by kernel-checked rational arithmetic.
No rounded number is substituted for an exact equilibrium. The utility gap from
the no-destruction complete-market benchmark is proved positive and below `10⁻³`.

The negative orthant is the literal production set. Shutdown weakly maximizes
profit at nonnegative prices; destruction has strictly negative discounted profit.
Both initial shareholders nevertheless prefer the destructive equilibrium. Alice’s
post-trade incentive to cancel is proved, together with Bob’s resulting inability
to fulfill his promises. This last counterfactual is not presented as another
feasible equilibrium. The distinct no-levy, positive-equity variant in Problem 16.16 is now completed
in `FinancedEquity`, `ProductiveAliceBob` and `ProductiveWelfare`.

## Martingale characterization and conditioning

Problem 16.11 was checked on printed pp. 435–436. `UnitBondMarket` records
terminal-only dividends, a unit terminal payoff and unit nonterminal quote for
the bond, and trading at every nonterminal contingency. `MartingaleDistribution`
uses positive terminal probabilities summing to one. The conditional mean at a
node divides successor-cell weighted values by that node's total probability.
At maturity the process value is the dividend, not an ex-dividend quote.

`terminalSum_successors` proves the partition identity, and backward induction
proves that one-step conditional means equal terminal conditional values.
The unit bond forces state prices to equal their terminal subtree totals. Hence
positive state prices normalize to probabilities, and the converse martingale
equations imply the existing present-value pricing theorem. Viability uses the
original economic definition and its constructed supporting economy.

`MartingaleInformation` transports the characterization to the book's original
states. Subtree probability equals `cellProbability`, and immediate successor
cells occur at exactly the next date. These explicit finite conditional means
are used instead of introducing a separate measure-theoretic filtration model.
`martingalePMF` constructs the corresponding Mathlib probability mass function,
with equality of all real weights and full support proved.

The completeness proof uses attainable Arrow transfers and the original
transfer-space dimension, not an assumed spanning or uniqueness conclusion.
Concrete markets exhibit both a viable incomplete case and a complete case with
unique probabilities. The zero-price boundary example proves that dropping full
support admits an arbitrage even though the conditional-mean equations hold.
See the corrections inventory for this necessary source qualification.

## Productive positive-equity variant

The footnote technology on printed p. 428 was checked visually, together with
Problem 16.16 on p. 436. One unit of date-zero input yields two units in each
terminal state. The original endowments are exactly the exercise's suggested
(10.5,18,0) and (10.5,0,18), with half equity ownership each. The alternative plan
discards 0.01 only in the first terminal state.

Financing is explicit. The firm borrows 1/q savings units, spending the proceeds
on its input; terminal output repays that debt and the balance is distributed as
equity dividends. The consumer savings sum equals the firm's debt, so total
savings supply remains zero. `equityConsumption_financing` proves the exact
portfolio correspondence with an unlevered calculation and transports global
optimality over every feasible alternative. Neither initial nor terminal levies
are needed. Short equity positions retain ordinary delivery obligations.

Without disposal, q=121/40 and equity costs 101/20; consumers obtain (10,19,1)
and (10,1,19). With disposal, q=4399/4398 and equity costs 2189/2199; net dividends
are (435601/439900,4400/4399), both strictly positive. All holdings and consumption
coordinates are exact rationals. `productive_financed_values` records the actual
financed savings holdings, distinct from the intermediate unlevered positions.

The unit-input, full-output plan maximizes profit at either equilibrium's compatible
nonnegative state prices. Disposal strictly lowers discounted profit. Both initial
owners nevertheless prefer the destructive equilibrium, which also has lower equity
value. The benchmark with consumption ten each is a full Walrasian equilibrium
of `productiveEconomy`, using the Chapter 14 production and wealth definitions.
Every destructive consumption coordinate differs from ten by less than 0.01;
each utility loss is positive and less than 0.001. These bounds use kernel-checked
rational arithmetic and log tangent inequalities, not floating-point estimates.

Alice's post-trade incentive to cancel disposal and Bob's resulting inability to
deliver are proved at fixed prices, debt and portfolios. The counterfactual is
not another equilibrium. The general complete-market firms theorem remains OPEN.

## The literal seven-contingency economy

Problem 16.9 was checked visually on pp. 434–435. Nodes are ordered as the root,
the two date-one information cells, and the four terminal states. The securities
pay exactly (2,7,3,5) and (12,2,4,4). Endowments and all four equiprobable
three-date state paths are retained; `seven_expected_utility` proves the source
utility equals three times the normalized log utility used for demand.

Part (a) uses the existing Chapter 14 private-ownership economy with no firms,
the strictly positive domain for ordinary logarithms, and attributed copies of
its logarithmic-demand proofs. Positive equilibrium prices and unique individual
demands are derived. Exact clearing implies the unique allocation and prices
up to a positive common factor. With root price one the vector is
(1,1/8,1/8,1/36,1/36,1/36,1/36), and both consumers consume (1,4,4,9,9,9,9).

Part (b) has root quotes (17,22), date-one quotes (9,14) and (8,8), and spots equal
to the normalized Walrasian prices. Its complete transfer space is proved from
the six pricing equations. Part (c) instead has unit spot prices and quotes
(17/36,22/36), (2,28/9), (16/9,16/9). The existing `RealEPPPE` and
`realDividendMarket_normalized` bridge prove the real-dividend conclusion.

In part (d), the prescribed state-price vector (1,1,1,1/2,1,1,1) gives quotes
(16,16), (8,8), (8,8). Two nonproportional positive pricing vectors prove that
the market is incomplete. An actual EPPPE has spots
(1,2/15,2/15,8/135,4/135,4/135,4/135); Alice consumes
(1,3,5,27/4,27/4,45/4,45/4) and Bob consumes
(1,5,3,45/4,45/4,27/4,27/4). The different supporting pricing vectors prove
global optimality for each consumer. All portfolios are supplied, even though
part (b) permits their omission, and clear at every contingency.

The financial certificates use the existing full nonnegative-domain EPPPE model
with the product utility x0^4*x1^2*x2^2*x3*x4*x5*x6. Its logarithm equals four
times the source expected utility at positive bundles; its preference ordering
there is identical. Every nonnegative boundary bundle has utility zero, while
the constructed interior allocations have positive utility. Consequently the
proof handles all existing-model alternatives and explicitly implies optimality
for the source logarithmic problem. No regularity assertion at log(0) is made.

## Generic random terminal dividends

Problem 16.8 was checked against pp. 433–434, including the displayed weak
inequalities J ≤ min(M,K) and L ≥ the number of immediate successors. Its optional
mathematical fact is proved rather than assumed. `mvPolynomial_ae_ne_zero` uses
finite univariate roots, induction in the number of variables, Fubini, and
measure-preserving finite-product decompositions. A selected block-minor
polynomial is nonzero because one coordinate in each selected fiber can be set
to produce the identity matrix. `block_minors_ae_full_rank` concludes actual
Mathlib matrix rank for every square minor simultaneously, on one probability-one
event. Finite labels and arbitrary nonempty fibers include the printed contiguous
column partition. The empty minor also has determinant one and rank zero.

`terminalBranch` partitions terminal states into successor subtrees, retaining
an outside block for leaves not below the current node. Every selected successor
block is nonempty. The source security-count condition permits selection of one
security per immediate successor. Generic local nonsingularity forces every
pricing vector to have equal parent/child weights at the constructed quotes;
tree induction gives proportionality and the existing annihilator theorem gives
full transfer-space dimension. No full terminal-spanning assumption is imposed.
Unit state prices price actual legitimate portfolios and imply economic viability.
The existing Walrasian-to-EPPPE theorem supplies portfolios, global consumer
optimality, all contingency budgets and clearing, with spot prices equal to the
given all-at-once prices.

Product measures represent the independent draws. The general foundation works
for nonidentical sigma-finite real laws with null singletons. The economic wrappers
include the literal i.i.d. absolutely continuous law on the nonnegative reals and
the uniform probability measure on [0,1]. Strict positivity is proved almost
surely, and the constructed market satisfies Assumption 16.5 on a nontrivial
horizon. Local nonsatiation is explicit in the financial implementation theorem,
as in the existing reverse-equilibrium theorem and the chapter's maintained
consumer assumptions. Terminal nodes have zero immediate successors, so extending
the count condition to all nodes adds no restriction. Proposition 16.13 proves
the same count bound necessary; Problem 16.8 proves its generic sufficiency.

For real dividends, fix a Walrasian equilibrium with positive contingent wheat
prices. Multiply each terminal dividend draw by its contingent wheat price.
Independent nonzero scaling preserves null singletons and generic completeness.
An exact currency change then divides cash flows at each node by its wheat price,
restoring the original real dividends. State prices are contingent wheat prices;
spot prices are commodity/wheat price ratios. `problem_16_8_real_iid` derives
strict wheat prices from `WheatRegularConsumers` using the existing theorem.
The exceptional null set may depend on the fixed equilibrium prices. These
results assert neither simultaneous implementation at every price vector nor
completeness at every viable quote vector for a particular dividend draw.

## Constrained welfare with production

Problem 16.13's optional extension uses the existing attributed Chapter 14
`Economy`: consumption sets, utilities, endowments, technologies and ownership
shares are retained. Consumers' net trades and firms' production plans lie in
one fixed subspace. A linear price functional values those trades and plans.
Firms maximize profit, and consumers receive their original shares of actual
profits. Market clearing permits free disposal.

The proof uses constrained local insatiability to show that a weak improvement
costs at least profit income and a strict improvement costs more. Full firm
ownership equates aggregate profit income and aggregate profit. Nonnegative
subspace prices and profit maximization contradict the cost of a feasible Pareto
improvement. No convexity, full commodity trading or strictly positive price
assumption is needed. Production alternatives remain in the same fixed subspace.

`constrainedProduction_top_iff` proves exact equivalence with the original
Chapter 14 Walrasian equilibrium when the subspace is full, and local insatiability
transports through the endowment/net-trade translation. With no firms and orthant
consumption, `constrainedProduction_no_firms` proves equivalence with the existing
Definition 16.14 constrained exchange model. A separate two-good example has one
consumer, one firm, endowment (1,1), production (1,0) and consumption (2,1).
Only the first commodity trades: the subspace is nonzero and proper. Equilibrium,
nonnegative prices and constrained local insatiability are all explicitly proved.
This closes the optional all-at-once production exercise; it does not supply the
dynamic firm financing and equity model required by Problem 16.15.

## General firm-financing and initial-equity foundations

Problem 16.15 was reviewed with the specification on pp. 425–427. `FirmBooksClear`
requires legitimate trading in exogenous securities, nonnegative dividends, and
exact cash balance at each contingency. State-price valuation proves that dividends
and operations have identical present value. Under the existing completeness
dimension condition, every nonnegative schedule with that value can be financed;
in particular all dividends can be paid at an arbitrarily chosen terminal node.
Such a plan exists exactly when operating present value is nonnegative. No book-
clearing equation or transfer-space membership is taken as a substitute for
constructing the required legitimate financing portfolio.

Operating cash is the actual spot price times the production vector at each
node. Its state-price value equals the existing contingent-commodity valuation.
Dividing by the positive root state price gives the source's initial-contingency
profit objective; scaling all state prices leaves that objective unchanged.
Any two cleared financing plans for the same operations have the same dividend
value. Complete exogenous markets consolidate income-augmented household budgets,
so fixed-shareholder attainable consumption sets are unchanged by this financing
choice. For nonnegative initial shares, increasing operating value expands those
sets. These statements concern feasible budgets and do not assume utility maxima
exist or assert that every shareholder strictly gains.

`InitialEquity` treats the root's initial owners explicitly. Actual inherited
shares differ from the zero-initial-position convention in `Securities`.
Subtracting initial ownership yields a legitimate deviation portfolio exactly;
actual cash receipts equal baseline dividends plus its transfer. Initial shares
summing to one make supply-one clearing equivalent to zero-sum deviations.
Fair state prices make the value of legitimate equity cash receipts equal the
value of initial ownership. Adjoining any fairly priced security family to a
complete exogenous market preserves the transfer space exactly.

The concrete bond/Arrow witness has state prices (1,1/2,1/2) and operating cash
(-1,2,2). Financing holdings (-1,0) give dividends (0,1,1); holdings (-2,2)
give dividends (0,2,0). Every firm budget balances, dividends are nonnegative,
all portfolios are legitimate, and both dividend streams have value one.
Both corresponding equities have quote one and preserve market completeness.
These financing identities are extended to full production EPPPE certificates below.

The dynamic equilibrium correspondence, general-equilibrium financing invariance,
and subsequent-owner technology qualification are established below.

## Dynamic firms: allocation correspondence and specified financing plans

`ProductionEPPPE` gives the precise model requested by Problem 16.15. It uses
exactly the existing Chapter 14 economy, after the existing stamped-commodity
bijection: consumption domains, endowments, utilities, technologies and ownership
shares are retained. Firms maximize the source's root-normalized operating NPV.
They trade legitimately in exogenous securities, distribute nonnegative dividends,
and balance their books at every contingency. Households trade actual shares,
including inherited initial ownership. Goods clear with the Chapter 14 disposal
convention; financial portfolios sum to zero jointly across consumers and firms;
actual equity holdings sum to one. Equity trades at every nonterminal node and
is priced by the same state prices as the exogenous market. The present-value
quote formula follows from this pricing condition, rather than being an additional
unproved conclusion.

`FirmConsumerBudgets` proves the exact equivalence between the dynamic household
budget and the original Chapter 14 budget with endogenous firm-profit wealth.
Increasing firms' operating present values weakly expands all initial shareholders'
attainable consumption sets, using the economy's nonnegative shares. The claim is
about budget inclusion; it does not assert strict welfare gains or assume utility
maxima exist. `productionEPPPE_to_walrasian` then transports both household and firm
optimality and every goods-clearing condition.

For the reverse direction, local insatiability gives binding household budgets and
complementary slackness. Thus spot-value supply and demand balance node by node,
including when zero-price goods are disposed of. Any nonnegative dividend streams
with the correct operating present values can be chosen. The existing complete
transfer space supplies all required transfers; `zeroSum_preimages` chooses the
household and firm portfolios jointly, indexed by the disjoint union of both
populations, so their financial positions clear. Constant initial equity holdings
suffice, but household optimality is proved against all legitimate equity trades.
Terminal single-node payouts supply existence when zero production is feasible.
`productionEPPPE_allocation_iff` proves exact allocation correspondence at fixed
positive state prices and nonnegative spot prices. `problem_16_15_allocations`
starts from unrestricted Walrasian prices and the source's primitive consumer
assumptions, derives nonnegativity, and constructs the required spot prices.
Closedness of technologies is not needed for this conditional correspondence.

`productionEPPPE_modigliani_miller` retains any *specified* book-clearing financing
and dividend plans, not merely some replacement plans. Changed equity dividends
are repriced by their present values. The difference between two portfolios
financing the same books has zero transfer; assigning the aggregate difference
to one household restores joint clearing without changing its local budgets.
Spot prices, exogenous security prices, production and consumption are preserved.
Equity quotes and household holdings may change when the dividend stream changes.
This is the fixed-price general-equilibrium claim on p. 427, not a statement that
unrelated changes to primitives leave equilibrium prices unchanged.

The full witness has one consumer with endowment (2,2,2), strictly increasing linear
utility with weights (1,1/2,1/2), and sole ownership of a firm whose closed technology
contains inactivity and the plan (-1,2,2). That plan has value one and supports
consumption (1,4,4). The existing complete bond/Arrow market supports both literal
financing plans with dividends (0,1,1) and (0,2,0), including the exact specified
firm portfolios. Local insatiability, original Walrasian optimality, and the full
dynamic equilibrium certificates are proved.

The subsequent-owner qualification is made precise below; it is not inferred
from the allocation correspondence alone.

## Subsequent ownership and initial equity value

The publisher's [Student's Guide, SG-16.16–18](https://pup-assets.s3.amazonaws.com/public/resources/9780691155838/microeconomic-foundations-1-chap16guide.pdf#page=16)
was reviewed alongside Problem 16.15. `StateSeparableTechnology` is our precise
sufficient formulation: feasible continuations sharing the realized production
past can be spliced into the original plan while retaining unrealized branches.
Independent node technologies satisfy it. Under this condition, global profit
maximization implies continuation optimality. Preserving past financing fixes
inherited financial wealth; the existing subtree transfer identity then gives
the dividend-plus-equity value comparison, including an actual EPPPE wrapper.
Nonnegative current stakes and unchanged other wealth yield inclusion of the
consolidated continuation budgets, without any strict-preference claim.

The initial dividend plus equity quote equals normalized operating NPV.
`financed_equity_maximization_iff` proves equivalence of the two firm objectives,
including alternatives that cannot finance nonnegative dividends.

The counterexample's technology contains inactivity and plans (0,1,2), (0,2,0).
The first maximizes total value, but the second improves output after state one
occurs. Both preserve the realized past and clear books with zero financing and
nonnegative dividends. The technology fails the explicit splicing condition.
