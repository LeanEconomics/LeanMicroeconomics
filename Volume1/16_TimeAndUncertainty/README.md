# Time and Uncertainty

An independent Lean formalization of David M. Kreps, *Microeconomic Foundations I*,
Chapter 16, pp. 386–436. This is a partial checkpoint, **not a completed chapter**.
The [source map](docs/source-map.md) inventories all remaining results, examples and problems.

| Source | Checked result | Module |
| --- | --- | --- |
| Problem 16.15, pp. 425–427, 436 | Proved: full allocation correspondence, initial-owner budgets, joint clearing, endogenous equity quotes, financing/dividend invariance, and subsequent-owner value/budget comparisons under an explicit technology condition. Concrete productive witnesses and a counterexample without that condition. | `FirmConsumerBudgets`, `ProductionEquilibriumCorrespondence`, `ProductionEquilibriumExample`, `SubsequentOwners`, `SubsequentOwnersExample` |
| Problem 16.8, pp. 433–434 | Proved: simultaneous generic block-minor rank, almost-sure dynamic completeness and financial implementation, literal i.i.d./uniform laws, the sharp security-count bound, and real-dividend implementation for each fixed Walrasian equilibrium. | `PolynomialNull`, `GenericMatrixRank`, `TerminalDividendMarkets`, `GenericFinancialMarkets`, `SecurityCurrencyChange`, `GenericRealMarkets` |
| Problem 16.9(a–d), pp. 434–435 | Proved: the literal seven-node economy has a unique Walrasian allocation and normalized prices, exact financial and real-dividend equilibria, and an explicit different incomplete-market equilibrium in part (d). | `SevenLogEconomy`, `SevenSecurities`, `SevenDynamicEquilibria` |
| Problem 16.16, p. 436 | Proved: exact debt-financed productive equilibria with positive equity and dividends, unanimous preference for disposal, profit comparison, full Walrasian benchmark, explicit utility bounds and later shareholder conflict. | `FinancedEquity`, `ProductiveAliceBob`, `ProductiveWelfare` |
| Problem 16.11, pp. 435–436 | Proved: viability iff full-support martingale probabilities; uniqueness iff completeness under viability; original-state conditional means, Mathlib probability bridge, and complete/incomplete/boundary examples. | `TreeConditioning`, `MartingalePricing`, `MartingaleInformation`, `MartingaleExamples` |
| Problem 16.10, p. 435 | Proved: the literal primary/call family with arbitrary state labels and positive terminal payments gives full dynamic completeness; a viable boundary example disproves the zero-payment relaxation. | `TerminalSpanning`, `CallOptions` |
| §16.1; Figure 16.1, pp. 386–388 | Proved: tagged contingencies, refinement and ancestors; the literal five-date, sixteen-state tree has 33 quotient contingencies. | `Information`, `InformationTree`, `Figure16` |
| Delayed production and storage, pp. 389–391 | Proved: input/output timing, state-dependent yields, three-period storage costs and exact spoilage; formalized the no-breach assumption on realized paths. | `DelayedProduction` |
| Hypothetical preferences, pp. 401–402 | Proved: the literal utility is continuous, strictly increasing and concave; exact marginal utilities, existence of conditional demand and its weak comparative statics, preference reversal and incompatibility with expected-utility path rankings. | `HypotheticalPreferences`, `HypotheticalDemand`, `ExpectedDynamicChoice` |
| Proposition 16.2, p. 391 | Proved: all four conclusions in the full production economy, using the existing Chapters 14–15 ownership, wealth, profit-maximization and welfare definitions; prices begin unrestricted. | `StampedProduction`, `ProductionWelfare`, `GeneralEquilibrium` |
| Definition 16.3; Proposition 16.4, pp. 393–398 | Proved: exact wheat-futures budgets, positive wheat/futures prices, both allocation conversions and market-clearing positions; independent future spot rescaling. | `FuturesBudgets`, `FuturesEquilibria` |
| Problem 16.1(a–c), p. 432 | Proved: production-equilibrium consequences, nonnegative spot prices from unrestricted dynamic optimality, positive wheat spot prices, and positive futures prices. | `StampedProduction`, `DynamicPriceSigns`, `FuturesEquilibria` |
| Problem 16.2(a–c), p. 432 | Proved: the assumptions have a strict implication, witnessed by a regular corn-only consumer; monetary claims give the allocation correspondence under the weaker assumption. | `InsatiabilityExamples`, `CashClaims` |
| Problem 16.3, p. 433 | Proved: expected utility is globally insatiable at every contingency exactly when every state has positive probability and the common path utility is insatiable at every date. | `ExpectedUtility`, `ExpectedInsatiability` |
| Problem 16.7, p. 433 | Proved: the exact number of independent immediate-successor dividend patterns gives complete markets at every viable price system. | `LocalDividendBasis` |
| Monetary rescaling, pp. 398–400 | Proved: independent positive currency changes preserve budgets, allocations and equilibrium, with explicit transformed claim prices and holdings. | `MonetaryRescaling` |
| Definitions 16.6–16.7, pp. 404–406 | Formalized: ex-dividend cash flows, legitimate portfolios, EPPPE, arbitrage and economic viability. | `FinancialMarkets`, `DynamicEconomy`, `Viability` |
| Proposition 16.8(a), p. 406 | Proved: attainable transfers form a linear subspace. | `FinancialMarkets` |
| Proposition 16.8(b), pp. 406–407 | Proved: viability, no arbitrage and strictly positive state prices are equivalent; the supporting economy is constructed. | `StatePrices`, `DynamicEconomy`, `Viability` |
| Proposition 16.8(c), pp. 407–408 | Proved: positive prices span the annihilator, have dimension `N − dim M`, and characterize attainable transfers. | `PricingCone`, `CompleteMarkets` |
| Proposition 16.9, pp. 408–409 | Proved: completeness gives the consolidated budget and converts EPPPE into Walrasian equilibrium. | `CompleteMarkets`, `DynamicEconomy`, `EquilibriumConsequences` |
| Lemma 16.10, p. 411 | Proved: root-to-node unit transfers with negative root cost characterize completeness. | `CompleteMarkets`, `EquilibriumConsequences` |
| Lemma 16.11; Problem 16.5, pp. 411–412, 433 | Proved: viable prices equal discounted future dividends; the converse price construction is viable; positivity is exactly a positive future payout. | `PresentValue`, `SecurityPricing` |
| Proposition 16.12, pp. 412–413 | Proved: EPPPE and Walrasian consumption allocations coincide, with prices and market-clearing portfolios constructed from the primitive assumptions. | `ReverseEquilibrium`, `CompleteEquivalence` |
| Proposition 16.13, pp. 414–416 | Proved: the number of immediate successors cannot exceed the number of securities with a positive future dividend; trading extension, liquidation and successor rank are derived. | `SubtreeCashFlows`, `SuccessorRank` |
| §16.5, pp. 418–420 | Proved: normalized wheat-dividend budgets and full complete-market allocation correspondence, using contingent wheat prices as state prices. | `RealDividends` |
| Table 16.1, p. 415 | Proved: every entry is calculated from the literal tree, with maxima over the sixteen realized state histories. | `MarketCounts` |
| Assumption 16.5; claim constructions, pp. 403–404, 413–414 | Proved: all primitive restrictions for literal full, state-based, rolling and fixed-date debt structures; all three claim families are complete at every viable quote vector. | `SecuritiesAssumptions`, `FullClaims`, `RollingClaims`, `StateClaims`, `DebtExamples` |
| Problem 16.12, pp. 417–418, 436 | Proved: arbitrary positive full-claim prices support the original consumption allocation, with explicit spots, portfolios and a general EPPPE bridge. | `PriceIndeterminacy`, `FullClaims` |
| Definition 16.14; Proposition 16.15, pp. 422–423 | Proved: constrained Walrasian equilibrium is constrained Pareto efficient. | `ConstrainedWelfare` |
| Alice–Bob example; Table 16.2, pp. 427–430 | Proved: exact shutdown and destructive-plan equilibria, complete-market benchmark, all table entries with explicit numerical bounds, primitive consumer assumptions, market completion, unanimous welfare improvement and later shareholder conflict. | `EquityExchange`, `AliceBob`, `AliceBobWelfare`, `AliceBobNumerics`, `AliceBobRegularity`, `EquityCompleteness` |
| Problem 16.4, p. 433 | Proved: an explicit regular economy has a slack contingency budget; local insatiability separately at a node forces its budget to bind. | `BudgetSlack` |
| Problem 16.13, p. 436 | Proved: constrained welfare with exchange and firms, original Chapter 14 ownership and production, exact full-subspace/no-firm equivalences, and a productive equilibrium in a proper subspace. | `ConstrainedWelfare`, `ConstrainedProduction`, `ConstrainedProductionExample` |

The Lake package and library are `TimeAndUncertainty`, and the namespace is
`Kreps.TimeAndUncertainty`. Only the outer directory carries the chapter number.
Lean and Mathlib remain pinned to 4.34.0, with the same transitive pins as Chapters 1–15.
This package has no Lake dependency on another chapter. The financial and subspace proofs use Mathlib directly. The production wrapper reuses
attributed Chapter 14 economy/price modules and selected Chapter 15 welfare results,
with exact source revisions recorded in `THIRD_PARTY_NOTICES.md`.

## Library map

| Module | Purpose |
| --- | --- |
| `SubsequentOwners`, `SubsequentOwnersExample` | Initial equity/operating-profit objective equivalence; precise technology qualification, preserved past financing, continuation equity value and nonnegative-owner budget inclusion; counterexample without the condition. |
| `FirmConsumerBudgets`, `ProductionEquilibrium`, `ProductionEquilibriumCorrespondence`, `ProductionEquilibriumExample` | Exact initial-owner budgets; dynamic production equilibrium; both allocation directions; arbitrary specified financing/dividend plans; two full productive witnesses. |
| `FirmFinancing`, `InitialEquity`, `FirmFinancingExample` | Exact book-clearing financing, dividend-value/budget invariance, initial ownership and supply-one accounting, redundant equity, and concrete financing witnesses. |
| `ConstrainedProduction`, `ConstrainedProductionExample` | Constrained welfare with original production/ownership primitives, exact equilibrium equivalences and a concrete productive witness in a nonzero proper subspace. |
| `PolynomialNull`, `GenericMatrixRank` | Polynomial null sets under independent real draws and simultaneous full rank of all block-sum minors. |
| `TerminalDividendMarkets`, `GenericFinancialMarkets` | Local successor rank gives full dynamic completeness; literal random-dividend assumptions implement Walrasian allocations almost surely. |
| `SecurityCurrencyChange`, `GenericRealMarkets` | Exact currency-change identities and generic real-dividend implementation at normalized wheat spot prices. |
| `GeneralEquilibrium/LogExchangeDemand`, `SevenLogEconomy`, `SevenSecurities`, `SevenDynamicEquilibria` | Attributed logarithmic demands and the literal seven-node economy, with exact unique Walrasian allocation and all financial/real-dividend EPPPE certificates. |
| `FinancedEquity`, `ProductiveAliceBob`, `ProductiveWelfare` | Explicit firm financing and Problem 16.16, with positive dividends, exact equilibria, full production benchmark and shareholder welfare/incentives. |
| `TreeConditioning`, `MartingalePricing`, `MartingaleInformation`, `MartingaleExamples` | Finite conditional means, Problem 16.11 with full support, original-state and Mathlib probability bridges, and explicit market witnesses. |
| `TerminalSpanning`, `CallOptions` | Proves Problem 16.10 for the literal primary/call family, arbitrary labels and positive terminal payments; derives dynamic completeness and verifies the zero-payment boundary counterexample. |
| `StateClaims`, `InformationStateClaims` | State-based completeness, explicit viability and exact original-state indexing/trading bridges. |
| `DebtExamples` | Issue-only, retradable and subtree-specific fixed-date debt constructions with primitive restrictions. |
| `HypotheticalPreferences`, `HypotheticalDemand` | Literal utility, regularity, marginal formulas and actual spot-demand comparative statics. |
| `ExpectedDynamicChoice` | Realized-path conditional ranking, independence from unrealized plans and an ordinal nonseparability proof. |
| `DelayedProduction` | Delayed and random production, storage costs/spoilage, scalable technologies and fulfillment on realized paths. |
| `ShiftedLogUtility` | Global logarithmic supporting inequality, optimality certificates and boundary-safe consumer regularity. |
| `EquityExchange`, `EquityCompleteness` | Exact initial equity wealth, zero-supply savings, unit-supply equity and derived consolidated budgets. |
| `AliceBob`, `AliceBobWelfare`, `AliceBobRegularity` | Literal equilibria, production set, all maintained consumer hypotheses, welfare and shareholder incentives. |
| `LogarithmBounds`, `AliceBobNumerics` | Rational series certificates for every printed Table 16.2 numerical entry. |
| `MonetaryRescaling` | Independent positive currency rescaling and explicit price/portfolio formulas. |
| `ExpectedUtility`, `ExpectedInsatiability` | State paths, cell probabilities and the exact expected-utility insatiability characterization. |
| `LocalDividendBasis` | Primitive dividend independence, actual edge-claim portfolios and completeness. |
| `FuturesBudgets`, `FuturesEquilibria` | Literal wheat-futures budgets, positive prices, equilibrium correspondence and spot rescaling. |
| `CashClaims` | Monetary claims, primitive budget equivalence and exact clearing portfolios under weaker insatiability. |
| `RealDividends` | Wheat dividend valuation, normalized budgets and complete-market equilibrium correspondence. |
| `InsatiabilityExamples` | A regular corn-only consumer separating Assumptions 16.1 and 16.1'. |
| `Figure16`, `MarketCounts` | Exact information partitions, node counts and all computed Table 16.1 entries. |
| `ExchangeWelfare` | Primitive unrestricted price signs, budget exhaustion and exchange Pareto efficiency. |
| `PriceIndeterminacy`, `FullClaims` | Arbitrary claim prices, literal securities, budget/equilibrium bridges and completeness. |
| `TreeTransfers`, `RollingClaims` | Buy-and-hold cash flows, chained edge transfers, rolling-claim completeness and viability witness. |
| `SecuritiesAssumptions` | Assumption 16.5 and its proof for the literal full and rolling claim structures. |
| `SubtreeCashFlows`, `SuccessorRank` | Trading extension, subtree liquidation identity and the primitive nondefunct-security lower bound. |
| `GeneralEquilibrium/Basic`, `GeneralEquilibrium/PriceProperties` | Attributed whole-file Chapter 14 economy and price-property prerequisites. |
| `ProductionWelfare`, `StampedProduction` | Selected Chapter 15 welfare proof and the exact contingency-coordinate production wrapper. |
| `DynamicPriceSigns` | Local price-sign arguments with arbitrary available wealth, and unrestricted EPPPE wrappers. |
| `Information` | Information partitions as equivalence relations, quotient cells and date tags. |
| `EventTree`, `InformationTree` | Finite predecessor trees derived from information partitions and ancestral-chain proofs. |
| `PresentValue`, `SecurityPricing` | Cash-flow telescoping, buy-and-hold plans, exact pricing formula and viable price construction. |
| `ReverseEquilibrium`, `CompleteEquivalence` | Walrasian budget exhaustion, zero-sum portfolio choices and full complete-market equivalence. |
| `FinancialMarkets` | Legitimate portfolios, transfer linear map and attainable subspace. |
| `StatePrices` | Compact-simplex separation and strictly positive pricing vectors. |
| `CompleteMarkets` | Dimension criterion, consolidated budgets and explicit Arrow transfers. |
| `PricingCone` | Positive-cone span, dual-annihilator equivalence and exact dimension. |
| `DynamicEconomy` | Full EPPPE definition and arbitrage exclusion from consumer optimality. |
| `Viability` | Maintained consumer assumptions and the constructive supporting economy. |
| `EquilibriumConsequences` | Walrasian conversion, exact Lemma 16.10 and wheat normalization. |
| `ConstrainedWelfare` | Constrained local insatiability and the first constrained welfare theorem. |
| `BudgetSlack` | The explicit counterexample and sufficient condition in Problem 16.4. |

Local-insatiability definitions use the finite coordinate space's standard metric.
The strict- and weak-radius conventions are proved equivalent; the property is topological,
so choosing an equivalent finite-dimensional norm does not change it. Cone dimension is
explicitly the dimension of its linear span. The financial results permit arbitrary finite
predecessor/trading data; in particular they apply to the book's finite information trees.
The event-tree primitives are constructed from the information partitions; compatibility
with financial-market predecessors is an explicit equality. Cash-flow identities and
market-clearing portfolio choices are proved from these primitives.

## Verification

Run from this directory:

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```

The unchanged verifier checks every library module against `proof-manifest.json`, recompiles
the entire source in a fresh Lean file, and audits each declaration's transitive axioms.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed. A verification record checks
one source snapshot; it does not establish textbook completeness.

Current verified counts and exact source hashes are recorded in
`verification/verification.json`.
The observed checks are recorded in `verification/verification.json`.
