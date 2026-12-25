# BorgersBayesianExamples

A Lean formalisation of Chapter 3 of Tilman Börgers, *An Introduction to the Theory of Mechanism
Design* (2015): agents with independent types and the interim characterisation of incentive
compatibility; revenue-maximising and welfare-maximising auctions; ex ante and ex post budget
balance; the impossibility of the first best for public goods and bilateral trade (Myerson and
Satterthwaite); second-best and profit-maximising mechanisms, with a proof that the multiplier
exists; and Problems (a)-(d).

The library has **665 theorems** (913 declarations). It depends on Mathlib, `../01_Screening`,
`../../MicroeconomicTheory/23_MechanismDesign` and `../../AuctionTheory/05_MechanismDesign`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [InterimMechanism](BorgersBayesianExamples/InterimMechanism.lean) | 60 | Direct mechanisms for several agents with independent types, interim expectations (3.1)-(3.2), Definitions 3.1-3.3, Lemmas 3.1-3.5, Propositions 3.2-3.3, revenue equivalence |
| [RevenueMaximization](BorgersBayesianExamples/RevenueMaximization.lean) | 36 | Feasible auctions, (3.3)-(3.7), Assumption 3.1, Proposition 3.4: all revenue-maximising auctions |
| [WelfareMaximization](BorgersBayesianExamples/WelfareMaximization.lean) | 15 | Proposition 3.5: all welfare-maximising auctions; refutation of the printed "only if" part |
| [StandardAuctions](BorgersBayesianExamples/StandardAuctions.lean) | 37 | Auctions as direct mechanisms, probability that the highest type wins, reserve price `ψ⁻¹(0)`, the second-price auction |
| [BayesianRevelation](BorgersBayesianExamples/BayesianRevelation.lean) | 19 | Proposition 3.1 for arbitrary mechanisms and mixed strategies, the example of p. 33, other equilibria of the direct mechanism |
| [PaymentRules](BorgersBayesianExamples/PaymentRules.lean) | 3 | Different payment rules with the same interim payments, revenue equivalence for indirect mechanisms |
| [FirstPriceAuction](BorgersBayesianExamples/FirstPriceAuction.lean) | 28 | Equilibrium of the first-price auction with a reserve price, its optimality, revenue equivalence with the second-price auction |
| [AllPayAuction](BorgersBayesianExamples/AllPayAuction.lean) | 14 | Problem 3.6 (a): the all-pay auction |
| [ThresholdAuction](BorgersBayesianExamples/ThresholdAuction.lean) | 6 | Auctions with personal prices, in which truth telling is dominant |
| [UniformExample](BorgersBayesianExamples/UniformExample.lean) | 10 | Example 3.1 |
| [AsymmetricExample](BorgersBayesianExamples/AsymmetricExample.lean) | 29 | Example 3.2, Figure 3.1, and an auction with a handicap for Problem 3.6 (d) |
| [BudgetBalance](BorgersBayesianExamples/BudgetBalance.lean) | 19 | Ex ante and ex post budget balance for a general cost; Definitions 3.5-3.7, Proposition 3.6 |
| [SecondBest](BorgersBayesianExamples/SecondBest.lean) | 15 | Maximising an expected value under one expected constraint: Kuhn-Tucker conditions, multiplier, optimal rule |
| [PublicGoods](BorgersBayesianExamples/PublicGoods.lean) | 26 | Public goods: Definition 3.4, welfare, budget surplus (3.20), first best, exact budget balance |
| [PublicPivot](BorgersBayesianExamples/PublicPivot.lean) | 31 | Pivot mechanism, Lemmas 3.6-3.8, Proposition 3.7, Problem (b) for the public good |
| [PublicSecondBest](BorgersBayesianExamples/PublicSecondBest.lean) | 29 | The rule (3.34), regularity, the corrected Kuhn-Tucker conditions, existence of the multiplier |
| [PublicOptimal](BorgersBayesianExamples/PublicOptimal.lean) | 20 | Propositions 3.8 and 3.9: second best and profit maximising mechanisms for a public good |
| [PublicExample](BorgersBayesianExamples/PublicExample.lean) | 44 | Example 3.3, Propositions 3.10 and 3.11, Figure 3.2 |
| [PublicImplementation](BorgersBayesianExamples/PublicImplementation.lean) | 16 | Problems (c) and (d) for the public good: explicit payments and simple games |
| [TradeMechanism](BorgersBayesianExamples/TradeMechanism.lean) | 64 | Section 3.4.2: trade mechanisms, incentive compatibility and individual rationality of seller and buyer, expected transfers, ex ante and ex post budget balance, implementable trading rules |
| [TradeImpossibility](BorgersBayesianExamples/TradeImpossibility.lean) | 37 | First-best trade, posted prices, the pivot mechanism, Lemmas 3.9-3.11, Proposition 3.12 (Myerson-Satterthwaite), Problem (b) for trade |
| [TradeSecondBest](BorgersBayesianExamples/TradeSecondBest.lean) | 38 | Assumption 3.3, the multiplier, Proposition 3.13 with existence and uniqueness, refutation of the printed "only if" |
| [TradeProfit](BorgersBayesianExamples/TradeProfit.lean) | 17 | Proposition 3.14: the profit-maximising intermediary, exact characterisation, comparison with the second best |
| [TradeTies](BorgersBayesianExamples/TradeTies.lean) | 12 | Regular distributions for which two profit-maximising rules differ with probability 1/9 |
| [TradeUniform](BorgersBayesianExamples/TradeUniform.lean) | 28 | Example 3.4, Propositions 3.15 and 3.16, probabilities of trade, gains and profit |
| [TradeImplementation](BorgersBayesianExamples/TradeImplementation.lean) | 12 | Problems (c) and (d) for trade: a linear price rule, the double auction, a posted price with a commission |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
