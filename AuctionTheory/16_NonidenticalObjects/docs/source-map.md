# Source map: Nonidentical objects (Chapter 16)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapter 16 (pp. 227-238). Lean names are relative to `Krishna.NonidenticalObjects`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 16.1 The model

| Source | Claim | Lean |
| --- | --- | --- |
| p. 227 | Packages, value vectors with `x(∅) = 0` and monotone values, sets of value vectors that are closed, convex and contain `0` | `PackageValue`, `IsPackageValue`, `IsTypeSet`, `isTypeSet_all` |
| p. 227 | Allocations of the objects among the buyers | `IsAllocation`, `Allocation`, `ofAssign`, `allocationEquiv` |
| pp. 227-228 | Direct mechanisms, allocation probabilities, expected payments and payoffs, incentive compatibility | `DirectMechanism`, `allocProb`, `interimPay`, `interimPayoff`, `IsIC` |
| p. 228 | The expected payoff from a report is `q(z) · x - m(z)` | `interimPayoff_eq` |
| p. 228, (16.1) | `U(x) = U(0) + ∫₀¹ q(tx) · x dt`, with existence of the integral | `ray_envelope`, `equation_16_1` |
| p. 228, Prop. 16.1 | Payoff and payment functions are unique up to a constant given the allocation rule | `proposition_16_1` |
| p. 228 | Individual rationality | `IsIR` |
| p. 228, fn. 1 | Randomised allocation rules do not affect the results | `footnote_16_1_payoff`, `footnote_16_1`, `footnote_16_1_efficient` |

## 16.2 Efficient allocations

| Source | Claim | Lean |
| --- | --- | --- |
| p. 229 | Efficient allocations and efficient allocation rules exist | `IsEfficient`, `EfficientOn`, `exists_efficient`, `exists_efficient_rule`, `exists_measurable_rule` |
| p. 229, (16.2) | `W(x)` is the welfare from an efficient allocation | `maxWelfare`, `equation_16_2` |
| p. 229, (16.3) | The welfare of the other buyers | `othersWelfare` |
| p. 229, (16.4) | The VCG payment is the externality on the others | `vcgPay`, `equation_16_4` |
| p. 229 | Reporting `0` is equivalent to being absent | `claim_16_absent` |
| p. 229, (16.5) | The ex post payoff from a report, corrected | `equation_16_5`, `equation_16_5_truthful`, `equation_16_5_printed_false` |
| pp. 229-230 | Truth-telling is weakly dominant | `claim_16_dominant`, `vcg_strategyProof` |
| p. 230 | The VCG mechanism is incentive compatible | `claim_16_vcg_ic` |
| p. 230 | The equilibrium payoff is `W(x) - W(0, x⁻ⁱ)` | `equation_16_5_truthful`, `vcg_payoff_eq` |
| p. 230 | The payoff at `0` is `0`, and the VCG mechanism is individually rational | `claim_16_vcg_ir` |
| p. 230, Prop. 16.2 | The VCG mechanism maximises the expected payment of each buyer | `proposition_16_2`, `proposition_16_2_noTies`, `proposition_16_2_printed_false` |
| p. 230 | The VCG mechanism raises the highest revenue among efficient mechanisms | `proposition_16_2_revenue` |
| p. 230 | Instance of the hypotheses: independent uniform values of one object | `noTies_instance` |

## 16.3 Substitutes and complements

| Source | Claim | Lean |
| --- | --- | --- |
| p. 230 | Identical units: (16.6) says that marginal values decline | `claim_16_identical` |
| p. 230, (16.6) | Substitutes | `IsSubstitutes` |
| p. 230, (16.7) | Submodular functions, equivalent to (16.6) | `IsSubmodular`, `equation_16_7` |
| pp. 230-231 | Substitutes imply subadditivity | `claim_16_subadditive` |
| p. 231, (16.8) | Complements | `IsComplements` |
| p. 231, (16.9) | Supermodular functions, equivalent to (16.8) | `IsSupermodular`, `equation_16_9` |
| p. 231, fn. 2 | Supermodular functions are also called convex: terminology, not formalised | |
| p. 231 | Complements imply superadditivity | `claim_16_superadditive` |
| p. 231 | (16.6) and (16.8) together mean additive values | `claim_16_additive` |
| p. 231 | With additive values the marginal value of an object does not depend on the others | `claim_16_unrelated` |

## 16.4 Bundling

| Source | Claim | Lean |
| --- | --- | --- |
| p. 231 | Partitions into bundles, and the packages that are unions of bundles | `bundleValue`, `unbundle`, `IsBundled`, `isBundled_iff` |
| p. 231 | Bundling can lower welfare | `claim_16_bundling_inefficient`, `maxWelfare_bundle_le` |
| pp. 231-232 | The VCG mechanism for the bundles is constrained efficient | `claim_16_constrained_efficient` |
| p. 232, (16.10) | Constrained efficient welfare is at least `max{x¹(K), x²(K)}` | `equation_16_10` |
| p. 232 | The payments and the revenue with two buyers | `two_buyers_revenue` |
| p. 232 | A single bundle is sold as in a second-price auction | `claim_16_second_price`, `single_bundle_revenue` |
| p. 232, Prop. 16.3 | With two buyers the single bundle maximises revenue | `proposition_16_3`, `proposition_16_3_printed_false` |
| p. 232 | In particular it is at least as good as selling individually | `proposition_16_3_individually` |
| p. 232 | It is strictly better iff (16.10) is strict | `proposition_16_3_strict` |
| p. 232 | With three buyers bundling may not be advantageous for substitutes | `claim_16_three_buyers` |
| p. 233, Ex. 16.1 | Three buyers with complements: revenue 13 without and 12 with bundling | `example_16_1_complements`, `example_16_1_welfare`, `example_16_1` |
| p. 233, fn. 3 | Notation `x(ab)`: not formalised | |
| p. 233 | With two buyers, without one of them all objects go to the other | `two_buyers_absent` |
| p. 233 | With two buyers the advantage holds for all values | `proposition_16_3` |
| p. 233 | With three buyers it depends on the values | `claim_16_three_buyers` |

## 16.5 Some computational issues

| Source | Claim | Lean |
| --- | --- | --- |
| p. 233 | The size of a value vector is `2` to the power of the number of objects | `claim_16_size` |
| p. 234, (16.11)-(16.13) | The value of the integer program is `W(x)` | `objective`, `IsLPFeasible`, `IsIPFeasible`, `equation_16_11` |
| p. 234 | `θⁱ(S) = 1` means that `S` is allocated to buyer `i` | `allocVar`, `allocVar_eq_one`, `allocVar_feasible` |
| p. 234 | The number of variables is the number of buyers times the size of a value vector | `claim_16_size` |
| p. 234 | Allocation problems without buyer `i` are needed only for buyers who receive an object | `claim_16_empty_pays_zero`, `claim_16_absent` |
| p. 234 | The number of allocations grows exponentially with the number of objects | `claim_16_card_allocations` |
| p. 234 | NP-hardness and running times of algorithms: citations and remarks, not formalised | |
| p. 235 | Identical objects: only the numbers of units matter | `claim_16_identical_alloc` |
| p. 235 | Additive values: each object can be allocated independently | `welfare_additive`, `claim_16_additive_alloc` |
| p. 235 | Complements that are strictly superadditive only among adjacent objects | `IsAdjacentOnly`, `adjacentValue_spec` |
| p. 235 | For these the integer program can be solved as a linear program, corrected | `objective_le_maxWelfare`, `claim_16_linear_order`, `claim_16_linear_order_unique` |
| p. 235 | The solution of the linear program is automatically integral: false as printed | `claim_16_linear_order_printed_false` |
| p. 235 | Without the assumption the linear program can have a larger value | `claim_16_relaxation_gap` |
| p. 235 | Linear programs can be solved efficiently: a remark on algorithms, not formalised | |

## 16.6 Budget constraints

| Source | Claim | Lean |
| --- | --- | --- |
| p. 235 | Two sequential English auctions with complete information | `clockPay`, `secondPay`, `firstPay`, `IsDominantSecond`, `IsSequentialEq`, `salesRevenue` |
| pp. 235-236 | The table of values, and the budgets 13 and 11 | `salesValues`, `noBudgets`, `exBudgets` |
| p. 236 | No budgets: prices 8 and 3 and revenue 11, for `x¹(ab) = 17` | `claim_16_no_budgets` |
| p. 236 | The same with the printed `x¹(ab) = 16`: false, the revenue is 9 | `claim_16_no_budgets_printed_false`, `noBudgets_equilibrium` |
| p. 236 | In the second auction a bidder stays in until the minimum of residual budget and value | `claim_16_second_bid`, `claim_16_second_bid_top` |
| p. 236 | Up to the price 11 it is not in bidder 1's interest to drop out | `claim_16_stay_in`, `budgets_bidder_one` |
| p. 236 | With budgets: prices 11 and 2, overbidding by bidder 2 and revenue 13, for `x¹(ab) = 17` | `claim_16_budgets`, `budgets_exists` |
| p. 236 | The same with the printed `x¹(ab) = 16`: false, the revenue is 9 | `claim_16_budgets_printed_false` |
| p. 236 | With a single object there is no overbidding and budgets do not raise revenue | `claim_16_single_object` |

## Problems

| Source | Claim | Lean |
| --- | --- | --- |
| p. 237, Problem 16.1 a | Efficient allocation, and payments `0`, `ε`, `ε` | `problem_16_1_a` |
| p. 237, Problem 16.1 b | The revenue is `2ε` | `problem_16_1_b` |
| p. 237, Problem 16.2 a | Efficient allocation, and payments `0`, `0`, `20`, `0`, `0` | `problem_16_2_a`, `problem_16_2_a_literal` |
| p. 237, Problem 16.3 | (16.6) and (16.7) are equivalent | `problem_16_3` |
| pp. 237-238 | Chapter notes: references, not formalised | |
