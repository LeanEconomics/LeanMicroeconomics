# Source map: Auctions with interdependent values (Chapter 6)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapter 6 (pp. 85-104). Lean names are relative to `Krishna.InterdependentValues`
unless qualified. Departures from the book are in [corrections](corrections.md).

# Source map: Auctions with interdependent values (Chapter 6)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapter 6 (pp. 85-104). Lean names are relative to `Krishna.InterdependentValues` unless qualified. Departures from the book are in [corrections](corrections.md).

## Interdependent values, the winner's curse and affiliation (pp. 85-88)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 85 | each bidder has a signal in `[0, ω]`, and the value of the object to him is a function of all signals, nondecreasing in all of them | `SymmetricModel.val`, `sealedBidGame` |
| p. 85 | general values: `v_i(x) = E[V_i given X = x]` | `IsEffectiveValue`, `effectiveValue_exists`, `isEffectiveValue_self` |
| p. 86 | bidders are risk neutral, so `v_i(X)` can take the place of `V_i` | `claim_6_effective_value`, `claim_6_effective_value_auction` |
| p. 86 | `v_i(0) = 0` and finite expected values | fields `u_zero`, `u_int`, `u_int_slice` of `SymmetricModel` |
| p. 86 | private values as the extreme case `v_i(X) = X_i` | `sealedBidGame_private`, `indepValues_private` |
| p. 86 | pure common value; "mineral rights" model with signals that are independent given `V` | `proportionalLaw`, `proportionalLaw_eq`, `bayes_effectiveValue`; instances in Examples 6.1-6.3 and Problems 6.1, 6.3-6.5 |
| p. 86 | winner's curse: `E[V given X₁ = x, Y₁ < x] < E[V given X₁ = x]` | `SymmetricModel.claim_6_winners_curse` |
| p. 87 | the highest of several unbiased estimators overestimates the value | `claim_6_max_overestimates`, `claim_6_max_overestimates_strict` |
| p. 87 | the winner's curse increases with the number of bidders | `claim_6_max_grows`, `claim_6_curse_grows` |
| p. 87 | the winner's curse does not arise in equilibrium | `SymmetricModel.claim_6_winners_curse_firstPrice`, `SymmetricModel.claim_6_winners_curse_secondPrice` |
| p. 87 | the English and the second-price auction are not equivalent with interdependent values | `claim_6_nonequivalence` |
| p. 87 | they are equivalent with two bidders | `SymmetricModel.english_two_bidders` |
| p. 87 | exits are irrelevant with private values | `SymmetricModel.englishBid_private` |
| p. 88 | `X₁, Y₁, ..., Y_{N-1}` are affiliated if the signals are | `Krishna.Foundations.affiliated_orderStats_others` |
| p. 88, (6.1) | reverse hazard rate dominance of `G(y given x)` | `SymmetricModel.equation_6_1`, `SymmetricModel.equation_6_1_le`, `SymmetricModel.equation_6_1_ge` |
| p. 88, (6.2) | `E[γ(Y₁) given X₁ = x]` is nondecreasing in `x` | `SymmetricModel.equation_6_2` |

## 6.1 The symmetric model (pp. 88-89)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 88 | `v_i(X) = u(X_i, X_{-i})` with `u` symmetric in the last `N - 1` arguments; symmetric affiliated joint density on `[0, ω]^N` | `SymmetricModel`, `SymmetricModel.val`, `SymmetricModel.law`, `SymmetricModel.signals` |
| p. 88 | conditional distribution of the others' signals and of `Y₁` | `SymmetricModel.belief`, `SymmetricModel.integral_post`, `SymmetricModel.highestLaw`, `SymmetricModel.highestLaw_eq` |
| pp. 88-89, (6.3) | `v(x, y) = E[V₁ given X₁ = x, Y₁ = y]` | `SymmetricModel.IsReducedValue`, `SymmetricModel.reducedValue`, `SymmetricModel.integral_mul_highest` |
| p. 89 | `v` is nondecreasing in both arguments, `v(0, 0) = 0` | `SymmetricModel.isReducedValue_reducedValue` |
| p. 89 | `v` is strictly increasing in `x` (an assumption) | `SymmetricModel.claim_6_v_strict`, `SymmetricModel.StrictTogether`, `SymmetricModel.IsReducedValue.strictMonoOn_diag`; it fails in Example 6.1: `example_6_1_v_not_strict` |
| p. 89 | the independent model of Chapter 2 as a special case | `indepModel`, `claim_6_firstPrice_private` |

## 6.2 Second-price auctions (pp. 89-91)

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 6.1, p. 89 | `β^II(x) = v(x, x)` is a symmetric equilibrium | `SymmetricModel.proposition_6_1`, `SymmetricModel.proposition_6_1_strictOwn` |
| p. 89 (proof) | the expected profit of a bid | `SymmetricModel.secondPrice_interim` |
| p. 89 | with private values the strategy is weakly dominant | `Krishna.PrivateValues.proposition_2_1` |
| p. 90 | in general `β^II` is not dominant | `SymmetricModel.secondPrice_not_dominant`, `uniformAverage_regret` |
| p. 90 | uniqueness among increasing symmetric equilibria | `SymmetricModel.proposition_6_1_unique` |
| p. 90 | there may be asymmetric equilibria | not formalised here (the book defers it to Chapter 8) |
| Example 6.1, pp. 90-91 | three signals uniform on `[0, 2V]`: density, `E[V given X]`, conditional density of `V` | `example_6_1_density` |
| Example 6.1, p. 91 | `v(x, y)` and `β^II(x) = 2x / (2 + x)` | `mineralModel_value`, `example_6_1` |
| Figure 6.1, p. 90 | support of `V` given `X_i` | not formalised (illustration; the support given all signals is in `example_6_1_density`) |

## 6.3 English auctions (pp. 91-94)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 91-92 | rules: rising price, observed exits, no re-entry | `Krishna.PrivateValues.EnglishStrategy`, `Krishna.PrivateValues.englishRun`, `SymmetricModel.englishAuction` |
| p. 92, (6.4) | `β_N(x) = u(x, ..., x)` | `SymmetricModel.equation_6_4` |
| p. 92, (6.5) | `β_k(x, p_{k+1}, ..., p_N) = u(x, ..., x, x_{k+1}, ..., x_N)`, with signals inferred from the exits | `SymmetricModel.equation_6_5`, `SymmetricModel.inferredSignal`, `SymmetricModel.inferredSignal_eq` |
| p. 92 | the strategies are revealing | `SymmetricModel.OnPath.inferredSignal_eq`, `SymmetricModel.OnPath.step` |
| Proposition 6.2, p. 93 | (6.4)-(6.5) is an equilibrium | `SymmetricModel.proposition_6_2`, `SymmetricModel.proposition_6_2_model` |
| p. 93 (proof) | the winner pays `u(y₁, y₁, y₂, ..., y_{N-1})` | `SymmetricModel.rivalExit_englishBid`, `SymmetricModel.englishOutcome_englishBid` |
| p. 93 | the strategies do not depend on `f`; ex post equilibrium; no regret | `SymmetricModel.proposition_6_2`, `SymmetricModel.proposition_6_2_noRegret` |
| p. 93 | with three bidders the second-price equilibrium is not ex post | `SymmetricModel.secondPrice_regret`, `uniformAverage_regret`; with two it is: `SymmetricModel.secondPrice_noRegret_two` |
| p. 93 | the first-price equilibrium is not ex post | `SymmetricModel.firstPrice_regret` |

## 6.4 First-price auctions (pp. 94-97)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 94, (6.6) | differential equation for `β` | `SymmetricModel.equation_6_6` |
| p. 94 | `v(x, x) - β(x) ≥ 0`, `β(0) = 0` | `SymmetricModel.firstPriceBid_properties` |
| p. 94 | `β^I` is the solution with the boundary condition `β(0) = 0` | `SymmetricModel.equation_6_6_unique`, `SymmetricModel.firstPriceBid_eq_of_hasDerivAt` |
| p. 95, (6.7) | `L(y given x)` | `SymmetricModel.equation_6_7` |
| Proposition 6.3, pp. 94-96 | `β^I(x) = ∫₀ˣ v(y, y) dL(y given x)` is a symmetric equilibrium | `SymmetricModel.firstPriceBid`, `SymmetricModel.proposition_6_3` |
| p. 95 (proof) | `L` is a distribution function on `[0, x]`; stochastic dominance in `x` | `SymmetricModel.hazard_not_integrable`, `SymmetricModel.lossCdf_isDistribution` |
| pp. 95-96 (proof) | derivative of `Π(z, x)`; its maximum is at `z = x` | `SymmetricModel.mimicProfit_ae_hasDerivAt`, `SymmetricModel.mimicProfit_le` |
| p. 96 | independent signals: `L(y given x) = G(y) / G(x)`; Proposition 2.2 as a special case | `claim_6_lossCdf_independent`, `claim_6_firstPrice_independent`, `claim_6_firstPrice_private` |
| Example 6.2, p. 96, and Figure 6.2 | joint density of `S₁ + T` and `S₂ + T`, affiliation | `example_6_2_law`, `noiseData` |
| Example 6.2, pp. 96-97 | `2 / x`, `y² / x²`, `β^I(x) = 2x / 3` | `example_6_2` |

## 6.5 Revenue comparisons (pp. 97-101)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 97, (6.8) | `v(y, y) ≤ E[u(Y₁, Y₁, ..., Y_{N-1}) given X₁ = x, Y₁ = y]` | `SymmetricModel.equation_6_8` |
| Proposition 6.4, pp. 97-98 | English revenue ≥ second-price revenue | `SymmetricModel.proposition_6_4` |
| p. 98 | equality with private values, and with independent signals | `SymmetricModel.claim_6_equality_private`, `SymmetricModel.claim_6_equality_independent` |
| p. 98 (not in the text) | equality with two bidders | `SymmetricModel.claim_6_equality_two` |
| Proposition 6.5, pp. 98-99 | second-price revenue ≥ first-price revenue | `SymmetricModel.proposition_6_5` |
| p. 99, (6.9) | `K(y given x)` is a distribution function | `SymmetricModel.equation_6_9` |
| p. 99 | `K(y given x) ≤ L(y given x)` | `SymmetricModel.lowerCdf_le_lossCdf` |
| Example 6.3, pp. 99-100 | revenues `5/6` and `7/9` | `noisySignals_min_max`, `example_6_3` |
| Proposition 6.6, p. 100 | revenue ranking of the three auctions | `SymmetricModel.proposition_6_6` |
| pp. 100-101 | equilibrium bids in the first-price auction are below the expected value on winning | `SymmetricModel.firstPriceBid_le_lower`, `SymmetricModel.valueOnWinning_eq`, `SymmetricModel.claim_6_winners_curse_firstPrice` |
| p. 101 | the same for the expected price in the second-price auction | `SymmetricModel.claim_6_winners_curse_secondPrice` |

## 6.6 Efficiency (pp. 101-102)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 101 | efficient allocation | `IsEfficientAt` |
| Example 6.4, p. 101 | values `x₁/3 + 2x₂/3` and `2x₁/3 + x₂/3`: all three auctions are almost always inefficient | `example_6_4`, `example_6_4_instance` |
| p. 101, (6.10) | single crossing condition | `SymmetricModel.SingleCrossing` |
| p. 102 | in the symmetric case it reduces to `u₁ ≥ u_j` | false as an equivalence: `equation_6_10_reduction_false`; the condition is `SymmetricModel.OwnEffect` |
| p. 102 | line integral argument: values are ordered like signals | `SymmetricModel.OwnEffect.valuesOrdered`, `SymmetricModel.SingleCrossing.valuesOrdered` |
| Proposition 6.7, p. 102 | with single crossing the three symmetric equilibria are efficient | `SymmetricModel.proposition_6_7` |

## Problems (pp. 102-104)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 6.1, p. 102 | the printed set has area zero | `problem_6_1_printed_false` |
| Problem 6.1 (a), p. 103 | equilibrium strategies in both auctions | `problem_6_1_a` |
| Problem 6.1 (b), p. 103 | expected revenues `2/5` and `1/3` | `problem_6_1_b` |
| Problem 6.2, p. 103 | no monotonic pure strategy equilibrium without affiliation | `problem_6_2`, `triangleDensity_not_affiliated` |
| Problem 6.3 (a), p. 103 | bidding gap above the reserve price | `problem_6_3_a`, `problem_6_3_a_gap`, `problem_6_3_a_printed_false` |
| Problem 6.3 (b), p. 103 | optimal reserve price `3/10` | `gapRevenue_eq`, `problem_6_3_b` |
| Problem 6.4, p. 103 | Pareto common value: the printed strategy is an equilibrium | `problem_6_4_density`, `problem_6_4` |
| Problem 6.5, pp. 103-104 | discrete signals: the printed mixed strategy is an equilibrium | `discreteProb_facts`, `mixLaw_facts`, `mixStrategy_profit`, `problem_6_5` |
| Problem 6.5, p. 104 | there is no symmetric equilibrium in pure strategies | `problem_6_5_no_pure` |
| Chapter notes, p. 104 | literature | not formalised (historical) |
