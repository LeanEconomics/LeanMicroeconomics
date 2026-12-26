# Source map: Bayesian mechanism design: examples (Chapter 3)

Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015), Chapter 3 (pp. 31-75). Lean names are relative to `Borgers.BayesianExamples`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 3.1 Introduction (p. 31)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 31 | Aims of the chapter; Bayesian against dominant strategy mechanisms | not formalised (verbal) |

## Section 3.2.1 Setup (pp. 31-32)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 32 | Utilities `θ_i - t_i` and `-t_i`; the seller gets `∑ t_i` | `DirectMechanism.expectedUtility`, `DirectMechanism.revenue` |
| p. 32 | Independent types with distributions `F_i` and densities `f_i > 0` on an interval; common knowledge of `F` | `prior`, `env`, `IsProfile` with `MWG.MechanismDesign.TypeDensity` (project on MWG, Chapter 23); the intervals may differ; `0 ≤ lo_i` is assumed only where it is used |
| p. 32 | Meaning of independence, common prior and private values | not formalised (verbal); under independence the interim expectation is `integral_prior_eq_interim` |

## Section 3.2.2 Mechanisms, direct mechanisms, and the revelation principle (pp. 33-36)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 33 | Example: a fixed price and a random choice among the buyers who accept it | `postedPrice`, `postedPrice_equilibrium`, `postedPrice_direct` |
| p. 33 | A mechanism is a game among the buyers whose terminal histories carry probability distributions over `{0, 1, …, N} × ℝ^N` | `Outcome`, `Outcome.win`, `Outcome.pay`, `Outcome.sum_win`, `IndirectMechanism` (strategic form; the book gives no formal definition) |
| p. 33 | The seller commits to a strategy and can be left out of the game | not formalised (verbal) |
| p. 33 | Bayesian Nash equilibrium of the game | `MixedStrategies`, `IndirectMechanism.IsBayesianEquilibrium`, `IndirectMechanism.IsRegularPlay`; pure strategies: `Krishna.MechanismDesign.Mechanism.IsEquilibrium` |
| p. 33 | The seller picks the equilibrium; participation is voluntary | selection is verbal; participation is the hypothesis of the individual rationality part of `proposition_3_1` |
| Definition 3.1, p. 34 | Direct mechanism, the set `Δ` | `DirectMechanism`, `Krishna.MechanismDesign.saleAlloc` |
| p. 34 | Deterministic payments are no loss of generality | `proposition_3_1` (random transfers are replaced by their expectations) |
| Proposition 3.1, pp. 34-35 | Revelation principle | `proposition_3_1` (mixed strategies), `proposition_3_1_pure` |
| p. 35 | The direct mechanism may have other equilibria, not equivalent to any equilibrium of the original mechanism | `claim_3_2_other_equilibria` |
| (3.1), p. 35 | `Q_i(θ_i)` | `interimAlloc`, `DirectMechanism.Q`; as printed, over the other types only: `interimAlloc_eq_others` |
| (3.2), p. 36 | `T_i(θ_i)` | `DirectMechanism.T`; as printed: `interimAlloc_eq_others` applied to `t` |
| Endnote 1 (p. 36) | Existence of the conditional expectations is ignored | made explicit: `IsAdmissibleRule`, `DirectMechanism.IsAdmissible`, `IsAdmissibleRule.integrable_interim`, `DirectMechanism.integral_t_eq_interim` |
| p. 36 | `U_i(θ_i) = θ_i Q_i(θ_i) - T_i(θ_i)` | `DirectMechanism.U`, `DirectMechanism.expectedUtility_eq` |
| Definition 3.2, p. 36 | Incentive compatibility: truth telling is a Bayesian Nash equilibrium | `DirectMechanism.IsIC`, `DirectMechanism.isIC_iff_forall`, `DirectMechanism.isIC_iff_equilibrium` |
| Definition 3.3, p. 36 | Individual rationality | `DirectMechanism.IsIR`, `DirectMechanism.isIR_iff_forall` |
| p. 36 | The terms interim, ex ante and ex post | not formalised (terminology) |

## Section 3.2.3 Characterizing incentive compatibility and individual rationality (pp. 37-39)

| Source | Claim | Lean |
| --- | --- | --- |
| Lemma 3.1, p. 37 | `Q_i` is increasing | `DirectMechanism.lemma_3_1` |
| Lemma 3.2, p. 37 | `U_i` is increasing and convex, `U_i' = Q_i` | `DirectMechanism.lemma_3_2` |
| Lemma 3.3, p. 37 | Payoff equivalence | `DirectMechanism.lemma_3_3` |
| Lemma 3.4, p. 37 | Revenue equivalence | `DirectMechanism.lemma_3_4` |
| p. 37 | Different `t_i` can lead to the same `T_i` | `claim_3_2_payments_not_unique` |
| pp. 37-38 | Revenue equivalence for equilibria of two indirect mechanisms | `claim_3_2_revenue_equivalence_indirect`, `DirectMechanism.revenue_equivalence` |
| p. 38 | In the second-price auction it is weakly dominant, and hence an equilibrium, to bid the true value | `claim_3_2_second_price_dominant`, `secondPrice_isEquilibrium` |
| p. 38 | The first-price auction with symmetric buyers has an equilibrium in strictly increasing strategies (Krishna, Proposition 2.2) | `firstPriceBid`, `firstPrice_isEquilibrium`, `firstPriceBid_strictMono` |
| p. 38 | The first- and the second-price auction with minimum bid 0 have the same `Q_i`, `T_i(lo) = 0`, and the same expected revenue | `claim_3_2_revenue_equivalence` |
| Proposition 3.2, p. 38 | Incentive compatible iff `Q_i` increasing and the payment formula | `DirectMechanism.proposition_3_2`, `DirectMechanism.isIC_iff_utility` |
| pp. 38-39 | `q` with increasing `Q_i` and `T_i(lo)` can be chosen freely; they determine expected revenue | `claim_3_2_choice_of_payments`, `canonical`, `canonical_isIC` |
| Proposition 3.3, p. 39 | Individually rational iff `T_i(lo) ≤ lo Q_i(lo)` | `DirectMechanism.proposition_3_3` |

## Section 3.2.4 Expected revenue maximization (pp. 39-42)

| Source | Claim | Lean |
| --- | --- | --- |
| Lemma 3.5, p. 39 | In an optimal mechanism `T_i(lo) = lo Q_i(lo)` | `lemma_3_5_auction`, `DirectMechanism.lemma_3_5` |
| (3.3), p. 39 | `T_i(θ_i) = θ_i Q_i(θ_i) - ∫ Q_i` | `equation_3_3` |
| p. 39 | Revenue depends on the `Q_i` only | `DirectMechanism.revenue_eq_interim`, `equation_3_5` |
| p. 39 | The choice set has many extreme points | not formalised (motivation) |
| (3.4), (3.5), p. 40 | Expected revenue from buyer `i`, and in total | `equation_3_4`, `equation_3_5`; without the assumption `U_i(lo) = 0`: `DirectMechanism.expected_payment_virtualValue`, `DirectMechanism.revenue_eq` |
| (3.6), p. 40 | Virtual valuation `ψ_i` | `equation_3_6` (`MWG.MechanismDesign.TypeDensity.virtualValue`) |
| (3.7), p. 40 | The optimal rule without the monotonicity constraint | `revenueRule`, `winnerRule_pointwise`, `winnerRule_optimal` |
| p. 40 | Ties have probability zero | `claim_3_2_ties_null` |
| Assumption 3.1, pp. 40-41 | `ψ_i` strictly increasing | `Assumption31`; the weaker `IsRegular` suffices; instance `example_3_1_assumption` |
| p. 41 | Under Assumption 3.1 the rule (3.7) has increasing `Q_i` | `claim_3_2_monotone` |
| Proposition 3.4, p. 41 | Optimal mechanisms (Myerson) | `proposition_3_4` (as printed), `proposition_3_4_exists`, `proposition_3_4_iff` (all optimal mechanisms) |
| p. 41 | The transfers `t_i(θ) = T_i(θ_i)` do | `claim_3_2_transfers` |
| p. 41 | The good goes to the highest virtual valuation, if this is at least zero | `revenueRule`, `proposition_3_4_iff` |
| p. 41 | Symmetric buyers: the good goes to the highest value, if it is sold | `claim_3_2_symmetric`, `reserveRule_ae_eq` |
| p. 41 | Asymmetric buyers: the good may go to a buyer without the highest value | `example_3_2_inefficient` |
| pp. 41-42 | Symmetric buyers: the first- and the second-price auction with minimum bid `ψ⁻¹(0)` are optimal | `claim_3_2_first_price_revenue`, `claim_3_2_second_price_revenue`; `IsReserveType`, `isReserveType_of_zero`, `exists_isReserveType` |

## Section 3.2.5 Welfare maximization (pp. 42-43)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.8), p. 42 | Expected welfare `E[∑ q_i(θ) θ_i]` | `DirectMechanism.welfare`, `IsWelfareOptimal` |
| p. 42 | Giving the good to the highest value maximises welfare, and the `Q_i` are increasing | `welfareRule`, `welfare_bound`, `claim_3_2_welfare_monotone` |
| Proposition 3.5, p. 42 | Welfare-maximising mechanisms | `proposition_3_5` (corrected), `proposition_3_5_sufficient`, `proposition_3_5_exists`, `proposition_3_5_printed_false` |
| p. 43 | No difference between the two rules for symmetric buyers, except that the seller may keep the good | `claim_3_2_symmetric`, `reserveRule_ae_eq` |
| p. 43 | Asymmetric buyers: the revenue-maximising mechanism can be inefficient | `example_3_2_inefficient` |
| p. 43 | The revenue-maximising mechanism sometimes does not sell the good, the welfare-maximising one always does | `example_3_1_not_sold`, `claim_3_2_welfare_sells` |
| p. 43 | Monopolists make goods artificially scarce | not formalised (interpretation) |
| p. 43 | The second-price auction with reserve price zero is incentive compatible, individually rational and maximises welfare | `secondPrice_isFeasible`, `claim_3_2_second_price_welfare` (asymmetric buyers too); first-price with symmetric buyers: `claim_3_2_first_price_welfare` |

## Section 3.2.6 Numerical examples (pp. 43-45)

| Source | Claim | Lean |
| --- | --- | --- |
| Example 3.1, p. 43 | Two uniform distributions on `[0, 1]`; Assumption 3.1 holds | `twoUniform`, `example_3_1_assumption` |
| (3.9)-(3.11), p. 43 | `ψ_i`, its sign, and the comparison | `equation_3_9`, `equation_3_10`, `equation_3_11` |
| pp. 43-44 | The optimal auction sells to the higher value, if it is above `1/2` | `example_3_1` |
| p. 44 | First- and second-price auctions with reserve price `1/2` maximise revenue, with reserve price 0 welfare | `example_3_1_auctions`, `example_3_1_bids`, `example_3_1_reserve` |
| Example 3.2, p. 44 | `F_1 = θ^2`, `F_2 = 2θ - θ^2`; buyer 1 is more likely to have high values | `asymmetric`, `example_3_2_cdf`, `example_3_2_dominance`; `example_3_2_density_printed_false` |
| (3.12), (3.13), p. 44 | `ψ_1` and `ψ_2` | `equation_3_12`, `equation_3_13` |
| p. 44 | The regularity assumption holds | `example_3_2_regular` (on `(0, 1]`), `example_3_2_regular_printed_false` (on `[0, 1]`) |
| (3.14)-(3.16), p. 44 | Signs and comparison of `ψ_1` and `ψ_2` | `equation_3_14`, `equation_3_15`, `equation_3_16` |
| Figure 3.1, pp. 44-45 | The optimal allocation | `asymmetricRule`, `example_3_2` |
| pp. 44-45 | The mechanism is biased against buyer 1 | `example_3_2_bias`, `example_3_2_inefficient` |
| p. 45 | A second-price auction maximises welfare | `example_3_2_welfare_second_price` |
| p. 45 | A first-price auction will not necessarily | `example_3_2_welfare_first_price` (no equilibrium with measurable bids does) |

## Section 3.5 Remarks on the literature, single unit auctions (p. 74)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 74 | References for Section 3.2 (Myerson, Krishna, Milgrom) | not formalised (bibliographical) |

## Section 3.6 Problems about auctions (p. 75)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem (a) | Bids in the all-pay auction by revenue equivalence | `allPayAuction`, `allPayBid`, `problem_3_a_necessary`, `problem_3_a_revenue`; uniform values: `problem_3_a_uniform` |
| Problem (a) | There is such an equilibrium | `problem_3_a_equilibrium` |
| Problem (d), Example 3.1 | Simple indirect implementations | `example_3_1_auctions` |
| Problem (d), Example 3.2 | Simple indirect implementations | revenue: `example_3_2_handicap`, `thresholdMechanism`, `thresholdMechanism_isFeasible`; welfare: `example_3_2_welfare_second_price` |

## Section 3.3.1 Setup (pp. 45-46)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 45-46 | `N ≥ 2` agents with independent types, densities positive on the type interval; decision `g`, cost `c g`, utility `θ_i g - t_i` | `prior`, `IsProfile`, `PublicMechanism.toDirect`, `socialSurplus`; intervals may differ, `[Nontrivial ι]` where two agents are needed |
| p. 46 | The model with exclusion | not formalised (only mentioned) |
| (3.17), p. 46 | Welfare `(∑ θ_i) g - ∑ t_i` and its expected value | `PublicMechanism.welfareAt`, `PublicMechanism.welfare` |

## Section 3.3.2 Incentive-Compatible and Individually Rational Direct Mechanisms (pp. 46-47)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 46-47 | Restriction to direct mechanisms | the argument is that of Proposition 3.1 (Section 3.2) |
| Definition 3.4, p. 47 | Direct mechanism with `q : Θ → {0, 1}` | `PublicMechanism`, `IsDeterministic`; random decisions `IsDecisionRule` |
| p. 47 | The results of the section hold also if stochastic mechanisms are considered | the competing mechanisms are random in `proposition_3_7_ae`, `proposition_3_8`, `proposition_3_9`; the solutions are deterministic: `proposition_3_8_exists`, `proposition_3_9_exists` |
| p. 47 | `Q_i`, `T_i`, `U_i`; Definitions 3.2, 3.3 and Propositions 3.2, 3.3 apply | `DirectMechanism.Q`, `DirectMechanism.T`, `DirectMechanism.U` for `PublicMechanism.toDirect`; `PublicMechanism.IsImplementable` |

## Section 3.3.3 Ex Ante and Ex Post Budget Balance (pp. 47-50)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 3.5, p. 47 | Ex post budget balance | `IsExPostBalanced` (with any cost; `C θ = c q(θ)` here) |
| Definition 3.6, p. 48 | Ex ante budget balance | `IsExAnteBalanced`, `isExAnteBalanced_iff`, `PublicMechanism.isExAnteBalanced_iff_profit` |
| p. 48 | Ex post budget balance implies ex ante budget balance | `claim_3_3_expost_imp_exante` |
| Definition 3.7, p. 48 | Equivalent mechanisms | `IsEquivalent` |
| p. 48 | Equivalence preserves incentive compatibility and individual rationality | `claim_3_3_equivalent_isIC`, `claim_3_3_equivalent_isIR` |
| Proposition 3.6, pp. 48-49; (3.18), (3.19) | Every ex ante balanced mechanism has an equivalent ex post balanced one | `proposition_3_6`; the construction `balancedMechanism`, `proposition_3_6_exact`; exact balance `proposition_3_6_equality`; two agents are needed: `proposition_3_6_one_agent_false` |
| p. 49 | Interpretation as insurance, role of risk neutrality | not formalised (verbal) |
| (3.20), p. 50 | Expected revenue minus expected cost of an incentive compatible mechanism | `PublicMechanism.equation_3_20` |

## Section 3.3.4 Welfare Maximization (pp. 50-57)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.21), (3.22), p. 50; endnote 2 | First best rule and payments | `firstBestRule`, `IsFirstBest` |
| p. 50 | First best mechanisms maximise welfare at every type vector under ex post budget balance; which ones do | `claim_3_3_first_best`, `claim_3_3_first_best_optimal` |
| Proposition 3.7, pp. 50-51 | An IC and IR first best mechanism exists iff `N lo ≥ c` or `N hi ≤ c` | `proposition_3_7_common`; different intervals `proposition_3_7`; the trivial cases `proposition_3_7_always`, `proposition_3_7_never`; impossibility with probability one and ex ante balance `proposition_3_7_ae` |
| Definition 3.8, p. 51 | Pivot mechanism | `pivotMechanism`, `pivot_payment_of_le`, `pivot_payment_of_lt` |
| Lemma 3.6, pp. 51-52; (3.23) | The pivot mechanism is IC and IR; truth telling is optimal whatever the others' types are; the lowest type has utility zero | `lemma_3_6`, `pivot_payoff` |
| p. 52; endnote 3 | VCG mechanisms: the part of the payment that does not depend on the own report is arbitrary | `groves_expost`; Chapter 7 has the general theory |
| Lemma 3.7, pp. 52-53 | The pivot mechanism has the largest expected surplus among the IC and IR mechanisms with the first best rule | `lemma_3_7` |
| Lemma 3.8, pp. 53-54; (3.24), (3.25) | Its expected surplus is negative if `N lo < c < N hi` | `lemma_3_8`; `equation_3_24`, `pivot_deficit`; gap in the printed proof `lemma_3_8_all_pivotal` |
| p. 54 | Exact budget balance is no loss of generality | `claim_3_3_exact_balance` |
| (3.26), p. 54 | The objective function | `PublicMechanism.welfare_eq`, `PublicMechanism.welfare_le` |
| (3.27)-(3.30), pp. 54-55 | The constraints in terms of `q` and `U_i(lo)` | `exists_balanced_mechanism`, `PublicMechanism.profit_le` |
| (3.31), (3.32), p. 55 | Kuhn-Tucker conditions for the relaxed problem | corrected: `claim_3_3_kkt`, general form `kkt_iff`; as printed false: `claim_3_3_kkt_printed_false` |
| p. 55 | The set of admissible rules is convex | true for random rules: `IsUnitRule.mix`; false for `{0, 1}`: `claim_3_3_deterministic_not_convex` |
| (3.33), (3.34), pp. 55-56 | Pointwise maximisation of the Lagrange function | `equation_3_33`, `secondBestRule`, `secondBestRule_eq`, `lagrangeRule_max` |
| p. 56 | `λ > 0`, because `λ = 0` gives the first best rule | `lagrangeRule_zero_ae`, `firstBest_virtual_neg`; existence of the multiplier `claim_3_3_multiplier` |
| Assumption 3.2, p. 56 | Regularity | hypothesis `StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)`; holds for `publicUniform_regular` |
| (3.35), p. 56 | Regularity implies that (3.35) is strictly increasing, and that (3.34) satisfies (3.27) | `equation_3_35`, `secondBestRule_monotone` |
| Proposition 3.8, pp. 56-57 | Second best mechanisms | `proposition_3_8` (corrected: (i) with probability one), `proposition_3_8_if` (the "if" part as printed), `proposition_3_8_exists`, `proposition_3_8_unique`; the printed "only if" is false: `proposition_3_8_printed_false` |
| p. 57 | The second best mechanism undersupplies the public good | `claim_3_3_undersupply` |
| p. 57 | Are there simple indirect mechanisms? | see Problem (d) |

## Section 3.3.5 Profit Maximization (pp. 57-58)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.36), p. 57 | Expected profit from a decision rule | `PublicMechanism.profit_le`, `implementable_of_payments`, `profit_le_max` |
| Proposition 3.9, pp. 57-58 | Profit maximising mechanisms | `proposition_3_9` (corrected: (i) with probability one), `proposition_3_9_if`, `proposition_3_9_exists`; the printed "only if" is false: `proposition_3_9_printed_false` |
| p. 58 | The profit maximising supplier supplies less than the welfare maximising one | `claim_3_3_profit_undersupply` |

## Section 3.3.6 A Numerical Example (pp. 58-63)

| Source | Claim | Lean |
| --- | --- | --- |
| Example 3.3, p. 58 | Two agents, uniform types, `0 < c < 2`; regularity; the first best cannot be achieved, its production probability is in `(0, 1)` | `publicUniform`, `publicUniform_regular`, `example_3_3_first_best` |
| (3.37), p. 58 | The rule is a threshold rule with `s ∈ (c, 2)` | `equation_3_37`, `equation_3_37_range` |
| (3.38), (3.41), pp. 58-59 | Expected cost `C(s)` | `exampleCost`, `equation_3_38` |
| (3.39), (3.42), p. 59 | Expected payment of one agent | `equation_3_39` |
| (3.40), (3.43), p. 59 | Expected revenue `R(s)`, surplus `D(s)` | `exampleRevenue`, `exampleSurplus`, `equation_3_40` |
| (3.44), p. 59 | `D' > 0` on `(0, 1)` | `equation_3_44` |
| (3.45), (3.46), pp. 59-60 | `D'` on `(1, 2)` and its sign | `equation_3_45` |
| (3.47), (3.48), p. 60 | `D(0) = -c`, `D(2) = 0` | `equation_3_47` |
| (3.49), p. 60 | `D(1 + c/2)` and its sign | `equation_3_49` |
| (3.50), p. 60 | Derivative of (3.49) with respect to `c` | corrected `equation_3_50`; `equation_3_50_printed_false` |
| p. 60 | `D(s) = 0` has exactly two solutions | `example_3_3_two_solutions` |
| (3.51), p. 60; p. 61 | `D(1) > 0` iff `c < 2/3`; position of the solution | `equation_3_51`, `example_3_3_two_solutions` |
| (3.52)-(3.54), p. 61 | The equations for `s` and the solution `1/2 + (3/4) c` | `IsUtilitarianThreshold`, `utilitarianThreshold_unique`, `utilitarianThreshold_mem`, `exampleSurplus_high` |
| Proposition 3.10, p. 61 | Second best rule in the example | `proposition_3_10`, `proposition_3_10_exists` |
| Proposition 3.11, p. 62 | Profit maximising rule in the example | `proposition_3_11`, `proposition_3_11_exists` |
| Figure 3.2, pp. 61-63 | Comparison of the three thresholds, the cases `c = 0` and `c = 2`, inefficiencies vanish as `c → 0` and `c → 2` | `figure_3_2`, `figure_3_2_limits` |

## Section 3.5 Remarks on the Literature (p. 73), public goods

| Source | Claim | Lean |
| --- | --- | --- |
| p. 73 | d'Aspremont and Gérard-Varet (1979): Bayesian incentive compatibility and ex post budget balance without individual rationality | the existence result for the model of this section is `problem_3_b_public_IC_BB`; their more general setup is not formalised |
| p. 73 | Güth and Hellwig (1986), Börgers and Norman (2009) | not formalised (references for the results above) |

## Section 3.6 Problems (p. 75), public goods

| Source | Claim | Lean |
| --- | --- | --- |
| Problem (b), p. 75 | The first best rule with any two of IC, IR and ex post budget balance | `problem_3_b_public_IC_IR`, `problem_3_b_public_IC_BB`, `problem_3_b_public_IR_BB` |
| Problem (c), p. 75 | Explicit payments for Proposition 3.10 with IC, IR and ex post budget balance | `problem_3_c_public` (all `0 < c < 2`), `problem_3_c_public_high` (simpler, `c ≥ 2/3`) |
| Problem (d), p. 75 | Simple indirect implementations for Example 3.3 | profit: `problem_3_d_public_profit` (subscription game); welfare: `problem_3_d_public_welfare` (contribution game, `c ≥ 2/3`). The question is open-ended; for the second best with `c < 2/3` no simple game is given |

## Endnotes to Chapter 3 that concern Section 3.3 (p. 75)

| Source | Claim | Lean |
| --- | --- | --- |
| Endnote 1 | Existence of the conditional expectations is ignored | explicit: `DirectMechanism.IsAdmissible`; `deficitNews` treats the types at which the conditional expected deficit does not exist |
| Endnote 2 | `q*(θ) = 1` if `∑ θ_i = c` is arbitrary | `claim_3_3_first_best`; `proposition_3_7_ae` needs the rule with probability one only |
| Endnote 3 | "Most restrictive" type | definition only; here it is the lowest type, `isIR_of_lowest_nonneg` |

## Section 3.4.1 Bilateral trade: setup (p. 63)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 63 | Seller and buyer, utilities, independent types with positive densities on intervals that may differ | `prior`, `IsProfile`, `isProfile_two` for `D : Fin 2 → TypeDensity`; agent `0` is the seller, agent `1` the buyer |
| p. 63 | Aims of the section, stock exchanges and commodity markets | not formalised (verbal) |

## Section 3.4.2 Direct mechanisms (pp. 63-65)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 63 | The revelation principle allows the restriction to direct mechanisms | not restated for trade; `MWG.MechanismDesign.proposition_23_D_1` (project on MWG, Chapter 23) covers all Bayesian games |
| Definition 3.9, pp. 63-64 | Direct mechanism `(q, t_S, t_B)` with `q ∈ {0, 1}` | `TradeMechanism`, `IsYesNo`; random rules are allowed too: `IsTradeRule` |
| Endnote 4 (p. 64) | `t_S = t_B` is assumed except in Section 3.4.4 | reflected in the definitions (`TradeMechanism.IsBalanced` is a separate condition) |
| p. 64 | `Q_i`, `T_i`, `U_S(θ_S) = T_S(θ_S) + (1 - Q_S(θ_S)) θ_S`, `U_B(θ_B) = Q_B(θ_B) θ_B - T_B(θ_B)` | `TradeMechanism.QS`, `TradeMechanism.QB`, `TradeMechanism.TS`, `TradeMechanism.TB`, `TradeMechanism.US`, `TradeMechanism.UB`; integrals over the other type: `interimMean_zero`, `interimMean_one` |
| p. 64 | Incentive compatibility | `TradeMechanism.IsIC`, `TradeMechanism.IsSellerIC`, `TradeMechanism.IsBuyerIC`, `TradeMechanism.isIC_toDirect` |
| p. 64 | For the buyer the conditions of Section 3.2 apply | `TradeMechanism.claim_3_4_buyer_isIC` |
| (3.55), p. 64 | For the seller: `Q_S` decreasing and the payment formula from the highest type | `TradeMechanism.claim_3_4_seller_isIC`, `single_seller_isIC_iff` |
| p. 64 | Individual rationality, `U_S(θ_S) ≥ θ_S` and `U_B(θ_B) ≥ 0` | `TradeMechanism.IsIR`, `TradeMechanism.isIR_toDirect` |
| pp. 64-65 | It holds iff it holds for the highest type of the seller (and the lowest type of the buyer) | `TradeMechanism.claim_3_4_isIR` |
| (3.56), (3.57), p. 65 | `U_S(θ_S) - θ_S` is decreasing | `TradeMechanism.equation_3_57`, `TradeMechanism.claim_3_4_seller_gain_antitone` |
| p. 65 | Ex post budget balance; it suffices to look at ex ante budget balance | `TradeMechanism.IsBalanced`, `TradeMechanism.IsExAnteBalanced`, `TradeMechanism.IsBalanced.exAnte`, `TradeMechanism.claim_3_4_exante_to_expost` |
| (3.58), p. 65 | The seller's expected transfer | `TradeMechanism.equation_3_58` |
| (3.59), p. 65 | The buyer's expected payment | `TradeMechanism.equation_3_59` |

## Section 3.4.3 Welfare maximization (pp. 65-71)

| Source | Claim | Lean |
| --- | --- | --- |
| (3.60), p. 65 | Sum of the utilities | `TradeMechanism.welfareAt`, `TradeMechanism.equation_3_60`, `TradeMechanism.welfare`, `TradeMechanism.welfare_eq` |
| (3.61), pp. 65-66 | First-best rule, any decision for equal values; with balanced transfers it maximises welfare at every type vector | `efficientTrade`, `IsEfficientRule`, `claim_3_4_first_best_pointwise`, `efficientTrade_max`, `TradeMechanism.claim_3_4_first_best` |
| Proposition 3.12, p. 66 | Myerson-Satterthwaite: possible iff `lo_B ≥ hi_S` or `lo_S ≥ hi_B` | `proposition_3_12`; for all first-best rules and also ex ante: `proposition_3_12_ties`; compare `MWG.MechanismDesign.proposition_23_E_1` |
| p. 66 | "If" part: a price in `[hi_S, lo_B]`, or no trade | `proposition_3_12_if`, `tradePrices`, `tradePostedPrice`, `tradePostedPrice_spec` |
| Definition 3.10, p. 66 | Pivot mechanism | `tradePivot`, `tradePivot_isAdmissible` |
| p. 67 | The constraints of the two extreme types hold with equality | `tradePivot_binds`; the types named in the text are wrong: `claim_3_4_extreme_types_printed_false` |
| Lemma 3.9, pp. 67-68 | The pivot mechanism is incentive compatible and individually rational, whatever the other type | `lemma_3_9`, `TradeMechanism.IsDominant`, `TradeMechanism.IsExPostIR` |
| (3.62), p. 67 | The utility from a report is the social surplus plus a constant | `equation_3_62` |
| Endnote 5 (p. 68) | The first-best rule maximises social welfare and social surplus | `claim_3_4_first_best_pointwise`, `TradeMechanism.claim_3_4_first_best` |
| Lemma 3.10, pp. 67-68 | The pivot mechanism has the largest expected difference of the transfers | `lemma_3_10` |
| Lemma 3.11, p. 68 | It has an expected deficit if the intervals overlap | `lemma_3_11`, `lemma_3_11_cases`, `tradePivot_surplus_nonpos`, `efficientTrade_virtual_neg` |
| pp. 68-69 | Second best; the budget can be balanced exactly without loss | `TradeMechanism.IsFeasible`, `TradeMechanism.IsSecondBest`, `TradeMechanism.claim_3_4_exact_balance` |
| (3.63), p. 69 | The objective `E[q (θ_B - θ_S)]` | `TradeMechanism.equation_3_63` |
| (3.64), p. 69 | Monotonicity constraints | corrected in `TradeMechanism.claim_3_4_implementable`; `equation_3_64_printed_false` |
| (3.65), p. 69 | Individual rationality constraints | `TradeMechanism.claim_3_4_isIR` |
| (3.66), (3.67), p. 69 | Budget balance | `TradeMechanism.surplus_eq`, `TradeMechanism.isExAnteBalanced_iff` |
| (3.68), p. 70 | The relaxed budget constraint; a strict surplus is given to the traders | `TradeMechanism.surplus_le`, `TradeMechanism.claim_3_4_surplus_to_expost`, `TradeMechanism.claim_3_4_implementable`; its right side `K` is zero: `claim_3_4_K_zero` |
| (3.69), p. 70 | Conditions of Kuhn and Tucker (Luenberger) | `equation_3_69`, `trade_slater`; proved in the module `SecondBest` |
| (3.70), p. 70 | The rule that maximises the Lagrange function | `discountedTrade`, `discountedTrade_iff`, `Assumption33.discountedTrade_ae_eq`, `discountedTrade_optimal` |
| p. 70 | The multiplier is positive | `claim_3_4_multiplier_pos`, `proposition_3_13_multiplier` (existence) |
| Assumption 3.3, p. 70 | Regular distributions | `Assumption33`; instances `uniformTrade_assumption`, `tiedTrade_assumption` |
| (3.71), p. 71 | Monotonicity of the two sides of (3.70), hence of `Q_S` and `Q_B` | `equation_3_71`, `Assumption33.discountedTrade_monotone` |
| Proposition 3.13, p. 71 | Second-best mechanisms | `TradeMechanism.proposition_3_13_if` ("if", as printed), `TradeMechanism.proposition_3_13` (exact form), `TradeMechanism.proposition_3_13_exists`, `TradeMechanism.proposition_3_13_unique`, `TradeMechanism.proposition_3_13_deterministic`, `TradeMechanism.proposition_3_13_printed_false` |
| p. 71 | Less trade than in the first best | `claim_3_4_less_trade_than_first_best` |

## Section 3.4.4 Profit maximization (pp. 71-72)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 72 | The profit is the difference of the transfers | `TradeMechanism.surplus`, `TradeMechanism.IsProfitMax` |
| p. 72 | The constraints of the highest seller type and the lowest buyer type bind | `TradeMechanism.claim_3_4_profit_binds` |
| (3.72), (3.73), p. 72 | Expected profit | `TradeMechanism.equation_3_72`, `TradeMechanism.equation_3_73` |
| Proposition 3.14, p. 72 (stated without proof) | Profit-maximising mechanisms | `TradeMechanism.proposition_3_14_if` (sufficiency, as printed), `TradeMechanism.proposition_3_14` (exact form), `TradeMechanism.proposition_3_14_exists`, `TradeMechanism.proposition_3_14_strict`, `TradeMechanism.proposition_3_14_printed_false`, `proposition_3_14_ties_printed_false` |
| p. 72 | Less trade than under welfare maximisation | `claim_3_4_less_trade_than_second_best` |

## Section 3.4.5 A numerical example (pp. 73-74)

| Source | Claim | Lean |
| --- | --- | --- |
| Example 3.4, p. 73 | Uniform types on `[0, 1]`; regularity | `uniformTrade`, `uniformTrade_assumption`, `uniformTrade_virtual` |
| (3.74)-(3.76), p. 73 | Trade iff `θ_B - θ_S > l / (1 + 2 l)` | `equation_3_76`, `discountedTrade_uniform`, `thresholdTrade` |
| (3.77), p. 73 | The buyer's expected payment | `equation_3_77` |
| (3.78), p. 73 | The seller's expected transfer | `equation_3_78` |
| (3.79), (3.80), pp. 73-74 | Budget balance iff `s = 1/4` or `s = 1` | `equation_3_80`, `thresholdTrade_surplus` |
| p. 74 | Only `s = 1/4` has the form `l / (1 + 2 l)` | `claim_3_4_threshold_multiplier` (`l = 1/2`) |
| Proposition 3.15, p. 74 | Second best: trade iff `θ_B - θ_S > 1/4` | `TradeMechanism.proposition_3_15`; existence: `problem_3_c_trade` |
| Proposition 3.16, p. 74 | Profit maximum: trade iff `θ_B - θ_S > 1/2` | `TradeMechanism.proposition_3_16`; existence: `problem_3_d_trade_commission` |
| p. 74 | Both mechanisms have less trade than the first best, the second one least | `example_3_4_values` (with probabilities of trade, gains and profit, which the book does not give) |

## Section 3.5 Remarks on the literature: bilateral trade (p. 74)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 74 | References on bilateral trade | not formalised (bibliographical) |
| Endnote 3 | In Section 3.4 the most restrictive constraint is not that of the lowest type | `TradeMechanism.claim_3_4_isIR`, `TradeMechanism.claim_3_4_seller_gain_antitone` |

## Section 3.6 Problems: bilateral trade (p. 75)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem (b), trade | The first-best rule with any two of the three properties | `problem_3_b_trade_ic_ir`, `problem_3_b_trade_ic_bb`, `problem_3_b_trade_ir_bb` |
| Problem (c), Proposition 3.15 | Payment rules for the second-best mechanism | `linearPriceTrade`, `problem_3_c_trade` |
| Problem (d), Example 3.4, welfare | A simple indirect implementation: the double auction with linear bids | `problem_3_d_trade_double_auction` |
| Problem (d), Example 3.4, profit | A simple indirect implementation: the seller posts a price, the designer keeps half of it | `commissionTrade`, `commissionPayoff`, `problem_3_d_trade_commission` |
