# Source map: Dominant strategy mechanisms: examples (Chapter 4)

Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015), Chapter 4 (pp. 76-94). Lean names are relative to `Borgers.DominantExamples`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 4.1 Introduction (pp. 76-78)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 76-77 | Criticism of the independent private values model; mechanisms that do not rely on beliefs | not formalised (verbal) |
| p. 77 | Dominant strategies are always a Bayesian equilibrium | `isIC_of_isDSIC` (for every distribution of the types) |
| p. 77 | Not vice versa | `claim_4_1_stricter` |
| p. 78 | Ex post individual rationality implies interim individual rationality, not vice versa | `isIR_of_isExPostIR`, `claim_4_1_stricter` |
| p. 78 | Optimal mechanisms are not defined without beliefs; reference to Chapter 10 | not formalised (verbal) |
| p. 78 | Definition of "dominant" as "always optimal" | `IsDominantPlay`, `IsDSIC` |
| p. 78 | In many examples the conclusions hold for "weakly dominant" in the usual sense | `claim_4_1_weakly_dominant` (second-price auction, two buyers); "many" is verbal |
| p. 78 | They do not hold for "strictly dominant" | `claim_4_1_not_strictly_dominant` |

## Section 4.2.1 Setup (pp. 78-79)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 78-79 | Types `θ_i` in an interval, `Θ`, `θ_{-i}` | `IsTypeProfile`, `isTypeProfile_update`; the interval may depend on the agent |
| p. 79 | Utilities `θ_i - t_i` and `-t_i` | `expostUtility` |

## Section 4.2.2 Mechanisms, direct mechanisms, and the revelation principle (pp. 79-80)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 79 | A strategy combination in which every strategy is dominant; participation is dominant | `strategyPayoff`, `IsDominantPlay`, `IsParticipationDominant` (strategic form; the book gives no formal definition) |
| Proposition 4.1, pp. 79-80 | Revelation principle for dominant strategies | `proposition_4_1`, `proposition_4_1_general` (corrections, item 1); instance: `postedPrice_dominant` |
| p. 80 | Individual rationality is inherited by the direct mechanism | last part of `proposition_4_1` |
| Definition 4.1, p. 80 | Dominant strategy incentive compatibility | `IsDSIC`, `isDSIC_iff_agentView` |
| Definition 4.2, p. 80 | Ex post individual rationality | `IsExPostIR`, `isExPostIR_iff_agentView` |

## Section 4.2.3 Characterizing the two conditions (p. 81)

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 4.2, p. 81 | Monotonicity and the payment formula | `proposition_4_2`; in terms of utilities `isDSIC_iff_utility` |
| p. 81 | Ex post revenue equivalence | `claim_4_2_expost_revenue_equivalence` |
| Proposition 4.3, p. 81 | Ex post individual rationality: only the lowest types matter | `proposition_4_3`; also for nonpositive allocations `isExPostIR_iff_ends` |

## Section 4.2.4 Canonical auctions (pp. 81-84)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 81 | Canonical auctions are not the only mechanisms with the two properties | `sumAuction`, `claim_4_2_not_all_canonical` |
| (4.1), p. 82 | The functions `ψ_i` of Section 3.2.4 | `MWG.MechanismDesign.TypeDensity.virtualValue` |
| Definition 4.3, p. 82 | Canonical auction | `IsScore`, `canonicalAuction`, `IsCanonicalAuction`; the printed formulas: `definition_4_3_alloc`, `definition_4_3_pay` |
| p. 83 | The minimum exists because `ψ_i` is continuous | `winningTypes_isLeast`, `definition_4_3_pay` |
| pp. 82-83 | A loser pays nothing; the price of a winner is the lowest type with which he would win with positive probability | `definition_4_3_pay`, `canonicalAuction_t` |
| p. 83 | The price of a sure winner and of a buyer in a tie | `claim_4_2_price`; as printed false: `claim_4_2_price_printed_false` (corrections, item 2) |
| Proposition 4.4, p. 83 | Canonical auctions are dominant strategy incentive-compatible and ex post individually rational; the lowest types have utility zero | `proposition_4_4` |
| Proof of Proposition 4.4, p. 83 | A sure winner has positive utility | false: `claim_4_2_winner_utility_printed_false`; corrected `claim_4_2_winner_utility` |
| p. 84 | Among the auctions that maximise expected revenue there is one in dominant strategies | `claim_4_2_revenue`; the canonical auction with the scores (4.1): `claim_4_2_revenue_canonical` (corrections, item 4); instance: `uniform_isScore` |
| p. 84 | With `ψ_i(θ_i) = θ_i` the canonical auction is the second-price auction | `claim_4_2_second_price` |
| p. 84 | It maximises welfare | `claim_4_2_welfare_expost`, `claim_4_2_welfare` |
| p. 84 | There are many other dominant strategy auctions | `proposition_4_4` for other scores, for example `problem_4_a` |

## Section 4.3.1 Setup (pp. 84-85)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 84 | The restriction to dominant strategies may be severe with budget constraints | verbal; the precise content is `proposition_4_8`, to be compared with Propositions 3.8 and 3.9 |
| p. 84 | Agents, utilities `θ_i g - t_i`, cost `c g` | `BayesianExamples.PublicMechanism`, `PublicMechanism.toDirect` with `expostUtility` |

## Section 4.3.2 Direct mechanisms (p. 85)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 85 | Deterministic direct mechanisms | `IsZeroOne` |
| p. 85 | Ex post budget balance as an equality | `IsExactlyBalanced` with the cost `c * q θ` |
| p. 85 | Reasons for the equality | not formalised (verbal) |

## Section 4.3.3 Characterizing the two conditions (pp. 86-87)

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 4.5, p. 86 | Threshold form of dominant strategy incentive compatibility | `proposition_4_5`; the step for one agent: `isIC_iff_threshold` |
| p. 86, endnote 3 | The cutoff may lie outside the type interval | `claim_4_3_cutoff_outside` |
| Proposition 4.6, p. 87 | Ex post individual rationality | `proposition_4_6` |

## Section 4.3.4 Canonical mechanisms (pp. 87-88)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 4.4, p. 87 | Canonical mechanism | `canonicalPublic`, `IsCanonicalPublic`; the printed formulas: `canonicalPublic_q_iff`, `definition_4_4_pay` |
| p. 87 | In general canonical mechanisms do not balance the budget | `claim_4_3_canonical_deficit` |
| Proposition 4.7, pp. 87-88 | Canonical mechanisms have the two properties; the lowest types have utility zero | `proposition_4_7` (the proof is left to the reader in the book) |
| p. 88 | The mechanisms of Propositions 3.8 and 3.9 include canonical mechanisms | `claim_4_3_second_best`, `claim_4_3_profit` (corrections, item 6); instance: `claim_4_3_second_best_instance` |

## Section 4.3.5 Budget balance (pp. 88-90)

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 4.8, pp. 88-89 | Two agents: exact budget balance forces fixed cost shares | `proposition_4_8` (type intervals may differ) |
| p. 88 | The good is produced on a closed set | hypothesis of `proposition_4_8`; it cannot be dropped: `openShares`, `claim_4_3_closed_needed` |
| p. 88 | Indirect implementation by pledges | `pledgeGame`, `claim_4_3_pledges` (any number of agents) |
| p. 88 | The payments do not depend on the types if the good is produced | `claim_4_3_constant_payments` |
| p. 89 | The mechanisms of the proposition have the three properties | `fixedShares`, `fixedShares_facts` (any number of agents) |
| p. 89 | The case in which the good is never produced; shares may be negative | included in `proposition_4_8` (the shares are arbitrary real numbers) |
| Proof of Proposition 4.8, p. 89 | An agent with `θ̂_i > 0` pays `θ̂_i` | false: `claim_4_3_cutoff_payment_printed_false`; corrected `claim_4_3_cutoff_payment` (corrections, item 7) |
| p. 90 | Steg's example with three agents | `stegMechanism`, `stegMechanism_facts`, `claim_4_3_steg_surplus`, `claim_4_3_steg`, `claim_4_3_steg_instance`; a further condition is needed: `claim_4_3_steg_degenerate` (corrections, items 8 and 9) |

## Section 4.5 Remarks on the literature, on Sections 4.2 and 4.3 (p. 94)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 94 | Results of Mookherjee and Reichelstein (1992) and Gershkov et al. (2013) on equivalent dominant strategy mechanisms | not formalised (results of other papers, only cited) |
| p. 94, endnote 5 | Serizawa (1999) on more than two agents and exact budget balance | not formalised (result of another paper, only cited) |
| Endnotes 1, 2, 4 | Terminology; credit for the example | not formalised (no mathematical content) |

## Section 4.6 Problems (a)-(d) (p. 94)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem (a) | Canonical auction in which bidder 1 wins iff his bid is more than twice the other bid | `problem_4_a`: yes, with the payment rule |
| Problem (b) | Characterisation for random decisions; Proposition 4.5 as a special case | `problem_4_b`, `problem_4_b_special` |
| Problem (c) | Are the mechanisms of Proposition 4.5 canonical? | `problem_4_c`: not all; for the mechanisms of Proposition 4.8 `problem_4_c_fixedShares` (corrections, item 10) |
| Problem (d) | Canonical mechanism with more than two agents that satisfies budget balance as a weak inequality | `problem_4_d` (every number `N ≥ 2` of agents) |

## Section 4.4.1 Bilateral trade: setup (p. 90)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 90 | Seller and buyer, utilities `t_S + (1 - q) θ_S` and `θ_B q - t_B`, types in two intervals | `BayesianExamples.TradeMechanism` (Definition 3.9), `IsTypeProfile`, `trade_isTypeProfile`, `trade_expostUtility` |

## Section 4.4.2 Dominant strategy incentive-compatible and ex post individually rational direct mechanisms (pp. 90-91)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 90 | The revelation principle allows the restriction to direct mechanisms | `claim_4_4_revelation`; instance `acceptPrice_dominant` |
| p. 90 | Deterministic trading rules, the class of Definition 3.9 | `IsDeterministicTrade`; random rules: `IsRandomTrade` |
| p. 90 | The three requirements: dominant strategy incentive compatibility, ex post individual rationality, ex post exact budget balance | `isDSIC_trade_iff`, `isExPostIR_trade_iff`, `isBalanced_trade_iff`; relation to the conditions of Chapter 3: `isDSIC_iff_isDominant`, `isExPostIR_iff_trade`, `claim_4_4_bayesian` |
| Proposition 4.9, pp. 90-91 (stated without proof) | Incentive compatibility: a cutoff and two payments for each trader, given the type of the other | `proposition_4_9`; for random rules `claim_4_4_random_rules` |
| Endnote 3 | The cutoffs need not be possible types | in `proposition_4_9` the cutoffs are real numbers |
| Proposition 4.10, p. 91 (stated without proof) | Individual rationality iff the highest type of the seller and the lowest type of the buyer participate | `proposition_4_10`, also for random rules |

## Section 4.4.3 Canonical mechanisms for bilateral trade (pp. 91-92)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 4.5, p. 92 | Canonical mechanism | `IsCanonicalTrade`, `IsCanonicalPair`, `HasCanonicalForm`; the maximum and the minimum exist: `canonicalTrade`, `canonicalTrade_spec`, `canonicalTrade_isCanonical`; uniqueness: `claim_4_4_canonical_unique`; instance `gapTrade_isCanonical` |
| p. 91 | The class contains mechanisms that maximise expected welfare | the pivot mechanism: `claim_4_4_canonical_pivot`, `tradePivot_transfers`; under the budget constraint of Section 3.4: `claim_4_4_canonical_second_best` |
| p. 91 | The class contains mechanisms that maximise expected profit | `claim_4_4_canonical_profit`; second best and profit maximum for uniform types: `claim_4_4_gapTrade_uniform` |
| p. 92 | The seller receives the largest of her values, the buyer pays the lowest of his values, at which there would still be trade | `HasCanonicalForm` (the field `trade`) |
| Proposition 4.11, p. 92 (stated without proof) | Canonical mechanisms are dominant strategy incentive-compatible and ex post individually rational; `u_S(hi_S, θ_B) = hi_S`, `u_B(θ_S, lo_B) = 0` | `proposition_4_11` |
| Complement | A canonical mechanism has an exactly balanced budget only in degenerate cases | `claim_4_4_canonical_balanced` |
| Complement | The surplus or deficit of canonical mechanisms | `gapTrade_surplus`, `claim_4_4_pivot_deficit` |

## Section 4.4.4 Ex post exact budget balance in bilateral trade (pp. 92-93)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 92 | Ex post exact budget balance `t_B(θ) = t_S(θ)` | `isBalanced_trade_iff` |
| Proposition 4.12, p. 93 (stated without proof) | With a closed set of trading types: no trade, or trade at a fixed price iff `θ_S ≤ p ≤ θ_B` | `proposition_4_12`; instance `tradePostedPrice_fixedPrice`; steps of the proof: `trade_price_unique`, `IsFixedPriceTrade.trade_of_closed` |
| Proposition 4.12, the closedness assumption | It cannot be dropped; the exact characterisation without it | `proposition_4_12_closed_needed`; `IsFixedPriceTrade`, `proposition_4_12_general` |
| p. 93 | Interpretation as fixed price mechanisms; the price does not depend on the reports | `IsFixedPriceTrade` (the field `transfers`), `BayesianExamples.tradePostedPrice` |
| Complement | Random trading rules: the rule is additive in the two types | `claim_4_4_random_additive`, `IsBalancedTrade` |
| Complement | Random trading rules: exactly the mixtures of fixed prices, for upper semicontinuous rules | `claim_4_4_random_prices`, `priceMixture`, `priceMixture_spec`, `priceMixture_average`; for deterministic rules the assumption is closedness: `isClosed_iff_upperSemicontinuousOn` |
| Complement to p. 93, "restrictive" | With a surplus but no deficit other mechanisms exist, but some fixed price has at least the same gains from trade at every type vector | `claim_4_4_weak_balance`, `claim_4_4_weak_balance_instance` |
| Complement to p. 93 | A first-best rule needs a subsidy at every type vector with `max {lo_B, θ_S} < min {hi_S, θ_B}` | `claim_4_4_efficient_weak_balance`; the abstract version is `Borgers.DominantDesign.claim_7_5_trade_iff` (Chapter 7) |
| Complement to p. 93, "restrictive" | Uniform types: gains `p (1 - p) / 2` at the price `p`; `1/8` at best, compared with `9/64` in the Bayesian second best and `1/6` in the first best. The book gives no numbers | `claim_4_4_uniform_fixed_price`, `uniform_fixed_price_le`, `claim_4_4_uniform_comparison`, `claim_4_4_uniform_dominant_bound`, `claim_4_4_uniform_random_bound` |

## Section 4.5 Remarks on the literature: bilateral trade (p. 93)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 93 | Hagerty and Rogerson (1987) on dominant strategy mechanisms for bilateral trade | not formalised (reference only); related results: `proposition_4_12`, `claim_4_4_random_prices` |

## Section 4.6 Problems: bilateral trade (p. 94)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem (e) | The mechanism: the higher named value wins and the winner pays the lower value to the other agent; random choice in a draw | `namingTrade`, `namingTrade_average`, `namingTrade_buyer`, `namingTrade_seller`, `namingTrade_draw` |
| Problem (e) | Answer: only ex post exact budget balance holds | `problem_4_e`, `problem_4_e_unit_interval` |
| Problem (e) | Exact budget balance | `problem_4_e_balanced` |
| Problem (e) | Dominant strategy incentive compatibility fails: the agent without the good receives the value that he or she has named, and overstates it | `problem_4_e_not_dsic`, `problem_4_e_seller_gain`, `problem_4_e_buyer_gain` |
| Problem (e) | Individual rationality holds for the buyer and fails for a seller with `θ_S > θ_B > 0` | `problem_4_e_rationality`, `problem_4_e_utilities` |
