# Corrections and departures: Bayesian mechanism design: examples (Chapter 3)

Page and item numbers refer to Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015).

1. **Proposition 3.5 (p. 42).** The book states that a mechanism maximises expected welfare if and
   only if (i) holds for all `θ`. The "only if" part is false: with two buyers whose values are
   uniform on `[0, 1]`, the mechanism that gives the good to buyer 1 in a tie is optimal, but (i)
   requires that nobody gets it at `(1/2, 1/2)` (`proposition_3_5_printed_false`). The correct
   condition is (i) outside a set of probability zero (`proposition_3_5`). Condition (ii) is no
   restriction, since it holds in every incentive compatible and individually rational mechanism
   (`proposition_3_5`, second part). The "if" part is correct (`proposition_3_5_sufficient`).
2. **Proposition 3.4 (p. 41).** The conditions (i) and (ii) for all `θ` are sufficient, as printed
   (`proposition_3_4`). They do not describe all optimal mechanisms: a feasible mechanism is optimal
   iff (i) holds outside a set of probability zero and (ii) holds for all types
   (`proposition_3_4_iff`).
3. **Example 3.2 (p. 44), densities.** The densities `2θ_1` and `2 - 2θ_2` vanish at `θ_1 = 0` and at
   `θ_2 = 1`, against the assumption `f_i > 0` on the whole interval of types (p. 32)
   (`example_3_2_density_printed_false`). Each density gets the value `1` at this one point here,
   which does not change the distribution (`example_3_2_cdf`). At `θ_2 = 1` formula (3.13) still
   holds; (3.12) and (3.14) hold for `θ_1 > 0`, and the printed (3.12) is not defined at `θ_1 = 0`.
4. **Example 3.2 (p. 44), regularity.** "Again the regularity assumption is satisfied" is false on
   the closed interval: `ψ_1(θ_1)` tends to `-∞` as `θ_1 → 0`, so whatever positive density the
   type `0` has, `ψ_1` is not increasing on `[0, 1]` (`example_3_2_regular_printed_false`). Both
   virtual valuations are strictly increasing on `(0, 1]` (`example_3_2_regular`), and this is
   enough for the characterisation of the optimal auctions (`IsRegular`, `proposition_3_4_iff`).
5. **Proposition 3.1 (pp. 34-35).** The book gives no formal definition of a mechanism. Here a
   mechanism is a game in strategic form with arbitrary strategy sets, whose outcomes are probability
   distributions over `{0, 1, …, N} × ℝ^N` (`IndirectMechanism`, `Outcome`); an extensive game enters
   through the plans of action of its players. Mixed strategies depend on independent private
   randomisation devices (`MixedStrategies`), and the expectations in the proof are assumed to exist
   (`IndirectMechanism.IsRegularPlay`). In (ii), "the distribution over outcomes" can only mean the
   distribution of who gets the good, because payments in a direct mechanism are not random.
6. **Definition 3.1 and endnote 1 (pp. 34-36).** A mechanism has to have measurable and integrable
   rules for the conditional expectations (3.1) and (3.2) to exist. This is
   `DirectMechanism.IsAdmissible`, and optimality is optimality among all such mechanisms.
7. **Lemma 3.2 (p. 37).** `U_i' = Q_i` is stated for the types inside the interval. At the end points
   only a one-sided derivative makes sense, and it can differ from `Q_i` there (see Lemma 2.2 in the
   project on Chapter 2).
8. **Minimum bid `ψ⁻¹(0)` (p. 41).** `ψ` need not have a zero: it can be positive at the lowest type,
   and it can jump over zero if the density is not continuous. `IsReserveType` is the number that
   separates the types with negative and with positive `ψ`; it always exists under Assumption 3.1
   (`exists_isReserveType`), and it is `ψ⁻¹(0)` if `ψ` has a zero (`isReserveType_of_zero`).
9. **First-price auction (pp. 38, 41).** The book refers to Krishna for the equilibrium, where the
   lowest value is `0`. The equilibrium is proved here for every interval of types and every reserve
   price up to the highest type (`firstPrice_isEquilibrium`). With a positive lowest type the lowest
   type still pays nothing in expectation, because it wins with probability zero.
10. **Virtual valuation (p. 41).** "Seller i's virtual valuation" should be "buyer i's". In (3.13)
   the denominator should be `f_2(θ_2)`, not `f_2(θ_i)`.
11. **Problem 3.6 (a) (p. 75).** The equilibrium bids are determined up to the lowest type, which
   wins with probability zero and may make any bid that is not positive (`problem_3_a_necessary`).
   Negative bids never win and cost nothing in `allPayAuction`.
12. **Propositions 3.8 and 3.9, "only if" (pp. 56-58).** Printed: a mechanism is optimal only if
   condition (i) on the decision rule holds for all `θ ∈ Θ`. This is false in every environment that
   satisfies the hypotheses: the decision can be changed at the vector of the highest types
   (`proposition_3_8_printed_false`, `proposition_3_9_printed_false`). Optimality determines the
   rule with probability one. `proposition_3_8` and `proposition_3_9` are equivalences with (i)
   almost surely and the condition that every `Q_i` is increasing, which follows from (i) if (i)
   holds everywhere. The "if" parts are proved as printed (`proposition_3_8_if`,
   `proposition_3_9_if`).
13. **Kuhn-Tucker conditions, (3.31), (3.32) (p. 55).** Printed: `q` solves the relaxed problem iff
   it maximises the Lagrange function for some `λ ≥ 0`, where `λ = 0` only if the constraint is
   slack. The complementary slackness is the wrong way round: `λ > 0` only if the constraint binds.
   The constraint itself also has to be required (`claim_3_3_kkt`, `kkt_iff`). In Example 3.3 with
   `c = 1` the rule for `λ = 1` satisfies the printed conditions and (3.30), but is not optimal
   (`claim_3_3_kkt_printed_false`).
14. **Convexity of the set of rules (p. 55).** With `q : Θ → {0, 1}` as in Definition 3.4 the set of
   rules is not convex (`claim_3_3_deterministic_not_convex`). Random rules with values in `[0, 1]`
   are allowed here in all optimality results; the solutions are deterministic with probability one.
15. **Proof of Lemma 3.8 (p. 54).** The printed proof derives a strict deficit from types above the
   lowest one of the agents who are not pivotal. If all agents are pivotal there is no such agent,
   and with `N = 2`, uniform types on `[0, 1]` and `c = 3/2` this is always the case when the good
   is produced (`lemma_3_8_all_pivotal`). The lemma is correct: the deficit is strict whenever
   `∑ θ_i > c` and every type is above the lowest one (`pivot_deficit`, `lemma_3_8`).
16. **(3.50) (p. 60).** The derivative `-1/2 + c/2 - (c/2)²/2` is not equal to
   `(c/2)(1 - c/2) - 1/2` and not bounded by `-1/4`; at `c = 1` it is `-1/8`
   (`equation_3_50_printed_false`). It is `-(1 - c/2)²/2` (`equation_3_50`), so that the conclusion
   `D(1 + c/2) > 0` is correct; indeed `D(1 + c/2) = (1 - c/2)³/3` (`equation_3_49`).
17. **Utilities of the lowest types (p. 55).** Printed: if (3.30) is slack, `U_i(lo)` will be reduced
   to obtain exact budget balance. They have to be increased (`claim_3_3_exact_balance`).
18. **Undersupply (p. 57).** The bound on the sum of the valuations is strictly larger than `c`
   except at the vector of the highest types, where it is equal to `c` (`claim_3_3_undersupply`).
19. **Generality.** The agents may have different type intervals `[lo_i, hi_i]`; the conditions
   `N lo ≥ c`, `N hi ≤ c` become `∑ lo_i ≥ c`, `∑ hi_i ≤ c`. The sign of the types and of the cost
   is not used in the general results. Proposition 3.6 is stated for any direct mechanism and any
   cost with an expectation, so that it covers bilateral trade.
20. **Existence of conditional expectations.** In the proof of Proposition 3.6 the expected deficit
   conditional on agent 1's type may fail to exist for a set of types of probability zero. At these
   types agent 2 pays the whole deficit (`deficitNews`, `balancedMechanism`).
21. **Proposition 3.6 with one agent** is false (`proposition_3_6_one_agent_false`); the book
   assumes `N ≥ 2` throughout Section 3.3.
22. **Existence of the multiplier.** The book cites Luenberger (1969) for necessity and sufficiency
   of the Kuhn-Tucker conditions. Here sufficiency is proved directly, the multiplier is found by
   the intermediate value theorem (`exists_multiplier`), and the strict feasibility that this needs
   comes from the mechanism that produces the good iff every agent agrees to pay a fixed share
   (`unanimityMechanism`, `slater_public`). The densities need not be continuous.
23. **Proposition 3.13, p. 71, "only if".** Printed: an optimal mechanism satisfies (i) for all `θ`.
   Optimality determines the rule only outside a set of probability zero: for all overlapping
   intervals and regular distributions some second-best mechanism violates (i) for every `λ > 0`
   (`TradeMechanism.proposition_3_13_printed_false`). The exact statement is
   `TradeMechanism.proposition_3_13`. There incentive compatibility is a hypothesis, since a rule
   that satisfies (i) only almost surely need not have monotone `Q_S` and `Q_B`; with (i) at all
   type vectors it is a conclusion (`TradeMechanism.proposition_3_13_if`).
24. **Proposition 3.14, p. 72, "necessary".** The same objection applies
   (`TradeMechanism.proposition_3_14_printed_false`). Moreover Assumption 3.3 asks only for
   increasing, not for strictly increasing functions, and then `ψ_B(θ_B) = ψ_S(θ_S)` can have
   positive probability: in `proposition_3_14_ties_printed_false` two optimal rules differ with
   probability `1/9`. The rule is determined almost everywhere where `ψ_B(θ_B) ≠ ψ_S(θ_S)`
   (`TradeMechanism.proposition_3_14`), and almost everywhere if `ψ_S` or `ψ_B` is strictly
   increasing (`TradeMechanism.proposition_3_14_strict`). The book gives no proof.
25. **Text after Definition 3.10, p. 67, and proof of Lemma 3.10.** Printed: the constraints of the
   lowest type of the seller and the highest type of the buyer hold with equality. True: those of
   the highest type of the seller and the lowest type of the buyer (`tradePivot_binds`,
   `claim_3_4_extreme_types_printed_false`). In the proof of Lemma 3.10 the payments that "the
   seller makes" are those of the buyer.
26. **Proof of Lemma 3.11, p. 68.** Printed: the points of the intersection with `θ_S > θ_B` have a
   strict deficit. There is no trade there and both transfers are zero (`lemma_3_11_cases`); the
   deficit occurs for `θ_S < θ_B` (`lemma_3_11`). What the proof calls the "ex post deficit" is the
   surplus `t_B - t_S`, which is negative.
27. **(3.64), p. 69.** Printed: `Q_S` is increasing and `Q_B` is decreasing. The other way round
   (`TradeMechanism.claim_3_4_implementable`, `equation_3_64_printed_false`). In the sentence before
   it, the utility of the highest type of the seller is `U_S(hi_S)` and that of the lowest type of
   the buyer `U_B(lo_B)`; the two symbols are exchanged.
28. **(3.68), p. 70.** The right side `K` is zero for all distributions (`claim_3_4_K_zero`), so that
   the budget constraint is `0 ≤ E[q (ψ_B(θ_B) - ψ_S(θ_S))]`.
29. **Departures.** Measurability of the rule and the transfers and existence of the expectations are
   explicit (`TradeMechanism.IsAdmissible`). Rules may be random; the optimal rules are
   deterministic (`TradeMechanism.proposition_3_13_deterministic`). The existence of the multiplier
   in Proposition 3.13 is proved, under the weak form of Assumption 3.3.
