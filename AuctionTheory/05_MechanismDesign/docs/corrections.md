# Corrections and departures: Mechanism design (Chapter 5)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **§5.1.2, p. 65 (characterisation of incentive compatibility).** The text says that a mechanism
   is incentive compatible iff every `q_i` is nondecreasing. This is false
   (`isIC_iff_monotone_printed_false`): a single buyer who always gets the object and pays what he
   reports gains by reporting `0`. The payments must also satisfy (5.7), as the text itself says on
   p. 68. `DirectMechanism.isIC_iff` proves: incentive compatible iff every `q_i` is nondecreasing
   and (5.7) holds.
2. **p. 83 (convex functions).** The statement that every convex function is absolutely continuous
   fails on a closed interval, because a convex function can jump at an end point
   (`convex_absolutelyContinuous_printed_false`). The equilibrium payoff function is absolutely
   continuous, end points included (`payoff_absolutelyContinuous`), because its slopes `q_i` are
   bounded. (5.7) is proved without this theorem.
3. **§5.1, p. 61 (the set `Δ`).** The text defines `Δ` as the set of probability distributions over
   the buyers. The optimal mechanism keeps the object with positive probability, so the
   probabilities may add up to less than one. `saleAlloc` is the set of nonnegative vectors with sum
   at most `1`.
4. **(5.11), p. 68.** `E[ψ_i(X_i)] = 0` needs a finite mean, which is automatic if `ω_i` is finite.
   For `F(x) = 1 - 1/(1 + x)` on `[0, ∞)` the virtual valuation is the constant `-1`
   (`equation_5_11_printed_false`). All results on expected revenue assume finite means; `ω_i = ∞`
   is allowed.
5. **(5.10) and regularity, p. 68.** The value of a density at the single point `0` is arbitrary, so
   `ψ_i(0)` has no meaning. `Regular` asks that `ψ_i` is strictly increasing in the interior of the
   support; the results use `ψ_i` on `(0, ω_i]`. The convention for the optimal mechanism is that a
   buyer with the value `0` neither gets the object nor pays, which has no effect on expected
   values.
6. **(5.14), p. 69.** The condition `Q_i(x) > 0 ⇔ ψ_i(x_i) = max_j ψ_j(x_j) ≥ 0` forces every buyer
   with a maximal virtual valuation to get the object with positive probability and does not say
   that the probabilities add up to one. `IsOptimalAllocation` asks that a buyer with a positive
   probability has a maximal nonnegative virtual valuation, and that the object is sold for sure if
   some virtual valuation is positive. Ties may be broken in any measurable way.
7. **`y_i(x_{-i})`, p. 69.** If no value of buyer `i` wins against `x_{-i}`, the set in the
   definition is empty and its infimum is not a value. The statements about `threshold` treat this
   case separately; the buyer then never gets the object and never pays.
8. **Proposition 5.3, p. 70.** The displayed allocation rule does not say what happens if the
   highest virtual valuation is negative. A rule that always sells the object can satisfy both
   lines, but it is never optimal (`proposition_5_3_printed_false`, `always_sell_not_optimal`).
   `proposition_5_3` uses the rule (5.14), by which the seller then keeps the object.
9. **p. 72 (positive surplus).** It is not true that all buyers with positive values have a positive
   surplus. In every regular problem the values up to the reserve price `r_i* = ψ_i⁻¹(0)` have the
   payoff `0` (`positive_surplus_printed_false`). `claim_5_surplus` proves that the expected payoff
   is positive for the values above `r_i*`.
10. **pp. 73-74 (conditional expectations).** The comparison of (5.17) and (5.18) on the events `X₁
   ≥ r*` and `X₁ < r*` is stated with integrals over the events, that is, with both sides multiplied
   by the probability of the event, which is positive (`claim_5_conditional_accept`,
   `claim_5_conditional_reject`).
11. **p. 76 (VCG payment in the auction context).** The text says that `M_i^V(x)` is positive iff
   `x_i ≥ max_{j ≠ i} x_j`. This fails if all other values are `0`, and in ties it depends on the
   rule (`vcg_positive_printed_false`). For every efficient rule `M_i^V(x) = Q_i(x) max_{j ≠ i} x_j`
   (`claim_5_vcg_secondPrice`).
12. **§5.3, pp. 75-79 (setting).** The results are proved for any bounded set of feasible
   allocations, not only for the sale of one object, because bilateral trade and Problems 5.3 and
   5.4 need this. The laws of the values need not have densities; they have finite means. The
   function `U_i^V` is nondecreasing, and the VCG mechanism is individually rational, if feasible
   quantities are nonnegative (`vcg_convex_monotone`, `claim_5_vcg`). Without this the type with the
   lowest payoff need not be `α_i`; `proposition_5_6_general` uses a type with the lowest payoff as
   the base.
13. **Proposition 5.5, p. 76 (ties).** Two efficient mechanisms may break ties differently. At a
   value `x_i` the comparison of expected payments holds for the VCG mechanism with the same
   allocation rule, and for any other efficient rule except at countably many values
   (`proposition_5_5`). The comparison of ex ante expected payments holds for each agent if the laws
   have no atoms, and for the total always (`proposition_5_5_exAnte`).
14. **Proposition 5.6, p. 77 ("expected surplus").** The surplus of the VCG mechanism must be
   nonnegative, not positive, as in the display on p. 78. `proposition_5_6` states this.
15. **Proposition 5.7, p. 79 (assumptions on the supports).** The text assumes `v̲ < c̄` and `v̄ ≥
   c̲`. If `v̄ = c̲`, trade is never efficient except with probability zero, and never trading has
   all the properties (`proposition_5_7_printed_false`). `proposition_5_7` assumes `v̄ > c̲`.
16. **§5.3.3, p. 79 (quantities).** The good may be traded with a probability `p` between `0` and
   `1`, and a mechanism is efficient if `p = 1` whenever `V > C`, as in the text; nothing is
   required for `V ≤ C`. Payments have finite expectations. "Full support" means that every interval
   of possible values has positive probability.
17. **p. 80 (payoffs in the VCG mechanism).** A buyer with a value `v > v̲` has a positive expected
   payoff only if also `v > c̲`, since otherwise he never trades (`buyer_payoff_printed_false`).
   Similarly for the seller, `c < c̄` and `c < v̄`. `claim_5_trade_payoffs` has both conditions.
18. **p. 80 (deficit of the VCG mechanism).** With trade the deficit is `min {V, c̄} - max {C, v̲}`.
   It equals `V - C` iff `V ≤ c̄` and `C ≥ v̲`, and otherwise it is smaller; it is zero if `V = v̲`
   or `C = c̄` (`trade_deficit_printed_false`, `claim_5_trade_deficit`). The expected deficit is
   positive, so the proof of Proposition 5.7 is not affected.
19. **Regularity of mechanisms.** The expectations (5.1) and (5.2) must exist. This is the
   assumption `DirectMechanism.IsRegular`, and for the expected revenue the rules are measurable
   (`DirectMechanism.IsMeasurable`). In §5.2 the integrability of `m_i(X_i)` is proved, not assumed.
20. **Problem 5.2.a, p. 81.** The optimal reserve price is `1/2` for `k < k*` and `(1 + k)/2` for `k
   > k*`, where `k* ≈ 0.413` is a root of `11k³ - 9k² - 3k + 2`. The revenue is not concave in `r`,
   so the first-order condition alone does not give the answer: `r = 1/2` satisfies it also for `k*
   < k < 1/2`.
21. **Problem 5.3.c, p. 81.** The VCG mechanism (5.22) for the sale of the whole firm compares with
   an outside option of `0`. Relative to the shares it is not individually rational
   (`problem_5_3_c_not_ir`). If the shares are taken into account, an allocation is a change of the
   shares, which can be negative, and the type with the lowest gain is `1/2`; `problem_5_3_c_shares`
   gives the payments with this base type.
22. **Problem 5.4, p. 81.** The loser's payoff is `-α` times his own value, so an allocation is a
   vector of quantities `1` for the winner and `-α` for the loser (`licenseAlloc`). In the
   first-price auction and in the VCG mechanism a firm with a low value is worse off than if no
   license were sold; the statement about individual rationality in `problem_5_4_c` is for this
   outside option and so holds also for the weaker one that the rival gets the license.
