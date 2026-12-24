# Corrections and departures: Qualifications and extensions (Chapter 4)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **Proposition 4.1 (p. 38), assumptions.** The expected revenue of the second-price auction must
   be finite, for example because the values have a finite mean, which matters if `ω = ∞`
   (`proposition_4_1`, `proposition_4_1_lintegral`). The book takes an increasing and
   differentiable `γ` with `γ(0) = 0` as given. Existence is proved for every distribution of
   values (`utilityEq_exists`), and the inequality holds for every increasing symmetric
   equilibrium; its continuity, differentiability and `γ(0) = 0` are conclusions
   (`utilityEq_continuousOn`, `equation_4_2`, `utilityEq_zero`).
2. **Utility of losses (p. 38).** The book defines `u` on `[0, ∞)`, but bids above the value can
   cause losses. Here `u` is a strictly increasing function on the real line that is concave on
   `[0, ∞)`; each `u` on `[0, ∞)` can be extended in this way (`lossExtension`). The results do not
   depend on the extension.
3. **Equation (4.5) (p. 39).** The hypothesis `β(x) > γ(x)` never holds (`claim_4_1_d`). The
   implication is true as stated (`equation_4_5`).
4. **Example 4.1 (p. 40), "Since `F_α ≤ F`".** Stochastic dominance does not imply higher
   first-price bids: `dominance_not_higher_bids` gives a distribution that dominates the uniform one
   and has a lower bid at `x = 1/4`. The conclusion is right because `F_α` dominates `F` in terms of
   the reverse hazard rate (`powDist_reverse_hazard`), or by Proposition 4.1
   (`example_4_1_revenue`).
5. **Example 4.2 (p. 41), "risk premium".** The amount `ρ(z)` is the sure price that is equivalent
   to the random price `Y₁` given `Y₁ < z`. The premium in the usual sense is
   `ρ(z) - E[Y₁ : Y₁ < z] > 0` (`example_4_2_premium`).
6. **Problem 4.2 (p. 58), "higher".** For a concave `φ` the bids are at least as high; they are
   higher at every `x > 0` if `φ` is strictly concave (`problem_4_2`). A linear `φ` leaves the
   equilibrium unchanged (`problem_4_2_linear`).
7. **§4.2 (p. 42), default.** The book does not say who gets the object if the winner defaults.
   Here nobody does, and the penalty is a number `δ`, positive in Proposition 4.2 and nonnegative
   where existence of an equilibrium is shown.
8. **Proposition 4.2 (p. 42).** The strategy `min{x, w}` is not dominant. If the highest competing
   bid equals the budget `w < x`, a bid above `w` wins for sure at the affordable price `w`, but the
   bid `w` only wins the tie with some probability. No strategy is optimal against all bids at all
   types (`proposition_4_2_printed_false`). The bid is optimal against all bids whose highest is
   not exactly `w`, and against all bids if `x ≤ w` (`proposition_4_2`). With types that have a
   density it is an equilibrium, optimal at every type (`proposition_4_2_equilibrium`).
9. **Equation (4.12) (p. 44).** The integral `∫ m^II(x'', 1) f^II(x'') dx''` is the ex ante expected
   payment of one bidder and equals `E[Y₂] / N`, not `E[Y₂]`. The factor `N` of (2.7) is missing
   (`equation_4_12_printed_false`). The expected revenue is `E[Y₂]` (`equation_4_12`).
10. **"It must be that `β(x) < x`" (p. 44).** Types that never win can bid more than their value.
   With two bidders and types uniform on `[1/2, 1] × [3/4, 1]` there is an equilibrium with
   `β(x) = (x + 1/2) / 2`, which exceeds `x` for `x < 1/2` (`claim_4_2_f_printed_false`). The claim
   holds for `x ∈ (0, 1]` if `Prob[min{X, W} < z] > 0` for all `z > 0`; then `β(0) = 0`
   (`claim_4_2_f`).
11. **The value `x'` (p. 44).** A value with `β(x') = min{β(x), w}` exists if `β` is continuous and
   `w ≥ β(0)` (`equation_4_13_equal_type`). Neither is assumed in (4.15) and Proposition 4.3, which
   use the largest value whose bid is at most `min{β(x), w}` (`equalValue`). No density of `F^I` is
   assumed.
12. **`F^I(x) < F^II(x)` for all `x ∈ (0, 1)` (p. 45).** This holds if the types have full support
   in `[0, 1]²` (`claim_4_2_h`). In general the inequality is weak (`claim_4_2_g`), and there are
   equilibria with `F^I = F^II` (`claim_4_2_h_printed_false`).
13. **Proposition 4.3 (p. 45).** The strict inequality requires that budgets bind with positive
   probability. It holds if and only if `Prob[W < X] > 0` (`proposition_4_3_iff`). If values are
   uniform and the budget is uniform on `[x, 1]` given the value `x`, the equilibrium
   `β(x) = (N - 1) x / N` exists and the revenues are equal (`proposition_4_3_printed_false`).
14. **Existence in §4.2.2 (p. 44).** The book assumes an equilibrium `min{β(x), w}` and states no
   conditions for it. `proposition_4_3_example` gives, for each `N ≥ 2`, a law of types with full
   support and binding budgets for which `min{(N - 1) x / N, w}` is an equilibrium.
15. **§4.3.1 (p. 46), increasing and differentiable strategies.** The book assumes these properties.
   Here an equilibrium is any pair of measurable strategies, optimal at every value in `[0, ω_i]`
   against all bids, with ties broken by a fair lottery. The strategies are then strictly increasing
   and continuous on `(0, ω_i]`, and their inverses are differentiable on `(0, b̄)`
   (`firstPriceEq_strictMonoOn`, `firstPriceEq_continuousOn`, `equation_4_18`).
16. **§4.3.1 (p. 46), `β_1(0) = β_2(0) = 0`.** A bidder with value 0 makes no positive bid
   (`firstPriceEq_zero`). He can also stay out, which is a negative bid here, so that `β_i(0) = 0`
   holds for nonnegative bids only.
17. **Solutions of (4.18) (p. 47).** `equation_4_18_sufficient` states the boundary conditions
   `φ_i(0) = 0` and `φ_i(b̄) = ω_i`, and in addition continuity on `[0, b̄]` and `b < φ_i(b) < ω_i`
   for `0 < b < b̄`.
18. **Proof of Proposition 4.4 (pp. 47-48).** From `H_1 ≤ H_2` near `b̄` and `H_1(b̄) = H_2(b̄)` the
   book infers `h_1(b) > h_2(b)` for all `b` close to `b̄`. This does not follow: the inequality
   holds at some `b` arbitrarily close to `b̄` only. The proposition is true (`proposition_4_4`).
   The proof here compares `log H_1 - log H_2` on the interval between a supposed violation and
   `b̄`, and covers both cases for `ω_1` and `ω_2` at once.
19. **Intuition for Proposition 4.4 (pp. 48-49).** A bidder who faces a distribution of competing
   bids that is higher in terms of the reverse hazard rate bids at least as much (`claim_4_3_c`).
   That the same bid cannot be optimal in both situations needs distributions that are
   differentiable at this bid (`claim_4_3_c_strict`).
20. **Equation (4.27) (p. 50).** The formula is `0/0` for `ω_1 = ω_2`, where `k_i = 0`, and at `x =
   0`. `uniformBid` is `x / (1 + √(1 - k_i x²))`, which agrees with (4.27) otherwise
   (`equation_4_27`) and is `x/2` for `ω_1 = ω_2` (`uniformBid_symmetric`).
21. **Footnote 2 (p. 50), uniqueness.** It holds among all measurable strategies at all positive
   values. At the value 0 every bid that is not positive is possible (`equation_4_27_unique`).
22. **End of Example 4.3 (p. 52), "for all `ω_1` and `ω_2`".** The first-price auction has the higher
   expected revenue for all `ω_1 ≠ ω_2` (`claim_4_3_d`). For `ω_1 = ω_2` the expected revenues are
   the same (`claim_4_3_d_symmetric`).
23. **Example 4.4 (p. 53), the value `x_1 = 1`.** The strategies are optimal at all `x_1 ∈ (1, 2]`
   and all `x_2 ∈ [0, 2]` (`example_4_4_equilibrium`). At `x_1 = 1` the bid `β_1(1) = 0` ties with
   the bids of bidder 2 at the atom `X_2 = 0`. With a fair lottery a slightly higher bid is better,
   and there is no optimal bid (`example_4_4_printed_false`, `atomFamily_no_best_reply`). This value
   has probability zero.
24. **Section 4.3.3 (p. 53), `β_1 ≠ β_2`.** The book infers different strategies from different
   distributions without an argument. The step is `firstPriceEq_F_eq`. Proposition 4.5 is proved for
   two bidders in the first-price auction, as in the text, without assuming continuous or increasing
   strategies (`proposition_4_5_first`), and for any number of bidders in the second-price auction
   (`proposition_4_5_second`). There "always" means almost surely for nonnegative values.
25. **Section 4.4 (p. 54), the condition `E[X_1] ≠ E[X_2]`.** It is not needed. `F_1 ≠ F_2` is
   enough for Proposition 4.6, and an efficient equilibrium with nondecreasing strategies exists if
   and only if `F_1 = F_2` (`proposition_4_6`, `proposition_4_6_iff`). The book's argument at the
   highest value uses the expected values (`claim_4_4_a`); here (4.31) is used at all values.
26. **Section 4.4, the game.** Bids are measurable, nonnegative and nondecreasing in the value,
   resale prices are between 0 and `ω`, and ties in the auction are broken by a fair lottery. An
   offer that is rejected stands for making no offer. Offers are accepted or rejected if this is
   strictly better; an indifferent bidder can do either, also at random. The results hold for a weak
   equilibrium notion (`IsSellerOfferEq`, `IsBuyerOfferEq`) that every perfect Bayesian equilibrium
   satisfies (`IsSellerOfferPBE.isEq`, `IsBuyerOfferPBE.isEq`). Both notions have instances
   (`sellerRevealing_isPBE`, `buyerRevealing_isPBE`).
27. **Equation (4.29) (p. 55).** It is proved for strictly increasing strategies and offers at the
   rival's revealed value. In an efficient equilibrium (4.30) and (4.31) for both bidders force
   `φ_j(β_i(x)) = x`, so that there is no resale in it (`equation_4_31`). (4.30) is stated for
   almost every value.
28. **The pooling case (p. 57).** The book gives a sketch for continuous strategies. The proof here
   needs no continuity. If the rival makes the same bid `c` at all values in an interval, efficiency
   forces a bidder with a value inside this interval to bid less than `c` if the winner makes the
   offer, and more than `c` if the loser makes it (`sellerEq_bid_lt_of_pool`,
   `buyerEq_lt_bid_of_pool`). Either contradicts the incentive constraints (`sellerEq_no_pool`,
   `buyerEq_no_pool`). So the two variants are not identical in this step: the inequality between
   the bids is reversed.
29. **Problem 4.3 (a) (p. 58).** As in Example 4.4 the strategies are optimal at all values except
   `x_1 = 1`, where bidder 1 has no optimal bid (`problem_4_3_a`, `problem_4_3_a_printed_false`).
30. **Problem 4.4 (p. 58).** Correct as printed. At values below 1 the bid `β_1(x)` is below the
   reserve price, so that bidder 1 stays out.
31. **Problem 4.5 (a) (p. 58), ties.** The equilibrium depends on what bidder 2 does at the value 0.
   Here he stays out (`problem_4_5_a`). If he bids 0, and ties are broken by a fair lottery, the
   same strategies are not an equilibrium, because bidder 1 makes the bid 0 with probability `1/2`
   (`problem_4_5_a_tie`).
