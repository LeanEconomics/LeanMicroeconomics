# Corrections and departures: Multiunit auctions with private values (Chapters 12-13)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **(12.1), (12.3) and (13.2), pp. 174, 177, 186.** Demand functions are printed with the range
   `{1, ..., K}` and as a maximum over a set that is empty at prices above all bids. The range must
   include `0`, and the maximum of the empty set is `0`: `equation_12_1`, `equation_12_1_range`,
   `equation_12_3`, `equation_13_2`.
2. **p. 177, market-clearing prices.** "Any price lying between the highest losing bid and the
   lowest winning bid equates demand and supply." With (12.1), demand equals `K` exactly for the
   prices above the highest losing bid and up to the lowest winning bid (`demand_eq_supply_iff`). At
   the highest losing bid itself, which is the price of the uniform-price auction, more than `K`
   units are demanded: `claim_12_clearing_printed_false`.
3. **p. 177, the number of units won.** "Bidder `i` wins exactly `k > 0` units if and only if `b_k >
   c_{K-k+1}` and `b_{k+1} < c_{K-k}`." If there are ties, bidder `i` can win `k` units although one
   of the inequalities is an equality. The two strict inequalities characterise that he wins exactly
   `k` units however ties are broken: `claim_12_units_iff`. It also covers `k = 0` and `k = K`,
   where only one of the inequalities remains.
4. **p. 178, `p = max_i b^i_{k_i+1}`.** A bidder who wins all `K` units has no bid `b_{K+1}`; he is
   left out of the maximum: `claim_12_price_b`. For the same reason the first formula, `p =
   max(b_{k+1}, c_{K-k+1})`, is `p = c_1` for `k = K`: `claim_12_price_a`.
5. **p. 180, the multiunit Dutch auction.** "With private values the information acquired from the
   fact that one bidder is willing to buy at some price, while available, is irrelevant." This is
   false, and so is the statement of p. 187 that "any equilibrium in the discriminatory auction is
   equivalent to an equilibrium in the multiunit Dutch auction". Two units, three bidders who want
   one unit each, values independent and uniform on `[0, 1]`: bidding `x (3 - 2 x) / (3 (2 - x))` is
   an equilibrium of the discriminatory auction, and no equilibrium of the Dutch auction, with
   strategies that may depend on the history in any way, has almost surely the same allocation and
   payments. After the first sale its price reveals an upper bound on the value of the remaining
   rival, and claiming the last unit earlier is profitable for some types; as this ends the auction,
   it cannot be deterred. `claim_13_dutch_printed_false`. What is true is outcome equivalence for
   given bid vectors: `claim_12_dutch`.
6. **p. 180, the multiunit English auction.** "Once again, with private values, this information is
   irrelevant." False: `claim_12_english_information_printed_false` has two units and two bidders
   with independent private values such that truthful bidding is an equilibrium of the uniform-price
   auction, but the same behaviour is not an equilibrium of the English auction. A bidder who sees
   that his rival has given up one unit gains if he gives up a unit too and so ends the auction at a
   low price. What is true is outcome equivalence for given bid vectors: `claim_12_english`.
7. **pp. 186-187, equilibria of open auctions.** Of the three statements "any equilibrium in the
   sealed-bid auction is outcome equivalent to an equilibrium of the open auction", that on the
   Vickrey and Ausubel auctions is proved (`claim_13_vickrey_ausubel`). That on the discriminatory
   and Dutch auctions is false (`claim_13_dutch_printed_false`), and so is that on the uniform-price
   and English auctions: `claim_13_english_equivalence_printed_false`. There are two units and two
   bidders with independent values from the same distribution. With `u` uniform on `[0, 1]`, a
   bidder has the values `(u, 0)`, `(10, 0)`, `(2 + u, 2)` or `(10, 8)` with equal probabilities,
   and the bids `(u, 0)`, `(10, 0)`, `(2 + u, 1)` and `(10, 3)` form a symmetric undominated
   equilibrium of the uniform-price auction. In an English auction with the same outcomes, one of
   the bidders must give up a unit at the price `0` exactly if one of the first two cases applies.
   The opponent with the values `(10, 8)` learns this, and then gains by giving up a unit at the
   price `1` instead of `3`.
8. **pp. 180, 182, weak equivalences.** The text explains by interdependent values that the
   equivalences between open and sealed-bid auctions are only weak. With more than one unit they
   fail to be strategic even if all values are commonly known, since strategies can react to the
   behaviour of others: `claim_12_dutch_not_strategic`, `claim_12_english_not_strategic`,
   `claim_12_ausubel_not_strategic` (two units, two bidders).
9. **pp. 181-182, residual supplies in the example.** `s^{-1}(20) = 1`, `s^{-1}(24) = 2`,
   `s^{-1}(28) = 3`, `s^{-3}(28) = 1`, `s^{-2}(32) = 1` and `s^{-3}(32) = 2` are not the values
   given by (12.1) and (12.2), which are `0, 1, 2, 0, 0, 1`: a bidder with the bid `p` still demands
   the unit at the price `p`. The printed numbers are the residual supplies just above these prices.
   `example_12_residualSupply_printed_false`, `example_12_supplyAbove`, `residualSupply_eventually`.
   The sales and prices of the text are right: `example_12_ausubel`, `example_12_ausubel_payment`.
10. **p. 187, prices of the successive units.** The price of the `k`-th of the `n` units won is
   defined as `c_{K-n+k}`, "by definition `p_1 ≤ ... ≤ p_n`". But `c` is decreasing, so these prices
   are decreasing: `claim_13_prices_printed_false`. The price of the `k`-th unit must be
   `c_{K-k+1}`, as on p. 178: `claim_13_prices_monotone`. The sum (13.3) is the same:
   `equation_13_3`. In the proof of Proposition 13.1 on p. 188, `c_{K-n+k}` is moreover used for `k
   > n`, where the index exceeds `K`; with `c_{K-k+1}` the inequalities are right:
   `claim_13_truthful_signs`.
11. **p. 188, end of the proof of Proposition 13.1.** The units forgone by winning `l < n` units are
   those with `l < k ≤ n`, not `k < n`, and the surplus from them is nonnegative, not always
   positive.
12. **Proposition 13.1, p. 188.** Weak dominance is proved in the sense of Appendix F, that is,
   truthful bidding is never worse than another strategy and for every other strategy it is better
   in some case. It holds for every joint distribution of the values, also for asymmetric bidders.
13. **(13.4), p. 189.** "`x_k^i > x_l^j` if and only if `β_k^i(x^i) > β_l^j(x^j)`" is sufficient,
   but only "if `x_k^i > x_l^j` then `β_k^i(x^i) > β_l^j(x^j)`" is necessary for efficiency: units
   of equal value may get different bids. `equation_13_4`, `equation_13_4_printed_false`.
14. **Proposition 13.3, p. 190.** As printed, with efficiency for every realization of the values,
   it is false: `proposition_13_3_printed_false` has a standard auction with an ex post equilibrium
   that is always efficient, although the bids are not a function of the marginal values. The bid
   for a unit of value `1` depends there on the other value. This is possible only where bids jump,
   hence only at countably many values: `proposition_13_3_countable`. The proposition is true for
   continuous strategies (`proposition_13_3_continuous`), and it is true for independent values with
   full support if efficiency and the formula `β_k^i(x^i) = β(x_k^i)` are required with probability
   one (`proposition_13_3`). The equilibrium condition is not needed for any of this.
15. **Proposition 13.3, "increasing".** It must mean strictly increasing:
   `claim_13_weakly_increasing_false`.
16. **Model of the open auctions.** They are formalised as games in which a strategy says, for every
   public history, down to (or up to) which price each remaining unit is claimed. The price moves to
   the next planned exit or purchase. Several events at the same price are possible, so that a
   bidder can react at once. Ties at the end are broken uniformly. The Dutch auction starts at a
   price `top`, which must be at least as high as all bids in `claim_12_dutch`.
17. **Added hypotheses.** There are at least two bidders where competing bids or a losing bid are
   used, and `K ≥ 1` where there is a price. Bids are nonnegative. Strategies are measurable where
   expected payoffs of equilibria are compared.
18. **pp. 191-192, weakly dominated bids.** "Bidding `b_k > x_k` is weakly dominated" and "bidding
   `b_1 < x_1` is weakly dominated" fail in special cases with ties: with three units and the values
   `(10, 10, 4)`, the bids `(5, 5, 5)` are not dominated, because holding many of the tied bids
   helps in the lottery among them (`claim_13_dominated_printed_false`). Both statements are true
   unless an excessive bid is equal to another bid of the same bidder that is below the value of its
   unit: `claim_13_overbid`, `claim_13_first_unit`. With two units no exception is needed:
   `claim_13_undominated_two` shows that the undominated bid vectors are those with `b_1 = x_1` and
   `b_2 ≤ x_2`.
19. **p. 193, the derivative at `b_2 = x_2`.** It is `-(H_2(x_2) - H_1(x_2))`, and it is said to be
   negative "since `H_1` stochastically dominates `H_2`". Dominance only gives that it is not
   positive; it is negative if and only if `P(c_2 ≤ x_2 < c_1) > 0`: `claim_13_derivative_at_value`.
   This is the case for `0 < x_2 < ω` if the rivals' first bids are truthful and the values have
   full support: `claim_13_derivative_neg`. In Problem 13.3 the two distributions can be equal, and
   then there is an equilibrium without shading (`problem_13_3_truthful`). The formula (13.5) itself
   needs a density of `c_1` only: `equation_13_5`.
20. **p. 194, "every bid other than that for the first unit may determine the price".** This is
   false if there are few bidders. With four units and two bidders a bidder always wins two units if
   his rival bids for two units only, and his second bid never matters.
21. **Proposition 13.4, p. 194.** For the same reason the second sentence of the proposition is
   false: with `K = 4`, `N = 2` and values that are the order statistics of four uniform draws,
   bidding `(x_1, x_2, 0, 0)` is a symmetric undominated equilibrium:
   `proposition_13_4_printed_false`. True is: in every undominated equilibrium, symmetric or not,
   with or without mass points, almost all types bid less than the marginal value for the units `k ≥
   max {2, K - N + 2}`, that is for all units after the first if `N ≥ K`: `proposition_13_4`,
   `proposition_13_4_two`. For the other units only `b_k ≤ x_k` holds. "Almost all" is needed, since
   `b_k = x_k` if `x_k = 0`. The values must have full support (`problem_13_3_truthful`), and the
   bids must not contain the ties described above for weakly dominated bids; with two units there is
   no such condition.
22. **Proposition 13.5, p. 194.** Inefficient means: with positive probability some way of breaking
   ties leads to an inefficient allocation. `proposition_13_5` holds for every undominated
   equilibrium with `K ≥ 2` and `N ≥ 2`, also where Proposition 13.4 fails, and for asymmetric
   bidders.
23. **Example 13.1, p. 195, low revenue.** "Low revenue equilibria of this sort cannot arise if the
   number of bidders exceeds the number of units for sale." This is true for undominated equilibria:
   the price is positive almost surely, and it is at least the `(K + 1)`-th highest first value if
   first bids are truthful (`claim_13_low_revenue`). For equilibria in general it is false: for any
   `N ≥ K` there is an ex post equilibrium with the price `0`, in which `K` bidders bid `ω` for one
   unit each and nobody else bids (`claim_13_low_revenue_printed_false`).
24. **(13.6), p. 196.** The maxima need not exist. `equation_13_6` proves `sup β_1 = sup β_2`, and
   that a highest value of `β_2` is also the highest value of `β_1`. The distribution of the bids
   may have mass points.
25. **(13.8)-(13.10), p. 197.** They are proved for every equilibrium, with any number of bidders,
   if the competing bids have no mass points and their distribution functions are differentiable at
   the bid in question. For (13.9) the bid `b_2`, and for (13.10) the bid `b`, must be positive,
   because at zero it cannot be lowered.
26. **p. 197, separability.** "Whenever `b_1 > b_2`, the bids are completely separable in the
   values." The first-order conditions imply this only if each of them has a single solution for the
   given value: `claim_13_separable`. With several solutions `b_2 = β_2(x)` could depend on `x_1`.
27. **p. 198, bids on the second unit.** The book refers to Proposition 4.4.
   `claim_13_second_unit_aggressive` is proved directly, without differentiable or monotone bid
   functions: every best bid for a second unit of value `x` exceeds every best bid for a first unit
   of value `x`.
28. **Proposition 13.6, p. 199.** `proposition_13_6` is about symmetric equilibria, to which the
   analysis of the book is confined, and has hypotheses that the book leaves implicit: the bids have
   no mass points, the density of the values is bounded, and whenever `b_1 > b_2` both bids are best
   bids if the constraint `b_1 ≥ b_2` is neglected (`SeparableBids`). The first-order conditions
   (13.8) and (13.9) give this only if they are sufficient; it holds if the distribution functions
   of the bids are log-concave (`separableBids_of_logConcave`). "The difference is small" means that
   both values are close to some `x` with `0 < x < ω`, and "the difference is large" that `x_2` is
   close to `0` for given `x_1`. That demands are downward sloping for small `x_2` does not need the
   condition on the reverse hazard rates: `claim_13_sloping`.
29. **p. 200, slope of the iso-bid lines.** By (13.10) the slope of the lines on which the same flat
   demand `b` is submitted is `- h_2(b) / h_1(b)`, not `- h_1(b) / h_2(b)`, if `x_1` is on the
   horizontal axis as in Figure 13.5: `claim_13_isobid`, `claim_13_isobid_printed_false`.
30. **Proposition 13.7, p. 200.** `proposition_13_7` holds for every equilibrium with `K ≥ 2` and `N
   ≥ 2`, also with asymmetric bidders, mass points and dominated strategies. "Inefficient" has the
   same meaning as in Proposition 13.5. The proof does not use Proposition 13.6: one increasing bid
   function for all units would have to be a best reply both to the highest and to the `K`-th
   highest rival value, which is impossible.
31. **§13.5.2, p. 200.** The distribution of the values must have no mass points, and the bid of the
   value `0` is `0`. The equilibrium is proved against all bid vectors, not only against bids for
   one unit: `claim_13_single_discriminatory`.
32. **Problem 13.3, p. 201.** Since `X_1 ≥ X_2`, equal marginal distributions imply `X_1 = X_2`
   almost surely (`problem_13_3_degenerate`), so that the value vector has no density, contrary to
   the model of the chapter (`problem_13_3_no_density`). The strategy `(x_1, γ(x_1))` is optimal for
   the types with `x_1 = x_2`, which have probability one: `problem_13_3`. The strategy `(x_1,
   γ(x_2))`, which is almost surely the same, is optimal for all types, and undominated:
   `problem_13_3_everywhere`. "Increasing" can be weak.
