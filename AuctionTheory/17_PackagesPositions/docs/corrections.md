# Corrections and departures: Packages and positions (Chapter 17)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **Proposition 17.1, p. 243.** The book neglects the bid increment `ε`. For a fixed `ε > 0` the
   statement is false: `proposition_17_1_printed_false` has two bidders with gross substitutes and
   `ε = 1`, where truthful reports give bidder 1 a payoff of `1`, his VCG payoff is `2`, and a
   misreport gives him `2`. What holds is `proposition_17_1`: payoffs are within `N ε` of the VCG
   payoffs, the welfare is within `N ε` of the maximum, and no misreport gains more than `2 N ε`.
   `proposition_17_1_limit` makes "`ε` is small" precise: for all small `ε` the allocation is
   exactly efficient, and payoffs, payments and possible gains are within any given `δ`.
2. **Proof of Proposition 17.1, p. 243.** "Then bidder `i` must be a provisional winner" is false
   with the provisional payoff defined on p. 240, which is zero for losers
   (`claim_17_provisional_winner_printed_false`). The argument needs the profit that the proxy
   still aims at, `profitLevel`, and an allowance of `(N - 1) ε` (`claim_17_provisional_winner`).
   The same holds for `π` in (17.2), (17.3) and the formula `max(x(S) - π, 0)` for the bids
   (`claim_17_proxy_bids`).
3. **Lemma 17.1, p. 242.** The book omits the proof. `lemma_17_1` proves the lemma. Monotone
   values and `x(∅) = 0` are not needed, and `I` may be empty. As in the book, `w(I)` is a maximum
   over allocations of all objects to all bidders, so objects may go to bidders outside `I`.
4. **Gross substitutes condition, p. 242.** The book does not say which prices are allowed.
   `GrossSubstitutes` uses nonnegative prices. For monotone values it is the same to allow all
   prices (`grossSubstitutes_iff_all`). `problem_17_2` assumes monotone values as in Chapter 16;
   `problem_17_2_all` does without them if all prices are allowed.
5. **Problem 17.1, p. 247.** `y` and `z` must be less than `1`. For `y = 1` the prices `(1, 1)`
   support the efficient allocation (`problem_17_1_endpoint`). The book describes no auction rules
   for bids on single objects. `problem_17_1` therefore shows for small increments that no final
   prices exist at which both bidders are content with their packages, whatever the allocation.
6. **Problem 17.3, p. 247.** "All other combinations are valued at zero" gives a package with
   additional useless objects the value zero, so the values are not monotone. Both this reading
   (`problem_17_3_b`, for every way of selecting among the most profitable packages) and values
   with free disposal (`problem_17_3_b_monotone`, for proxies that bid on all most profitable
   packages) are treated. The increment is at most `1/2`; bidder 1 gains at least `5 - 7 ε`.
7. **Chapter Notes, p. 248.** The VCG payoff is the largest core payoff of a bidder
   (`claim_17_core_largest`), but not of the seller. For her it is the *smallest* core payoff
   whenever the VCG payoffs are in the core, and the largest is `w(N)` (`claim_17_core_seller`,
   `claim_17_core_seller_printed_false`).
8. **Equation (17.4), p. 245.** This is the total payment for the position, while the bids of the
   GSP and of the generalised English auction are prices per unit. The formula is derived from the
   VCG mechanism of Chapter 16. Bidders may also hold several positions there; the best one counts
   (`posValue`). With equal values several allocations are efficient, and `vcgPay_positions` gives
   the payments for the one that is selected. "All those in positions `k ≥ i` one position lower"
   refers to the bidders who would hold them without bidder `i`.
9. **Proposition 17.2, p. 245.** The book neglects ties. Here bidders leave one at a time, and any
   rule selects among those who plan to leave at the same price. The equilibrium property is
   proved against strategies that depend on the whole history, including the identities of the
   bidders who left. Values need only be nonnegative; independence and the interval `[0, 1]` play
   no role. When the current price exceeds the value, (17.6) names a price below the current one,
   and the bidder leaves at once. With equal values the payments are those of a VCG mechanism that
   selects the same allocation.
10. **Proof of Proposition 17.2, p. 246.** "All other bidders `j ≠ k`" should read `j ≠ i`. The
   book compares position `i` with `i - 1` and adds that the same is true for other positions. The
   complete comparison, also with lower positions, is `menu_optimal`. A bidder with value `x^i`
   who takes position `m < i` pays the price that belongs to the values `x^m, …`, by
   `deviation_payoff`.
11. **Problem 17.5, p. 248.** The book asks for all equilibria. They are the nonnegative bids that
   satisfy the twelve inequalities of `problem_17_5_b_iff`, for every rule that breaks ties. For
   all parameters there are inefficient equilibria (`problem_17_5_b_inefficient`). In the one
   given there bidder 4 bids more than his value. Only pure strategies are considered.
