# Corrections and departures: Asymmetries and other complications (Chapter 8)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **Example 8.1, p. 114 (linear best reply).** The text says that if bidder 2 bids `k x₂`, a linear
   strategy is optimal for bidder 1. The solution `4 k x₁ / (8 k - 3)` of the first-order condition
   exceeds `k`, the highest bid of bidder 2, for `x₁` near `1` if `k < 7/8`, and there the formula
   for the payoff does not apply. The claim is proved for `7/8 ≤ k ≤ 1` (`example_8_1_best_reply`).
   The equilibrium with `k = 7/8` is not affected; it is optimal against all bids, and no other
   `k > 0` gives an equilibrium (`example_8_1_equilibrium`).
2. **Example 8.2, p. 117 (no regret).** The text says that `β₁(x₁) > β₂(x₂)` if and only if
   `E[v₁(x₁, x₂, S)] > β₂(x₂)`. Because bids are capped at `1` this fails if `x₂ = 1`: at
   `x₁ = x₂ = 1` there is a tie, and bidder 1 would gain by a higher bid
   (`example_8_2_regret_printed_false`). It holds for `x₂ < 1` (`lt_cappedBid_iff`). The exception
   has probability zero, so the strategies form an equilibrium (`example_8_2_hidden`,
   `example_8_2_open`).
3. **Example 8.2, p. 117 (concavity).** The inequality between the conditional expected prices is
   printed as strict for all `x₁` and `x₂`. It is strict if and only if
   `x₁ / (1 - α) < x₂ < (x₁ + α) / (1 - α)` (`example_8_2_conditional`), and an equality for example
   at `x₁ = 1/2`, `x₂ = 1/4` (`example_8_2_conditional_printed_false`). The conclusion on the
   expected revenue holds strictly (`example_8_2`).
4. **Example 8.2, p. 117 (`α < 2/3`).** This restriction is not needed: the example holds for all
   `0 < α < 1`. For `α < 2/3` the bid of the signal `0` without disclosure is below the cap
   (`claim_8_2_two_thirds`).
5. **p. 118 (symmetric equilibrium and dominated strategies).** The text assumes the symmetric model
   of Chapter 6. Values only need to be nonnegative and nondecreasing in both signals
   (`claim_8_2_symmetric`). For Bayesian-Nash equilibria they are also bounded and measurable, so
   that expected payoffs exist. That bidder 1 never drops out is dominated if for some signal `x`
   the object is always worth less than `1` to him (`claim_8_2_never_drops_dominated`).
6. **Example 8.3, p. 119 (bounds).** The strict inequalities `u(x, 0) < β₁(x) < u(x, 1)` are stated
   for all `x`, but `β₁(0) = u(0, 0)` and `β₁(ω) = u(ω, ω)` (`example_8_3_bounds_printed_false`).
   They hold at interior signals, and weak inequalities hold everywhere (`example_8_3_bounds`). A
   strategy is undominated if and only if the weak inequalities hold (`duel_undominated_iff`).
7. **Example 8.4, p. 120 (bounds).** The same applies: the strict inequalities fail at the signals
   `0` and `1` for all `z'` and `z''` (`example_8_4_bounds_printed_false`). The strategies are
   undominated if `z''` is close enough to `z'` (`example_8_4_undominated`). For the values of
   Figure 8.2 with `z' = 1/4` and `z'' = 3/4` the strategy of bidder 1 is dominated
   (`example_8_4_dominated`), so the continuum of undominated equilibria needs the restriction to
   close points (`example_8_4_continuum`).
8. **Proposition 8.1, p. 121 (assumptions).** The mean of `X₁` is assumed to be finite; the values
   may be unbounded. The condition `X₁ ≤ x` has probability zero at `x = 0`, where the bid is set to
   `0`. Optimality is proved against all bids and, for bidder 2, all mixed strategies
   (`proposition_8_1`).
9. **p. 121 (range of the signal).** The text has "for all `z ∈ [0, E[X₁]]`" after (8.1). Here `z`
   is a signal, so the range is `[0, ω]`; the bids `β(z)` are in `[0, E[X₁]]` (`equation_8_3`).
10. **Example 8.5, p. 123 (derivative).** The text says that the derivative of the expected payment
   is negative for all `r > 0`. It is `-r² + r⁴`, which is negative for `0 < r < 1` and zero at
   `r = 1`; for `r > 1` nothing is sold and the payment is constant (`example_8_5_derivative`,
   `example_8_5_derivative_printed_false`). The reserve price `0` is optimal, and every `r > 0` is
   strictly worse (`example_8_5`). The density is unbounded near the origin and is `0` on the axes.
11. **p. 124 (the event `Y₂ < r < Y₁`).** The text says that this event is rarer with affiliated
   values than with independent values. For two bidders its probability is at most that with
   independent values and the same marginal distributions (`claim_8_4_rarer`). For three bidders
   this is false in general: there is a symmetric affiliated density on the unit cube for which the
   event with `r = 1/2` has the probability `3/40`, against `27/1000` with independent values
   (`claim_8_4_rarer_printed_false`).
12. **p. 124 (entry fees).** The text says that a similar conclusion holds for entry fees, since
   they exclude buyers as well. This is true for sufficiently strong affiliation: if two bidders
   have the same value, no reserve price and no entry fee raises the revenue
   (`claim_8_4_entry_fee`). It is not true in Example 8.5. There every bidder with a value of at
   least `9 e` gains by entering, whoever else enters, if entrants bid their values
   (`small_fee_entry`), and then for `0 < e < 1/198` the expected revenue exceeds `4/15`, the
   highest revenue for any reserve price (`claim_8_4_small_fee`). The fees are of the first order in
   `e`, and the loss from bidders who stay out is of the second order. The theorem holds for all
   sets of entrants that contain the values of at least `9 e`; the existence of an equilibrium with
   the fee is not claimed.
13. **Example 8.6, pp. 124-125 (size of the fee).** The text considers a small fee. There is no
   symmetric equilibrium in monotonic strategies for all `0 < e < 1` (`example_8_6`), and there is
   one for `1 ≤ e < 2` (`example_8_6_monotonic`). The value `1` lies in both parts of the support,
   has probability zero, and is excluded, because the conditional distribution of the rival's value
   is not determined there. A negative bid means that the bidder stays out.
14. **Problem 8.1, p. 125 (assumptions).** The reserve price need not be small; `0 < r ≤ ω`
   suffices, and `ω` may be infinite. As in Chapter 6 the conditional density and distribution are
   assumed regular enough for `L(· given x)` to be defined by (6.7) (`FirstPriceRegular`). The
   formula (8.4) is stated on the signals for which `L(· given x)` is a distribution function
   (`SymmetricModel.bidDomain`), which contain all interior signals (`problem_8_1`).
15. **Problem 8.2, p. 125 (scope and method).** The problem asks for some `x > r` and suggests a
   computation. The result is proved for every number `n ≥ 2` of bidders, with `x < 1`, by exact
   estimates (`problem_8_2`).
16. **Problem 8.3, p. 126 (increasing strategies).** There is no equilibrium even in nondecreasing
   undominated strategies (`problem_8_3`). An undominated strategy of bidders 2 and 3 is to bid the
   value, except that a bidder with the value `0` may also stay out (`problem_8_3_undominated`). The
   bound `2/3` is sharp: for `p ≤ 2/3` there is an undominated equilibrium in strictly increasing
   strategies (`problem_8_3_sharp`).
17. **Conventions.** Ties are broken at random. A bid below the reserve price, or a negative bid if
   there is none, means that the bidder does not take part. In the English auction of Example 8.1
   strategies are exit prices that depend on the history of exits.
