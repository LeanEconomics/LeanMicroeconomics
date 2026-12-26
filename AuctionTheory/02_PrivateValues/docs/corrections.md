# Corrections and departures: Private value auctions (Chapters 1-2)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **§1.3, p. 4 (English and second-price auctions).** The text says that the two auctions are not
   strategically equivalent. This needs at least three bidders. With two, the first exit ends the
   auction, a strategy amounts to its initial exit price, and the clock auction is strategically
   equivalent to the second-price auction (`claim_1_f`). `claim_1_e` proves the printed claim with
   three bidders.
2. **Proposition 2.1, p. 13 (number of bidders).** Dominance in the sense of Appendix F asks for a
   strict gain somewhere over every other strategy. This holds for bidding one's value if there are
   at least two bidders, values are nonnegative and bids are nonnegative numbers
   (`proposition_2_1`). With one bidder it fails, because all bids win at the price `0`
   (`proposition_2_1_one_bidder`). That no other strategy does better holds for all real values and
   bids and for every reserve price (`proposition_2_1_reserve`).
3. **§1.3, p. 4 (dominance in the English auction).** Staying in until one's value is optimal
   against all strategies of the others (`claim_1_c`), but the strict part of Appendix F's
   definition is not claimed: strategies that differ only after histories that cannot occur are
   duplicates. `claim_1_c_strict` gives the strict comparison with any other fixed exit price.
4. **p. 14 (`β(0) = 0`).** The text argues that a bidder with value `0` would never submit a
   positive bid, since he would make a loss if he won. In an increasing equilibrium he wins with
   probability zero at the bid `β(0)`, so his own optimality does not rule out `β(0) > 0`. The
   conclusion is right: it follows from optimality at small positive values (`claim_2_e`).
5. **(2.2), p. 14.** The first-order condition divides by `β'`, so `equation_2_2` assumes
   `β'(z) ≠ 0`. For the equilibrium strategy this is proved (`firstPriceBid_hasDerivAt`). (2.3) does
   not need it.
6. **Proposition 2.2, p. 15 (uniqueness).** "Symmetric equilibrium strategies are given by" is read
   as two statements: `β^I` is a symmetric equilibrium, and it is the only one among the strategies
   that are strictly increasing on `[0, ω]` with nonnegative bids (`proposition_2_2_unique`), the
   class considered in the book's derivation. Differentiability is not needed.
7. **Bids and reserve prices.** A bid is any real number, and a bid below the reserve price does not
   win. Without a reserve price (`r = 0`) negative bids stand for staying out. Equilibria are
   therefore optimal against all nonnegative bids and against staying out. The dominance statement
   of Proposition 2.1 uses nonnegative bids only, since with the option to stay out a bidder with
   value `0` would have duplicate strategies.
8. **Strategies outside `[0, ω]`.** Values are modelled as real numbers and equilibrium is required
   at the values in `[0, ω]`. The conditional expectation in (2.4) is undefined at `x = 0`, where
   `firstPriceBid` is `0`, the limit. The closed form of Example 2.2 is `0/0` at `x = 0`, so
   `example_2_2` states the bid `0` there.
9. **Finite mean.** §2.1 assumes `E[X] < ∞`. Proposition 2.2 and (2.1) do not need it. `claim_2_i`
   (`β(x) ≤ E[Y₁]`) assumes it.
10. **The Dutch auction, p. 4.** The clock starts at a price `top` and a strategy is a closed set of
   prices at which the bidder claims the object. The matching sealed-bid auction has bids up to
   `top` and allows staying out, which corresponds to never claiming the object. If several bidders
   claim it at the same price, each gets it with equal probability, as with tied sealed bids.
11. **The English auction, pp. 2, 4.** The price rises continuously from `0` and exits are observed
   at once. After an exit the others may leave at the same price. If all remaining bidders leave
   together, the object goes to each of them with equal probability at that price.
12. **§2.5, p. 21 (`β(r) = r`).** A symmetric equilibrium of the first-price auction with a reserve
   price `r` need not satisfy `β(r) = r`: a bidder with value exactly `r` earns `0` in any case and
   may stay out (`claim_2_l_printed_false`). What is necessary is `β(r) ≤ r` and `β(x) → r` as `x`
   falls to `r`, and `β(r) = r` if a bidder with value `r` takes part (`claim_2_l`).
13. **Propositions 2.3 and 2.4 (finite mean).** Both hold without the assumption `E[X] < ∞` of §2.1.
   If the expected second-highest value is infinite, both expected revenues are infinite
   (`proposition_2_3_lintegral`). (2.6), (2.7) and the comparison of expected utilities are stated
   for a finite expected second-highest value, which a finite mean implies.
14. **p. 21 (second-order stochastic dominance).** Appendix B compares distributions on the same
   interval, but the first-price revenue ranges over `(0, E[Y₁])` and the second-price revenue over
   `(0, ω)`. `proposition_2_4_dominance` therefore uses all functions that are concave on `[0, ω]`.
15. **p. 22 (exclusion principle for `x₀ = 0`).** The text assumes that the hazard rate is bounded
   near `0`. Then `r = 0` is a strict local minimum (`claim_2_r`). The conclusion that some
   positive reserve price is better than none does not need the assumption (`claim_2_s`).
16. **(2.12), p. 23 (existence).** An optimal reserve price exists if the values have a finite mean
   (`exists_optimal_reserve`). Otherwise it need not, even if the expected revenue is finite: for
   two bidders with `F(x) = 1 - 1/(1 + x)` and `x₀ = 0` the revenue increases in the reserve price
   without end (`optimal_reserve_needs_mean`).
17. **p. 23 (increasing hazard rate, independence of `N`).** "Increasing" may be read weakly: with
   a nondecreasing hazard rate a solution of (2.12) is the only optimal reserve price. (2.12) never
   involves `N`, but it may have several solutions in general. That the optimum does not depend on
   the number of bidders is proved for a nondecreasing hazard rate (`claim_2_t`).
18. **p. 23 (gain of order `r`).** The statement that a small reserve price brings a gain of order
   `r` with probability `2F(r)(1 - F(r))` is a heuristic. `claim_2_u` and `claim_2_u_prob` give the
   exact change of the revenue at given values and the probabilities.
19. **pp. 23-24 (entry fees).** The fee `r G(r)` is computed for bidders who do not observe how many
   others have entered, and this is the model used here: entry and bid are chosen together. In the
   first-price auction the bids are lower than with the reserve price `r`, by `r G(r)/G(x)`; the
   expected payments including the fee are the same. Every fee `e ≥ 0` equals `r G(r)` for exactly
   one `r ≥ 0`. A fee of `ω` or more excludes all bidders (`claim_2_z`).
20. **Problem 2.3a, p. 25 (supports).** The claim for all `x` in `[0, ω]` needs `ω ≤ ω*`. This
   follows if the reverse hazard rates are compared on all of `(0, ω)` (`problem_2_3_a_support`),
   but not if they are compared on `(0, ω*)` only.
21. **Problem 2.4, p. 25.** The highest rival bid counts as `0` in the payment if it is negative,
   that is, if all others stay out.
22. **Problem 2.5, pp. 25-26 (offers).** The result depends on how the winner behaves when he infers
   that the loser has a lower value. If he then makes no offer, or only offers at or above his own
   value, `β` is an equilibrium. Offers below his own value that he expects to be rejected are also
   optimal for him, but they make it profitable to underbid and buy the object from the winner
   (`problem_2_5_offers_matter`). A bidder who overbids and resells does not lose either: his payoff
   is exactly the equilibrium payoff (`problem_2_5_overbid`).
