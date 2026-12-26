# Corrections and departures: Existence of equilibrium in first-price auctions (Appendix G)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **(G.1), p. 300.** The number `k` of other bidders who bid exactly `b^t` is random, but it stands
   outside of the probability. The second term should be the sum over `k ≥ 1` of `1 / (k + 1)` times
   the probability that the highest other bid is `b^t` and is made by exactly `k` bidders
   (`equation_G_1`). With three bidders no fixed number `k` makes the printed formula true in
   general (`equation_G_1_printed_false`).
2. **Lemma G.1, p. 301.** The lemma is false for arbitrary strategies `β_{-i}`
   (`lemma_G_1_printed_false`). If two allowed bids never win, both are best responses at all low
   values, and a higher value can have a lower best response. The error in the proof is the
   statement that `b_i'` cannot be a best response if a lower bid has the same chance of winning.
   This is true only if that chance is positive. The lemma holds if the bid `0` wins with positive
   probability (`lemma_G_1`). In every equilibrium with discrete bids this condition is satisfied
   (`discreteEq_winChance_zero_pos`).
3. **p. 301, after Lemma G.1.** For the same reason a strategy that is a best response need not be
   nondecreasing (`claim_G_e_printed_false`). It is if the bid `0` wins with positive probability
   (`claim_G_e`).
4. **p. 301, after (G.4).** The bid at the cutoff `α_i^t` need not be `b^{t-1}` or `b^t`. If two
   cutoffs coincide, as `α_i²` and `α_i³` in Figure G.1, the bid at this point can be higher
   (`claim_G_cutoff_printed_false`). The statement holds for a cutoff that differs from its
   neighbours (`claim_G_cutoff`).
5. **p. 302, convexity of `Γ_i(α_{-i})`.** The set is convex, but this is not equivalent to the
   convexity of the set of values at which one bid is optimal, which is what follows trivially from
   (G.2) (`claim_G_f`). The average of two vectors of cutoffs can prescribe, at some value, a bid
   that neither of them prescribes there. The proof given here shows that the best responses are the
   maximizers of a concave function of the cutoffs (`claim_G_g`).
6. **p. 303, statement of Kakutani's theorem.** The text does not say in which space the set `Z`
   lies. The formal statement is for subsets of a real normed space of any dimension
   (`kakutani_fixed_point`). The application is to vectors of cutoffs.
7. **p. 303, "uniform almost everywhere".** What is proved is that the convergence is uniform
   outside of sets of arbitrarily small probability (`claim_G_j`), as in Egorov's theorem. With two
   bidders the limiting strategies are continuous, and the convergence is uniform everywhere
   (`claim_G_j_two`). With more bidders convergence that is uniform outside of a set of probability
   zero is not claimed.
8. **p. 303, the limit of the equilibria.** The book only describes this step. The proof here does
   not derive strict monotonicity from uniform convergence. It shows that in the limit every bidder
   wins his ties, so that the probabilities of winning can add up to one only if there are no ties
   (`IsGridLimit.unique_winner`, `IsGridLimit.no_atoms`). Strict monotonicity needs at least two
   bidders: a single bidder always bids `0`.
9. **Existence theorem, hypotheses.** `firstPrice_equilibrium_exists_general` needs no densities. It
   suffices that the values are independent, have no atoms, and are close to `0` with positive
   probability for every bidder. The highest values `ω_i` can differ.
