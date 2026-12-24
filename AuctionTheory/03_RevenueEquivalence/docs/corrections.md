# Corrections and departures: The revenue equivalence principle (Chapter 3)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **Proposition 3.1 (p. 28), the object must be sold.** A reserve price keeps an auction standard
   in the sense of p. 27, but the conclusion then fails: with uniform values the second-price
   auction with reserve price 2 has the equilibrium `β(x) = x`, payment 0 at value 0, and revenue 0
   (`proposition_3_1_reserve_false`). `IsIncreasingEq` requires that equilibrium bids reach the
   reserve price.
2. **Proposition 3.1 (p. 28), "increasing".** It must mean strictly increasing. With a nondecreasing
   equilibrium the revenue can differ (`proposition_3_1_weakly_false`).
3. **Proposition 3.1 (p. 28), expected payments.** Their existence is assumed implicitly and is a
   hypothesis here: interim payments in `IsIncreasingEq`, ex ante payments in `proposition_3_1`.
   Both follow if payments are between 0 and the bid and the values have a finite mean
   (`proposition_3_1_finite_mean`).
4. **Proof of Proposition 3.1 (p. 28).** The first-order condition presumes that `m` is
   differentiable. This is not needed: `equation_3_2` follows from the equilibrium inequalities, and
   the derivative in `equation_3_1` is a consequence.
5. **Equilibrium at the value `ω`.** Equilibria are stated for the values `x ∈ [0, ω)`, which have
   probability one (`IsSymmetricEqBelow`), against all bids. If `ω` is finite, a bidder with value
   `ω` has no optimal bid in the war of attrition and the losers-pay auction (`problem_3_1_top`,
   `problem_3_2_top`), and in the third-price auction the bid (3.5) at `ω` depends on `f(ω)`. The
   all-pay equilibrium holds on `[0, ω]` (`allPay_isSymmetricEq`), and Proposition 3.2 does if `f`
   is positive and left-continuous at `ω` (`proposition_3_2_closed`).
6. **The condition `m(0) = 0` (pp. 30-34).** It is automatic in all auctions of this chapter,
   because nobody pays more than his bid (`PaysAtMostBid.payment_zero`, `entryPayment_zero`).
   Uniqueness is proved among strictly increasing strategies with nonnegative bids.
7. **p. 31, differentiation of (3.4).** The two differentiations presume that `β^III` is continuous.
   This is not assumed in `thirdPrice_first_derivative` and `thirdPrice_necessary`.
8. **p. 32, "the ratio `F/f` is increasing".** Log-concavity of `F` is equivalent to `F/f` being
   nondecreasing, not strictly increasing (`logConcave_iff`). `β^III` is still strictly increasing
   (`thirdPriceBid_strictMonoOn`).
9. **Proposition 3.2 (p. 32), log-concavity.** It is sufficient but not necessary. The exact
   condition is that `x + F(x)/((N-2) f(x))` is strictly increasing (`proposition_3_2_iff`). For
   `F(x) = (x + x¹⁰)/2`, which is not log-concave, there is no increasing equilibrium with three
   bidders, and there is one with four or more (`proposition_3_2_logConcave_role`).
10. **p. 32, "it is not dominated for a bidder to bid above his value".** This needs a positive
   value. With value 0 every positive bid is dominated by the bid 0 (`claim_3_f_zero`).
11. **p. 32, "the gain in the first case is of order `ε²`".** The gain is of order `ε`: only the
   event `x < β(Y₁) < b` has a small probability, and the profit `x - β(Y₂)` does not vanish. With
   three bidders and uniform values the gain is `ε x²/4` and the loss is `ε³/12` (`overbid_uniform`,
   `claim_3_g_printed_false`, `overbidGain_order`). The conclusion that overbidding is optimal is
   correct (`claim_3_g`). It is proved for a value `x` in the range of a `β` that is continuous
   there.
12. **p. 32, `β^I(x) < β^II(x) < β^III(x)`.** This holds for `0 < x < ω`; at `x = 0` the three bids
   are equal. Log-concavity is needed for the equilibrium, not for the inequalities
   (`claim_3_ranking`).
13. **p. 33, the terms with `n = 0`.** `E[Y₁⁽⁰⁾ | Y₁⁽⁰⁾ < x]` has no meaning without rivals. It is
   read as 0: a participant who is alone pays nothing in a second-price auction
   (`firstPriceBid_one`).
14. **p. 34, the first-price auction with an uncertain number of bidders.** The book derives `β`
   from the assumption that an increasing equilibrium exists. It exists iff `p₀ < 1` (`claim_3_j`,
   `claim_3_j_alone`): if a participant is alone for sure, he bids 0 at every value.
15. **p. 33, participation.** Every potential bidder is assumed to take part with positive
   probability, so that his beliefs are defined (`Participation`).
