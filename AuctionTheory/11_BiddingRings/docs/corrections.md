# Corrections and departures: Bidding rings (Chapter 11)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **p. 158 (nonserious bids).** The text lets the other members bid "at or below" the reserve
   price. A bid equal to `r` is a valid bid. If nobody bids more than `r`, a member with a value
   below `r` can get the object with it, at a loss (`nonserious_at_reserve_loss`). Bids below `r`
   never matter (`outcome_congr_of_lt`), and a bid equal to `r` is harmless if somebody bids more
   (`nonserious_at_reserve`). In the model nonserious bids are below `r`.
2. **p. 159 (`m̂_i(x_i) < m_i(x_i)` for `x_i > r`).** The strict inequality needs a second member of
   the ring whose value exceeds `r` with positive probability. `claim_11_j` states this; the weak
   inequality always holds.
3. **(11.2) and Proposition 11.1, p. 161.** On p. 159 `m̂_i(x_i)` is the expected payment at the
   auction when there is a ring. With this meaning the difference `m_i(x_i) - m̂_i(x_i)` is not
   constant: it is zero for `x_i ≤ r` and positive above `r` (`ringGain_not_constant`). For two
   uniform bidders in the ring and `r = 0` it is `x²/2` (`proposition_11_1_printed_false`). Without
   internal payments the ring's mechanism is not incentive compatible (`collusive_not_isIC`), so
   that the revenue equivalence principle does not apply to it. The statement is true if `m̂_i` is
   the *total* payment, to the seller and to the centre, in an incentive compatible mechanism of the
   ring (`proposition_11_1`). There `t_i ≥ 0` is not automatic: it is equivalent to the members'
   willingness to take part. The PAKT satisfies the hypotheses (`pakt_proposition_11_1`).
4. **p. 162 (the lump-sum transfers of the PAKT).** The transfers are defined by (11.2), but (11.2)
   holds for the PAKT with any transfers. The budget is balanced in expected terms iff they add up
   to the spoils of collusion (`claim_11_p`). One such choice is `t_i = E[m_i(X_i) - m̂_i(X_i)]`
   with `m̂_i` as in (11.1) (`fairShare`, `claim_11_p_fairShare`).
5. **p. 163 (the ticket).** The text says that the ticket has a positive imputed value for each
   member and that its sale leaves a surplus "for sure". The imputed value is zero for a member with
   a value of at most `r` (`ticketValue_pos_iff`), and the surplus is only nonnegative; it is
   positive iff two members have values above `r` (`claim_11_r_surplus`). The laws of the imputed
   values can therefore have an atom at zero and no density; `ticketEnv` allows this.
6. **p. 163 (individual rationality with a balanced budget).** Proposition 5.6 gives nonnegative
   payoffs. A member compares with the noncollusive auction and not with zero. `claim_11_r` proves
   that the payoffs are at least the noncollusive ones too.
7. **p. 164 (the density `h^I`).** For an all-inclusive ring there is no second value among `Y₁^I`
   alone. Then `Z^I = 0`, its law is an atom at zero, and there is no density
   (`ringPrice_law_univ`). The formula for the expected selling price holds for every ring with the
   law of `Z^I` in place of `h^I(z) dz` (`claim_11_u`), and as printed if some bidder is outside the
   ring (`claim_11_u_density`).
8. **(11.4), p. 164.** The interior maximum, which the text assumes, exists: some positive reserve
   price is better than none, for every ring and asymmetric bidders (`claim_11_exclusion`), and an
   optimal one exists if the values have finite means (`exists_ringOptimal`). If the supports `[0,
   ω_i]` differ, `G` need not be differentiable at the upper ends `ω_i`, and `equation_11_4`
   excludes these points.
9. **p. 165 (cases (i) and (ii)).** `Z^J ≠ Z^I` iff the smaller of `Y₁^I` and `X_{I+1}` exceeds
   `Y₁^{N∖J}`. In case (ii) the condition `Y₁^I > Y₁^{N∖J}` has to be added: with ties `Z^I = Y₁^I <
   X_{I+1}` can hold while `Y₁^{N∖J} = Y₁^I`, and then `Z^J = Z^I`. With this addition the two cases
   are exhaustive (`claim_11_w`); ties have probability zero.
10. **Proposition 11.2, p. 165.** The proof shows that the derivative of the expected selling price
   with the larger ring is nonnegative at `r*`. This is local and gives neither `r** ≥ r*` nor the
   strict increase that the proposition states. `proposition_11_2` proves the strict inequality for
   all optimal reserve prices, by a global argument: the difference of the two revenue functions is
   strictly increasing in the reserve price on `(0, ω)`. The common support `[0, ω]`, called a
   matter of notation on p. 157, is needed for this. With different supports only a weak comparison
   holds (`claim_11_x`); for uniform values on `[0, 1]` and `[0, 1/4]` the optimal reserve price is
   `1/2` with and without the ring (`proposition_11_2_different_supports`).
11. **Proof of Proposition 11.3, p. 167.** The upper limit of the integral in `Π(z, x)` is printed
   as `1`; it should be `ω`, or `∞` (`claim_11_pakt_derivative`). The proof compares only bids of
   the form `β(z)`. `proposition_11_3` covers all bids, including those above `β(ω)`, and assumes a
   finite mean, without which the expected receipts of a loser need not be finite. The conditional
   expectation has no meaning at `x = 0`, where the bid is `0`.
12. **Problem 11.2, p. 168.** The equilibria are not unique. The game is the first-price auction
   with equal chances in a tie, no reserve price, and all real bids, of which negative ones cannot
   win. The answer "no" to (b)(ii) presumes that bidder 3 does not bid more than his value
   (`problem_11_2_b_ii`). With such bids, which are weakly dominated, there is an equilibrium in
   which bidder 2 alone bids for the cartel, but the cartel does not gain
   (`problem_11_2_b_ii_dominated`).
13. **Problem 11.3, p. 168.** The problem does not say which knockout is meant. Both are solved: the
   second-price PAKT of §11.1.1 (`problem_11_3`) and the first-price PAKT of §11.2
   (`problem_11_3_first_price`).
14. **Problem 11.4 (b), p. 169.** The answer "no" presumes that both bidders must take part. If both
   values are below `1/3` the bidders lose in total, and a cartel that could withdraw both of them
   after learning the values would gain `1/81` in expectation (`problem_11_4_b_refusal`). A tie is
   broken with equal chances.
15. **Finite means and ties (throughout).** Statements about total expected payments, profits and
   revenue assume that the values have finite means, which is automatic if `ω_i < ∞`. Where the text
   neglects ties, the statements hold at every profile of values if this is true, and almost surely
   otherwise.
