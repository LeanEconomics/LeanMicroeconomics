# Source map: Bidding rings (Chapter 11)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapter 11 (pp. 157-169). Lean names are relative to `Krishna.BiddingRings`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Introduction (pp. 157-158)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 157 | collusion, cartels, the antitrust cases of the 1980s | not formalised (verbal) |
| p. 157 | the setting of Chapter 5: independent private values, asymmetric bidders, a common interval `[0, ω]` | `ValueDist` and `Env.ofDists` of the earlier chapters; the intervals `[0, ω_i]` may differ and may be unbounded unless a statement says otherwise |
| p. 158 | a ring makes bidders asymmetric; second-price auctions remain tractable | not formalised (verbal) |

## §11.1 Collusion in second-price auctions: gains and losses (pp. 158-160)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 158 | the ring `I ⊆ N`; `Y₁^S`; the representative | a `Finset` `C` of bidders; `topOr r S` is `max {Y₁^S, r}`; `ringTop`, `repChance`, `ringBids` |
| p. 158 | the ring maximizes its profit by giving the object to the member who values it most | `ringPayoff`, `claim_11_a_ring` |
| p. 158 | for an outsider it is weakly dominant to bid his value | `claim_11_a_outsider` |
| p. 158 | for the ring it is weakly dominant to submit the bid `Y₁^I` | `claim_11_a_ring`, `claim_11_a_ring_strict` |
| p. 158 | the other members bid at or below the reserve price | `outcome_congr_of_lt`, `nonserious_at_reserve`; a bid equal to `r` can do harm: `nonserious_at_reserve_loss` |
| pp. 158-159 | the winning member pays `P̂_I = max {Y₁^{N∖I}, r}` instead of `P_i = max {Y₁^{N∖i}, r}` | `collusive`, `claim_11_b_member`, `claim_11_d_gain`, `claim_11_d_ring_profit`, `claim_11_d_member_le` |
| p. 159 | `m̂_i(x_i) ≤ m_i(x_i)`, with strict inequality for `x_i > r` | `claim_11_j` |
| (11.1), p. 159 | the contribution `t_i(x_i) = m_i(x_i) - m̂_i(x_i)` | `ringGain`, `equation_11_1`, `ringGain_sign` |
| p. 159 | the spoils of collusion `t_I = ∑ E[t_i(X_i)]` | `spoils`, `spoils_pos` |
| p. 159 | cartels in markets have a positive externality on outsiders | not formalised (verbal comparison) |
| p. 159 | an outsider's probability of winning is unaffected | `q_collusive`, `claim_11_k` |
| p. 159, display | an outsider's price is unaffected: `max {Y₁^I, Y₁^{N∖I∖j}, r} = max {Y₁^{N∖j}, r}` | `claim_11_b_display`, `claim_11_b_outsider` |
| p. 159 | `m̂_j(x_j) = m_j(x_j)` and the same profits for outsiders | `claim_11_k`; at every profile of values: `claim_11_c_profit` |
| p. 159 | the gains of the ring are equal to the loss of the seller | `claim_11_e` (at every profile), `claim_11_l` (expected) |
| p. 160 | a larger ring: `P̂_J ≤ P̂_I` | `claim_11_f_price` |
| p. 160 | each original member pays less, strictly with positive probability | `claim_11_f_profits`, `claim_11_m_member` |
| p. 160 | the new member pays less | `claim_11_m_joiner` |
| p. 160 | the profits of the ring rise at the expense of the seller | `claim_11_f_profits`, `claim_11_m_spoils` |
| p. 160, summary | outsiders are unaffected; the most effective ring includes all bidders | `claim_11_k`, `claim_11_m_all` |

## §11.1.1 Efficient collusion (pp. 160-161)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 160 | the ring centre, the internal mechanism, efficient collusion | `withInternal` |
| p. 161 | the allocation rule `Q^r` is the same with and without the ring, neglecting ties | `claim_11_same_allocation`, `collusive_of_no_tie`, `q_collusive` |
| (11.2), p. 161 | the expected payments differ by constants `t_i`; `t_j = 0` for outsiders; `t_i ≥ 0` for members | `proposition_11_1` for the total payments, `proposition_11_1_sum`; with `m̂_i` as in (11.1): `proposition_11_1_printed_false`, `ringGain_not_constant` |
| Proposition 11.1, p. 161 | the gains depend on the identity but not on the value; outsiders are unaffected | `proposition_11_1`; instance: `pakt_proposition_11_1` |
| p. 161 | an internal mechanism is needed | `collusive_not_isIC` |
| p. 161 | the agreement is self-enforcing in a second-price auction | `claim_11_i_second_price`, `claim_11_i_price_exceeds` |

## Preauction knockouts (pp. 162-163)

| Source | Claim | Lean |
| --- | --- | --- |
| Figure 11.1, p. 162 | a bidding ring | illustration; `paktPayoff` |
| p. 162 | the second-price PAKT, `τ_i = P_i - P̂_I`, lump-sum transfers `t_i` | `paktFee`, `paktPayoff`, `paktReceipt`, `pakt` |
| p. 162 | the budget is balanced in expected terms | `claim_11_p` (iff `∑ t_i = t_I`), `fairShare`, `claim_11_p_fairShare` |
| p. 162 | in particular realizations there are deficits and surpluses | `claim_11_q_no_receipts`, `claim_11_q`, `claim_11_q_example` |
| p. 162 | truthful reports are weakly dominant; the PAKT is incentive compatible | `claim_11_n`, `claim_11_n_strict`, `claim_11_n_isIC` |
| p. 162 | for a member it is as in an ordinary second-price auction | `paktPayoff_truthful`, `claim_11_o`, `claim_11_o_interim` |
| p. 163 | the PAKT is individually rational | `claim_11_n_isIR` |
| p. 163 | it is not an ex post balanced budget mechanism | `claim_11_q` |

## A balanced budget mechanism (p. 163)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 163 | the ticket and its imputed value | `ticketValue`, `ticketValue_pos_iff`, `ticketValue_strictMono`, `ticketValue_univ`, `ticketEnv` |
| p. 163 | the sale of the ticket by a second-price auction leaves a surplus | `claim_11_r_surplus` |
| p. 163 | there is an efficient, incentive compatible, individually rational mechanism that balances the budget ex post | `ticketPayoff`, `claim_11_r` (by Proposition 5.6) |
| p. 163 | in it truth-telling is not a dominant strategy | `claim_11_s` |
| p. 163 | the trade-off between the PAKT and the balanced budget mechanism | `claim_11_n`, `claim_11_q`, `claim_11_r`, `claim_11_s` |

## §11.1.2 Reserve prices in the face of collusion (pp. 163-166)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 163 | the seller's instrument is the reserve price | not formalised (verbal) |
| (11.3), p. 164 | `Z^I` | `ringPrice`, `exists_ringPrice_eq` |
| p. 164 | the object is sold iff `Y₁^N ≥ r`, at the price `max {Z^I, r}` | `claim_11_t` |
| p. 164 | `G(y) = ∏ F_j(y)` and its density `g` | `topCdf`, `topCdf_eq`, `topPdf`, `hasDerivAt_topCdf` |
| p. 164 | `H^I` and its density `h^I` | `ringPriceCdf`, `ringPriceCdf_eq`, `ringPrice_law_absolutelyContinuous`; no density for the all-inclusive ring: `ringPrice_law_univ` |
| p. 164, display | the expected selling price | `ringRevenue`, `claim_11_u`, `claim_11_u_density`, `ringRevenue_eq` |
| p. 164 | there is an interior maximum | `exists_ringOptimal`, `claim_11_exclusion`, `ringOptimal_mem` |
| (11.4), p. 164 | the first-order condition | `hasDerivAt_ringRevenue`, `equation_11_4` |
| p. 164 | with no cartel and symmetric bidders the optimal reserve price is that of Chapter 2 | `claim_11_v` |
| (11.5), p. 164 | `Z^J` | `ringPrice` with the larger ring |
| p. 165 | the cases in which `Z^J` and `Z^I` differ | `claim_11_w` |
| p. 165 | `Z^J ≤ Z^I`; `H^I` stochastically dominates `H^J` | `ringPrice_anti`, `claim_11_dominance` |
| p. 165 | the derivative of the revenue with `J` at `r*` is nonnegative; `r** ≥ r*` | `hasDerivAt_ringRevenue` with `claim_11_dominance`; `claim_11_x` |
| Proposition 11.2, p. 165 | a larger ring raises the optimal reserve price | `proposition_11_2`, `proposition_11_2_general`; with different supports: `claim_11_x`, `proposition_11_2_different_supports` |
| Example 11.1, pp. 165-166 | two uniform values: `r* = 1/2`, `r** = 1/√3` | `example_11_1` |

## §11.2 Collusion in first-price auctions (pp. 166-168)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 166 | the agreement is not self-enforcing in a first-price auction | `claim_11_first_price_cheating` |
| p. 166 | enforcement by repeated play or coercion; asymmetry when the ring is not all-inclusive | not formalised (verbal) |
| p. 167 | the first-price PAKT | `firstPricePakt`, `firstPricePakt_payoff` |
| Proposition 11.3, p. 167 | `β(x) = (1/N) E[Y₁^{(N)} ∣ Y₁^{(N)} < x]` is a symmetric equilibrium | `proposition_11_3` |
| p. 167 | the extension to a reserve price `r > 0` | `knockoutBid`, `proposition_11_3_reserve` |
| p. 167, proof | the expected profit from the report `z` and its derivative | `claim_11_pakt_derivative`, `knockout_interim`, `knockoutValue_le` |
| pp. 167-168, proof | the formula for `β`, its derivative, and the substitution | `knockoutBid_mul`, `knockoutBid_hasDerivAt`, `claim_11_pakt_derivative` |
| p. 168 | the knockout elicits the private information; the highest value wins | `knockoutBid_strict`, `claim_11_pakt_efficient` |
| p. 168 | the budget is always balanced | `claim_11_pakt_balanced` |
| p. 168 | members gain from taking part (not in the text) | `claim_11_pakt_payoff` |

## Problems (pp. 168-169)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 11.1 (a), p. 168 | `r* = 1/2`, `Π* = (N - 1 + 2^{-N})/(N + 1)` | `problem_11_1_a` |
| Problem 11.1 (b), p. 168 | `r** = (N + 1)^{-1/N}`, `Π** = (N/(N + 1)) (N + 1)^{-1/N}` | `problem_11_1_b`, `cartelReserve` |
| Problem 11.1 (c), p. 168 | `Π** > Π*/2` for all `N ≥ 2` | `problem_11_1_c` |
| Problem 11.2 (a), p. 168 | an equilibrium in mixed strategies; there is none in pure strategies | `problem_11_2_a`, `problem_11_2_a_no_pure` |
| Problem 11.2 (b)(i), p. 168 | an equilibrium with the cartel, and its gain `1/16` | `problem_11_2_b_i`, `problem_11_2_gain` |
| Problem 11.2 (b)(ii), p. 168 | the cartel cannot ensure that only one member bids, if bidder 3 does not bid more than his value | `problem_11_2_b_ii`; without the proviso: `problem_11_2_b_ii_dominated` |
| Problem 11.3, p. 168 | the PAKT with two uniform bidders: truthful reports, transfers of `1/6` | `problem_11_3`; with the first-price PAKT, `β(x) = x/3`: `problem_11_3_first_price` |
| Problem 11.4 (a), p. 169 | the symmetric equilibrium `β(x) = x/3 + 1/6` | `problem_11_4_a` |
| Problem 11.4 (b), p. 169 | the bidders cannot gain by collusion; the seller always gets `1/3` | `problem_11_4_b`; if a cartel could withdraw both bidders: `problem_11_4_b_refusal` |
| Chapter notes, p. 169 | references | not formalised |
