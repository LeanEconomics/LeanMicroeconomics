# Source map: Revenue in multiunit auctions (Chapter 14)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapter 14 (pp. 203-211). Lean names are relative to `Krishna.MultiunitRevenue`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Chapter 14: Some Revenue Considerations (p. 203)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 203 | Review of revenue equivalence for a single object | Not formalised here (Chapters 3 and 5) |
| p. 203 | In Example 13.1 the uniform-price auction has zero revenue, the discriminatory and the Vickrey auction have positive revenue | `claim_14_example_13_1`, `discriminatory_revenue_pos`, `vickrey_revenue_pos` |

## Section 14.1: Revenue Equivalence in Multiunit Auctions (pp. 204-206)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 204 | Independent, not necessarily identically distributed value vectors in `𝒳` (inequality corrected) | `Krishna.MultiunitPrivate.valueSet`, `convex_valueSet` |
| p. 204 | Auction forms, probabilities `q_k^i(z^i)` of winning unit `k`, expected payments `m^i(z^i)` | `AuctionForm`, `AuctionForm.winProb`, `AuctionForm.allocProb`, `AuctionForm.expPay` |
| p. 204, footnote 1 | `q_k - q_{k+1}` is the probability of winning exactly `k` units, and `q_K` that of all units | `AuctionForm.footnote_14_1` |
| p. 204 | The auctions of Chapter 12 are auction forms | `ofFormat`, `ofFormat_game`, `isRegular_of_bounded` |
| p. 204 | The expected payoff is `q^i(z^i) · x^i - m^i(z^i)` | `AuctionForm.interim_eq` |
| (14.1), p. 204 | Equilibrium condition | `equation_14_1` |
| (14.2), p. 204 | The payoff function `U^i` as a maximum | `maxPayoff`, `equation_14_2` |
| (14.3), p. 205 | `U^i(z) ≥ U^i(x) + q^i(x) · (z - x)` | `equation_14_3` |
| p. 205 | `U^i` is convex and continuous | `claim_14_payoff_convex` |
| p. 205 | `q^i(x)` is perpendicular to the supporting hyperplane (made precise) | `claim_14_normal` |
| (14.4), p. 205 | A convex function on an interval is absolutely continuous (continuity needed), and the integral of its derivative | `claim_14_convex_line`, `claim_14_convex_line_printed_false`, `equation_14_4` |
| pp. 205-206 | The derivative of `V^i` is `q^i(t x) · x` where it exists | `equation_14_4` |
| (14.5), p. 206 | `U^i(x) = U^i(0) + ∫₀¹ q^i(t x) · x dt` | `equation_14_5` |
| Proposition 14.1, p. 206 | Same allocation rule: payoffs and payments differ by additive constants | `proposition_14_1`, `payoff_equivalence`, `claim_14_direct` |
| Proposition 14.1, p. 206 | Allocation probabilities that agree almost everywhere | `proposition_14_1_ae` |
| pp. 204, 206 | With `m^i(0) = 0` the expected payments and the revenues are the same | `proposition_14_1_zero`, `claim_14_revenue`, `expRevenue_eq` |
| p. 206 | Single-unit demand: the three auctions are efficient and revenue equivalent | `claim_14_single_equilibria`, `claim_14_single_allocation`, `claim_14_single_payments`, `claim_14_single_revenue`, `single_instance` |
| p. 206 | With multiunit demand only the Vickrey auction is generally efficient | `claim_14_multiunit_inefficient`; `Krishna.MultiunitPrivate.proposition_13_5`, `Krishna.MultiunitPrivate.proposition_13_7` |
| p. 206 | No general ranking of the revenues (stated without an example in the book) | `claim_14_no_ranking`, `strong_revenue`, `flat_example_revenue` |

## Section 14.2: Revenue Equivalence with Multiunit Demand: An Example (pp. 206-211)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 206 | Three units, two bidders with two values each | `IsSecondUnitLaw`, `threeValue`, `twoBidForm` |
| p. 206 | Each bidder is assured of one unit (needs positive first bids) | `twoBid_eq_format`, `claim_14_discriminatory_threeBids_printed_false` |
| pp. 206-208 | It is efficient that the higher second value wins the third unit | `claim_14_efficient`, `twoBid_efficient` |
| p. 207 | Vickrey auction: truthful bidding is dominant | `claim_14_vickrey_dominant`, `claim_14_vickrey_equilibrium`, `claim_14_vickrey_threeBids` |
| (14.6), p. 207 | Expected payment in the Vickrey auction, independent of `x_1` | `equation_14_6`, `lowMean`, `lowMean_eq` |
| Example 14.1, p. 207 | `X_1`, `X_2` are the order statistics of two uniform draws | `lowerUniform`, `lowerUniform_isSecondUnitLaw` |
| Example 14.1, p. 207 | `E[R^V] = E[Y] = 1/5`, with `Y` the lowest of four uniform draws | `example_14_1_vickrey_revenue`, `example_14_1_lowest`, `example_14_1_revenue` |
| p. 207 | Uniform-price auction: truthful first bids are weakly dominant | `Krishna.MultiunitPrivate.claim_13_first_unit`, `claim_14_uniform_threeBids` |
| p. 208 | An equilibrium with increasing second bids is efficient | `twoBid_efficient` |
| (14.7), p. 208 | By revenue equivalence, the expected payment is that in the Vickrey auction | `equation_14_7`, `twoBid_equivalence` |
| (14.8), p. 208 | Direct formula for the expected payment | `equation_14_8` |
| p. 208 | The integral equation for `β`; necessity | `uniformBid_equation`, `claim_14_uniform_unique`, `equation_integral_unique` |
| (14.9), p. 208 | The differential equation, and its only solution | `equation_14_9`, `equation_14_9_unique` |
| (14.10), pp. 208-209 | The solution with the integrating factor `L(y \| z)` (corrected) | `equation_14_10`, `equation_14_10_printed_false`, `claim_14_integrating_factor` |
| p. 209 | `β` is increasing | `uniformBid_strictMonoOn` |
| p. 209 | `(x_1, β(x_2))` is a symmetric equilibrium | `claim_14_uniform_equilibrium`, `claim_14_uniform_threeBids` |
| Example 14.1, p. 209 | `β(z) = z²`, and the revenue is `3 E[Y²] = 1/5` | `example_14_1_uniformBid`, `example_14_1_uniform`, `example_14_1_uniform_revenue` |
| p. 209 | Discriminatory auction: demands are flat in every equilibrium | `claim_14_flat_demand`, `claim_14_flat_equilibrium` |
| pp. 209-210 | An equilibrium with increasing bids is efficient | `twoBid_efficient` |
| (14.11), p. 210 | By revenue equivalence, the expected payment is that in the Vickrey auction | `equation_14_11` |
| (14.12), p. 210 | Direct formula for the expected payment | `equation_14_12` |
| (14.13), p. 210 | The bid function; necessity | `discriminatoryBid`, `equation_14_13` |
| p. 210 | `β` is increasing | `discriminatoryBid_strictMonoOn` |
| p. 210 | `(β(x_2), β(x_2))` is a symmetric equilibrium | `claim_14_discriminatory_equilibrium`, `claim_14_discriminatory_threeBids` |
| Example 14.1, p. 210 | `β(z) = (z² - (2/3) z³) / (1 + 2 z - z²)` | `example_14_1_discriminatoryBid`, `example_14_1_discriminatory` |
| Example 14.1, p. 210 | `m^D(x) = x_2² - (2/3) x_2³` | `example_14_1_payment`, `example_14_1_payments` |
| Example 14.1, p. 211 | The ex ante payment is `1/10` (density missing in the integral) | `example_14_1_exAnte`, `example_14_1_exAnte_printed_false` |
| Example 14.1, p. 211 | The expected revenue is `1/5` | `example_14_1_revenue`, `claim_14_same_revenue` |

## Chapter notes (p. 211)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 211 | The integral does not depend on the smooth path from `0` to `x` | `claim_14_path_independent`, `subgradient_path` |
| p. 211 | The integral does not depend on the selection from the subgradient mapping | `claim_14_selection` |
