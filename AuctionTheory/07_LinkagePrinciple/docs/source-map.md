# Source map: The revenue ranking (linkage) principle (Chapter 7)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapter 7 (pp. 105-112). Lean names are relative to `Krishna.LinkagePrinciple`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 7.1 The main result (pp. 105-107)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 105 | a standard auction with a symmetric and increasing equilibrium `β^A` | `IsIncreasingEq`; sufficient conditions `isIncreasingEq_of_bounds` |
| p. 105 | `W^A(z, x)`: expected price of a bidder with signal `x` who bids `β^A(z)`, if he wins | `winPrice` |
| p. 105 | `W^I(z, x) = β^I(z)` in a first-price auction | `winPrice_firstPrice` |
| p. 105 | `W^II(z, x) = E[β^II(Y₁) given X₁ = x, Y₁ < z]` in a second-price auction | `winPrice_secondPrice` |
| p. 106, Proposition 7.1 | the revenue ranking (linkage) principle | `proposition_7_1`; without derivatives for a comparison with the first-price auction `firstPrice_revenue_le`; hypotheses satisfied in `proposition_7_1_example` |
| p. 106, proof | a bidder with signal `x` who bids `β^A(z)` wins with probability `G(z given x)` | `winning_probability` |
| p. 106, proof | his expected profit is `∫₀ᶻ v(x, y) g(y given x) dy - G(z given x) W^A(z, x)` | `interim_eq`, `winValue_eq`, `mimicPay_eq_mul_winPrice` |
| p. 106, proof | the first-order condition at `z = x`, solved for `W₁^A(x, x)` | `winPrice_foc` |
| p. 106, equation (7.1) | `W₁^A - W₁^B = -(g / G) (W^A - W^B)` on the diagonal | `equation_7_1` |
| pp. 106-107, equations (7.2), (7.3) | the derivative of `Δ(x) = W^A(x, x) - W^B(x, x)` | `equation_7_3` |
| p. 107, proof | `Δ' ≥ 0` where `Δ ≤ 0`, and `Δ(0) = 0`, imply `Δ ≥ 0` | `nonneg_of_linear_ode`, `prices_le_of_linkage` |
| p. 107 | a greater linkage gives a higher expected price on winning | second part of `proposition_7_1` |
| p. 107 | Proposition 7.1 does not need affiliation | remark on the proof, not formalised: the statements are for the symmetric model of Chapter 6, which includes affiliation |
| p. 107 | `W₂^I(x, x) = 0` | `winPrice_firstPrice`, `proposition_7_1_example` |
| p. 107 | `W₂^II(x, x) ≥ 0` because of affiliation | `secondPrice_linkage`; for all auctions in which only the winner pays and the price is nondecreasing in the others' bids `winPrice_linkage` |
| p. 107 | the second-price auction yields at least the revenue of the first-price auction | `claim_7_secondPrice_firstPrice` |
| p. 107 | the first-price auction yields the lowest revenue among auctions in which only the winner pays (the same argument for every auction) | `claim_7_firstPrice_lowest` |
| p. 107 | condition (2), `W^A(0, 0) = 0` | as a limit: `winPrice_tendsto_zero` |
| p. 107 | with independent signals `W^A(z, x)` does not depend on `x` | `winPrice_independent`, `mimicPay_independent` |
| p. 107 | with independent signals `W^A(x, x) = W^B(x, x)`: revenue equivalence, also with interdependent values | `claim_7_revenue_equivalence_winnerPays`; for all payment rules, as in Proposition 3.1, `claim_7_revenue_equivalence` |

## 7.2 Public information (pp. 108-110)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 108 | whether the seller should reveal information, or do so strategically | question, not formalised |
| p. 108 | the model with a public signal: `v_i(S, X) = u(S, X_i, X_{-i})`, affiliated `S, X₁, ..., X_N` | `PublicModel`; instance `publicExample` |
| p. 108 | the symmetric model without public information | `PublicModel.IsHidden`, `PublicModel.hidden`, `PublicModel.isHidden_hidden` |
| p. 108 | the symmetric model given `S = s` | `PublicModel.given` |
| p. 108, equation (7.4) | `v(x, y)` with the public signal integrated out | `PublicModel.IsHidden.equation_7_4` |
| p. 108, equation (7.5) | `v̂(s, x, y)` | `PublicModel.publicValue`, `PublicModel.equation_7_5` |
| p. 108 | `v̂` is increasing in its arguments because of affiliation | `PublicModel.claim_7_publicValue_mono` |
| p. 108 | `v̂(0, 0, 0) = 0` | `PublicModel.claim_7_publicValue_zero` |
| p. 108, equation (7.6) | `v(x, y) = E[v̂(S, X₁, Y₁) given X₁ = x, Y₁ = y]` | `PublicModel.IsHidden.equation_7_6` |
| p. 108 | the expected revenue if information is always revealed | `PublicModel.publicRevenue`, `PublicModel.publicRevenue_eq_joint` |
| p. 109 | a symmetric equilibrium `β̂(S, X_i)`, increasing in both variables | `PublicModel.publicBid`, `PublicModel.claim_7_publicBid`; monotone in `s` by `firstPriceBid_le_of_likelihood` |
| p. 109 | `Ŵ^I(z, x) = E[β̂(S, z) given X₁ = x]` | corrected: `PublicModel.publicPrice`; `claim_7_publicPrice_printed_false` |
| p. 109 | `Ŵ₂^I(z, x) ≥ 0` because `S` and `X₁` are affiliated | `PublicModel.claim_7_publicPrice_mono`, `PublicModel.IsHidden.average_mono` |
| p. 109 | `W^I(z, x) = β(z)` without public information, so `Ŵ₂^I ≥ W₂^I = 0` | `winPrice_firstPrice`, `PublicModel.claim_7_publicPrice_mono` |
| p. 109 | public information raises the expected revenue in a first-price auction | `PublicModel.claim_7_public_firstPrice`, `PublicModel.claim_7_publicPrice_ge` |
| p. 109 | the formulas for `β̂^I(s, x)` and `L̂(y given s, x)`, an equilibrium with public information | `PublicModel.claim_7_publicBid_formula`, `PublicModel.claim_7_publicBid` |
| p. 110 | public information raises the expected revenue in second-price auctions (proof omitted in the book) | `PublicModel.claim_7_public_secondPrice` |
| p. 110 | public information raises the expected revenue in English auctions (proof omitted in the book) | `PublicModel.claim_7_public_english` |
| pp. 108-110 | an example that satisfies all hypotheses of this section | `claim_7_public_example` |

## 7.3 An alternative linkage principle (pp. 110-111)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 110 | `M^A(z, x)`: the expected payment of a bidder with signal `x` who bids `β^A(z)` | `mimicPay` |
| p. 110 | `M^AP(z, x) = β^AP(z)` in an all-pay auction | `mimicPay_allPay` |
| p. 110 | `M^A(z, x) = G(z given x) W^A(z, x)` if only the winner pays | `mimicPay_eq_mul_winPrice` |
| p. 110 | `M^I(z, x) = G(z given x) β^I(z)` | `mimicPay_firstPrice` |
| p. 110, Proposition 7.2 | the alternative linkage principle | `proposition_7_2`; hypotheses satisfied in `proposition_7_2_example` |
| p. 110, equation (7.7) | `M₁^A(x, x) = v(x, x) g(x given x)` | `equation_7_7` |
| p. 110, proof | `Δ'(x) ≥ 0` and `Δ(0) = 0` imply `Δ ≥ 0` | `payments_le_of_linkage` |
| p. 111 | `G(z given x)` is decreasing in `x` because of affiliation | `highestCdf_antitone` (nonincreasing) |
| p. 111 | `M₂^I(z, x) < 0` | weak inequality `claim_7_payment_linkage_firstPrice`; `claim_7_allPay_strict_printed_false` |
| p. 111 | `M₂^AP(z, x) = 0` | `mimicPay_allPay`, `claim_7_allPay_strict_printed_false` |
| p. 111 | the all-pay auction, if it has an increasing equilibrium, yields more than the first-price auction | at least as much: `claim_7_allPay_firstPrice`; more under a condition: `claim_7_allPay_firstPrice_strict`; `claim_7_allPay_strict_example`, `claim_7_allPay_strict_printed_false` |
| p. 111 | if `v(·, y) g(y given ·)` is increasing, `β^AP(x) = ∫₀ˣ v(y, y) g(y given y) dy` is a symmetric increasing equilibrium | `allPayBid`, `claim_7_allPay_equilibrium`; signals that are not independent: `bilinear_allPayRegular`, `claim_7_allPay_strict_example` |

## Chapter notes (pp. 111-112)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 111 | attributions to Milgrom and Weber, Krishna and Morgan, and Amann and Leininger | not formalised (references) |
| p. 112 | the war of attrition yields more than the second-price auction if it has a symmetric, increasing equilibrium | not formalised (cited from Krishna and Morgan, 1997, without an argument) |
