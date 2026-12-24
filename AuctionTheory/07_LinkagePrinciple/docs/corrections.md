# Corrections and departures: The revenue ranking (linkage) principle (Chapter 7)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **pp. 105-106, Proposition 7.1 (regularity).** The proof differentiates `W^A` and uses the
   densities `g(x given x)` and `G(x given x)` without conditions. `proposition_7_1` assumes that
   all signals in `(0, ω)` are types, that `G(x given x) > 0`, that `g(· given x)` and `v(x, ·)`
   are continuous at `x`, and that `W^A` and `W^B` are differentiable at the points `(x, x)`. For
   the comparison of an auction with the first-price auction no derivative is needed: the ranking
   follows from the incentive constraints and the monotonicity of `W^A` in the true signal
   (`firstPrice_revenue_le`, `claim_7_firstPrice_lowest`).
2. **p. 106, condition (2).** `W^A(0, 0)` is an expectation conditional on an event of probability
   zero. The condition is stated as a limit, `W^A(x, x) → 0` as `x → 0`. The limit is zero in
   every auction in which only the winner pays a nonnegative price if `v(x, x) → 0`
   (`winPrice_tendsto_zero`).
3. **p. 107, end of the proof.** "If `Δ(x) ≤ 0`, then `Δ'(x) ≥ 0`" and `Δ(0) = 0` do not give `Δ ≥
   0` at once, because `g(x given x) / G(x given x)` is not bounded near `0`. The step is proved
   in `nonneg_of_linear_ode`.
4. **p. 107.** The ranking of the second-price and the first-price auction is cited as Proposition
   6.4; it is Proposition 6.5. It is derived again in `claim_7_secondPrice_firstPrice`.
5. **p. 107, revenue equivalence.** Independence gives `W₂^A = 0`. The conclusion is proved from
   the incentive constraints without differentiability (`claim_7_revenue_equivalence_winnerPays`,
   `claim_7_revenue_equivalence`).
6. **p. 107, affiliation.** The book notes that Proposition 7.1 makes no assumption on the
   distribution of the signals. Here Propositions 7.1 and 7.2 are stated for the symmetric model
   of Chapter 6, which includes affiliation.
7. **p. 108, the model.** Besides measurability and finite expectations, nothing is assumed about
   the density. The model given `S = s` is defined for the public signals in `PublicModel.states`:
   those with positive density and a finite expected value. Almost all public signals that occur
   are of this kind (`PublicModel.ae_states`).
8. **p. 108, normalization.** The book has `v_i(0) = 0` for the vector of all `N + 1` signals.
   Then `v̂(s, 0, 0)` and `v(0, 0)` can be positive, although Chapter 6 assumes `v(0, 0) = 0`. The
   value of the single profile `x = 0`, which has probability zero, is set to zero in
   `PublicModel.given` and `PublicModel.hidden`. For the same reason condition (2) of Proposition
   7.1 can fail in the first-price auction with public information, since `v̂(s, x, x)` need not
   tend to zero. The proof of `PublicModel.claim_7_public_firstPrice` does not use the condition.
9. **p. 108, `v̂` is increasing.** It is nondecreasing, at points where the conditioning density
   is positive (`PublicModel.claim_7_publicValue_mono`). Strict monotonicity of `v̂(s, x, x)` in
   `x` is a hypothesis where an increasing equilibrium is needed, as in Chapter 6.
10. **p. 109, "increasing in both variables".** `β̂^I(s, x)` is increasing in `x` and
   nondecreasing in `s` (`PublicModel.claim_7_publicBid`); with private values and signals
   independent of `S` it does not depend on `s`. The monotonicity in `s` is not argued in the
   book. It holds because `g(t given t) / G(t given t)` and `v̂` are nondecreasing in `s`
   (`hazard_le_of_likelihood`, `firstPriceBid_le_of_likelihood`).
11. **p. 109, `Ŵ^I(z, x)`.** Printed is `E[β̂(S, z) given X₁ = x]`. The expected price of a
   winning bidder also conditions on winning: `E[β̂(S, z) given X₁ = x, Y₁ < z]`, which is
   `PublicModel.publicPrice`. The two differ, because `Y₁ < z` is bad news about `S`: in an
   example with `z = x = 1/2` they are `(1 + log 2) / 6` and `5 / 18`
   (`claim_7_publicPrice_printed_false`). The corrected function is nondecreasing in `x`, for `x ≤
   z`, because `S`, `X₁` and `Y₁` are jointly affiliated (`PublicModel.claim_7_publicPrice_mono`),
   so the conclusion of the text is right.
12. **p. 109, averaging over `S`.** With public information the incentive constraints hold for
   each `s`, and Proposition 7.1 is stated for auctions in which a strategy depends on the own
   signal only. `PublicModel.claim_7_publicPrice_ge` integrates the incentive constraints over
   `S`, which needs finite averages; these are proved in `PublicModel.IsHidden.average_mono`.
13. **pp. 109-110, "higher" revenue.** The revenue with public information is at least as high. It
   need not be higher: with private values it is the same in a second-price auction. The
   hypotheses are those of Propositions 6.1-6.3 for the model without public information and for
   the model given each possible public signal, and for the English auction a positive marginal
   density of the signals on the diagonal. `claim_7_public_example` shows that they can be
   satisfied together.
14. **p. 110, Proposition 7.2 (regularity).** As in item 1, `proposition_7_2` assumes that all
   signals in `(0, ω)` are types, that `v(x, ·) g(· given x)` is continuous at `x`, and that `M^A`
   and `M^B` are differentiable at the points `(x, x)`. Condition (2) is stated as a limit. The
   lower limit of integration, printed `-∞`, is `0`.
15. **pp. 105-110, auctions.** Propositions 7.1 and 7.2 are stated for sealed-bid formats with
   ties broken at random, and equilibrium means optimality against every bid. The English auction,
   in which a strategy depends on the exit prices, is treated with the revenue formulas of Chapter
   6.
16. **p. 111, `M₂^I(z, x) < 0` and the ranking of the all-pay auction.** Affiliation only gives
   that `G(z given x)` is nonincreasing in `x`, so `M₂^I ≤ 0`
   (`claim_7_payment_linkage_firstPrice`), and the all-pay auction yields at least the revenue of
   the first-price auction (`claim_7_allPay_firstPrice`). The printed strict inequalities are
   false for independent signals, where the revenues are equal
   (`claim_7_allPay_strict_printed_false`). The revenue is higher if `G(x given x) < G(x given y)`
   for `y < x` (`claim_7_allPay_firstPrice_strict`).
17. **p. 111, equilibrium of the all-pay auction.** `claim_7_allPay_equilibrium` assumes that
   `v(·, y) g(y given ·)` is nondecreasing, as in the text, and also that all signals in `(0, ω)`
   are types, that `g(y given y) > 0`, and that `v(x, x)` is increasing. The integral that defines
   `β^AP` is then finite (`integrableOn_allPay`).
