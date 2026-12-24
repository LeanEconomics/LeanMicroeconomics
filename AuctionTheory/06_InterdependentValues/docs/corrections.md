# Corrections and departures: Auctions with interdependent values (Chapter 6)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **p. 85 (values).** The book assumes twice continuously differentiable valuations. The symmetric
   model only asks that `u` is measurable, nondecreasing, symmetric in the last `N - 1` arguments,
   zero at zero, and has finite expectations. Derivatives appear only in the single crossing
   condition. Neither a positive density nor continuity is assumed in the model. Conditional
   distributions given a signal have no meaning at signals with marginal density zero, so
   equilibrium conditions are stated for the signals with positive marginal density,
   `SymmetricModel.types`.
2. **p. 86 (the winner's curse).** The text says that `E[V given X₁ = x, Y₁ < x]` is less than `E[V
   given X₁ = x]`. In general it is only at most as large: with private values the two are equal. It
   is smaller if there is a positive probability of losing and `v(x, y) < v(x, x)` for `y < x`
   (`SymmetricModel.claim_6_winners_curse`).
3. **p. 87 (the highest signal overestimates the value).** The strict inequality `E[max X_i given V
   = v] > v` holds if and only if the signals are not almost surely equal
   (`claim_6_max_overestimates`). Two independent signals that are not constant suffice
   (`claim_6_max_overestimates_strict`).
4. **p. 87 (the winner's curse increases with the number of bidders).** This needs that higher
   values make higher signals more likely. `claim_6_curse_grows` assumes that `P(X_j < c given V =
   v)` is nonincreasing in `v`; signals `V + ε_j` with identically distributed `ε_j` have this
   property.
5. **p. 88, (6.1).** The inequality is stated for almost every `y`, at which the conditional density
   is determined, and where `G(y given x') > 0`, so that the ratios are defined
   (`SymmetricModel.equation_6_1`).
6. **pp. 88-89, (6.3).** `v(x, y)` is a conditional expectation given an event of probability zero.
   It is defined through the joint density where that is positive. Elsewhere it is only required
   that `v` is nondecreasing on `[0, ω]²` and `v(0, 0) = 0` (`SymmetricModel.IsReducedValue`); such
   a function always exists, and the results hold for all of them.
7. **p. 89 (`v` strictly increasing in `x`).** This assumption fails in the book's own Example 6.1,
   where `v(x, y)` depends only on `max (x, y)` (`example_6_1_v_not_strict`). The propositions need
   only that `v(x, x)` is strictly increasing. This follows if `u` is strictly increasing in the own
   signal, and more generally if the value rises when the own signal and the highest other signals
   rise together (`SymmetricModel.StrictTogether`), which covers Example 6.1. The condition
   `SymmetricModel.HasPosDiag`, that `(X₁, Y₁)` has a positive and finite joint density at `(y, y)`
   for `0 < y < ω`, ties the values `v(y, y)` to the distribution of the signals. It is used in
   Proposition 6.4 and is part of the regularity conditions in item 11.
8. **p. 90 (uniqueness).** `SymmetricModel.proposition_6_1_unique` needs neither continuity nor
   differentiability of the strategy. It assumes that `v(x, x)` is continuous and that `Y₁` is close
   to `x` on either side with positive probability given `X₁ = x`. The conclusion is for `0 < x <
   ω`.
9. **p. 92 (strategies in the English auction).** The domain of `β_k` is printed as `[0, 1] ×
   R^{N-k}`; the signals lie in `[0, ω]`. The text says that `β_N` is continuous, so that the signal
   of a bidder who drops out can be found from his price. Continuity is not needed: the signal is
   defined for all prices as a supremum, which is the true signal on the equilibrium path
   (`SymmetricModel.OnPath.inferredSignal_eq`). Several bidders can drop out at the same price. The
   indices `y_N` and `Y_N` on p. 93 should be `y_{N-1}` and `Y_{N-1}`.
10. **p. 93 (regret).** The second-price equilibrium is an ex post equilibrium if there are two
   bidders (`SymmetricModel.secondPrice_noRegret_two`). With three bidders an example is needed to
   show that it is not, since it is one with private values; `uniformAverage_regret` uses uniform
   independent signals and the average signal as the common value. The first-price equilibrium is
   never one (`SymmetricModel.firstPrice_regret`).
11. **p. 94 (regularity for the first-price auction).** Proposition 6.3 is proved under
   `SymmetricModel.FirstPriceRegular`: for `0 < t < ω` the marginal density and `G(t given t)` are
   positive and the joint density of `(X₁, Y₁)` is finite at `(t, t)`, and `g(t given t) / G(t given
   t)` is integrable on `[a, b]` for `a > 0` and every signal `b` with positive marginal density.
   Independent signals always satisfy this (`indepModel_regular`), as do Examples 6.2 and 6.3 and
   Problem 6.1. Without continuity (6.6) holds at almost every point, and `β^I` is absolutely
   continuous (`SymmetricModel.equation_6_6`). If the integral of `g(t given t) / G(t given t)` up
   to `ω` diverges, as in Problem 6.1, `L(y given ω) = 0` for `y < ω` and `β^I(ω) = v(ω, ω)`; the
   signal `ω` then has marginal density zero.
12. **p. 95 (`L(0 given x) = 0`).** The proof compares `g(t given t) / G(t given t)` with `g(t given
   0) / G(t given 0)`. The conditional distribution given `X₁ = 0` may have no meaning, since the
   marginal density can vanish at `0`, as in Example 6.2. `SymmetricModel.hazard_not_integrable`
   proves that the integral diverges by another argument, from the symmetry of the density: over
   every interval `(0, t)` the integral is at least `1 / N`.
13. **p. 95 (strict inequality).** The printed inequality `g(z given x) / G(z given x) > g(z given
   z) / G(z given z)` for `z < x` is only weak; with independent signals the two sides are equal.
   The weak inequality is enough (`SymmetricModel.mimicProfit_le`).
14. **p. 98 (equality in Proposition 6.4).** The text says that the English auction yields a
   strictly higher revenue only if values are interdependent and signals are affiliated. The two
   revenues also agree whenever there are two bidders (`SymmetricModel.claim_6_equality_two`). For
   independent signals the first-price auction yields the same revenue as well
   (`claim_6_firstPrice_independent`).
15. **pp. 100-101 (no winner's curse in equilibrium).** The strict inequalities hold for signals `x
   > 0`; at `x = 0` nobody wins with positive probability.
16. **p. 101 (efficiency).** An allocation is called efficient if only bidders with the highest
   value have a positive chance to get the object (`IsEfficientAt`), which also covers ties. Example
   6.4 is proved for every joint density that satisfies the regularity conditions;
   `example_6_4_instance` gives one.
17. **p. 102 (the single crossing condition in the symmetric model).** The text says that (6.10)
   reduces to `u₁ ≥ u_j` for `j ≠ 1`. This is false. In (6.10) the derivative of `v_i` is `u₁` at
   `(x_i, x_j, ...)`, but the derivative of `v_j` is taken at `(x_j, x_i, ...)`, where the arguments
   are interchanged. For `u(a, b) = a² + b² / 2` condition (6.10) holds but `u₁ ≥ u₂` fails at `(0,
   1)`; for `u(a, b) = a² (1 + b)` it is the other way round (`equation_6_10_reduction_false`).
   Either condition implies that values are ordered like signals, and Proposition 6.7 is proved
   under each of them (`SymmetricModel.proposition_6_7`). The text also says that it is enough to
   suppose `u₁ > u₂`; the weak inequality is enough.
18. **p. 102 (ordered values).** `x_i > x_j` implies only that the value of bidder `i` is at least
   that of bidder `j`. The values can be equal, as with a common value.
19. **Problem 6.1, p. 102.** The set is printed as `√x₁ ≤ x₂ ≤ (x₁)²`. In the unit square this is
   just the two points `(0, 0)` and `(1, 1)` (`problem_6_1_printed_false`). The bounds have to be
   interchanged, `(x₁)² ≤ x₂ ≤ √x₁`. For this set `β^II(x) = x` and `β^I(x) = 1 + (1 - x) log (1 -
   x) / x`, with expected revenues `2/5` and `1/3` (`problem_6_1_a`, `problem_6_1_b`).
20. **Problem 6.2, p. 103.** `problem_6_2` covers symmetric and asymmetric equilibria in which each
   strategy is nondecreasing or nonincreasing on `(0, 1)`. Strategies need not be strictly monotone
   or continuous. Non-monotonic strategies are not considered.
21. **Problem 6.3 (a), p. 103.** The text asks to show "that there is no bid" if the seller sets a
   reserve price `r > 0`. This is false for `r < 3/4`, where signals above `4r/3` bid
   (`problem_6_3_a_printed_false`). What is true, and what the next sentence of the problem refers
   to, is that nobody bids between `r` and `4r/3`. This holds in the equilibrium `β(x) = x` for `x ≥
   4r/3` (`problem_6_3_a`), and in every nondecreasing symmetric equilibrium, except perhaps for the
   single signal `4r/3`, which is indifferent (`problem_6_3_a_gap`).
22. **Problem 6.3 (b), p. 103.** The optimal reserve price is `3/10`, for the equilibrium of part
   (a). The expected revenue is `9/25`, compared with `1/3` for `r = 0` (`problem_6_3_b`).
23. **Problem 6.4, p. 103.** The printed strategy is an equilibrium, but the model of §6.1 does not
   apply: `E[V given X₁ = 0, X₂ = 0] = 4/3` is not zero. All signals in `[0, 1]` bid `4/3`, so ties
   have positive probability. `problem_6_4` is proved directly, for all signals `x ≥ 0` and all
   bids.
24. **Problem 6.5, pp. 103-104.** The printed strategy is an equilibrium. A mixed strategy is a
   probability distribution of the bid for each signal, and all distributions are allowed as
   deviations (`IsMixedEq`). That the equilibrium has to be in mixed strategies is proved for
   symmetric equilibria: no pair of bids `β(0)`, `β(1)` is one (`problem_6_5_no_pure`).
