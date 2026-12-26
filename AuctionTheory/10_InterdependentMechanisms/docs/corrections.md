# Corrections and departures: Mechanism design with interdependent values (Chapter 10)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **Example 10.1 (p. 146), who has the higher value.** The book says that `v_1 > v_2` if and only
   if `x_1 < 1`. At `x_1 = 0` both values are `0`. The statement holds for `x_1 > 0`
   (`example_10_1_values`).
2. **Example 10.1 (p. 146), the signal of buyer 2.** The book says that there is no loss in
   supposing that this signal is a constant. This is right for ex post equilibria (`example_10_1`)
   and for Bayesian-Nash equilibria if buyer 1's beliefs about it do not depend on `x_1`
   (`example_10_1_independent`). It is wrong for correlated signals: if buyer 2 knows `x_1`, there
   is a mechanism with an efficient Bayesian-Nash equilibrium (`example_10_1_correlated`).
3. **Necessity of single crossing (pp. 147-148).** The book concludes that single crossing is
   necessary for efficiency. It is not, in three ways. The derivatives can be equal at a tie
   although the values cross (`claim_10_necessary_printed_false`). A buyer who never wins can
   violate even the weak inequality at an extreme signal (`claim_10_vacuous_printed_false`). With
   three buyers tied it can be violated at interior signals (`claim_10_three_way_printed_false`).
   What an efficient ex post equilibrium does imply is (10.1) (`equation_10_1`), monotonicity
   (`claim_10_monotone`), and the weak inequality at interior signals of `j` where exactly `i` and
   `j` have the highest value (`claim_10_weak_crossing`).
4. **The price (p. 149).** The winner is said to pay `v_j(y_i(x_{-i}), x_{-i})`, another buyer's
   value. This holds if `y_i(x_{-i}) > 0` (`claim_10_price`). If a buyer wins with his lowest
   signal he pays his own value there, which can exceed all other values
   (`claim_10_price_printed_false`). Formula (10.3) is right.
5. **Proof of Proposition 10.1 (p. 149).** A report `z_i ≤ y_i(x_{-i})` is said to give zero
   surplus. At `z_i = y_i(x_{-i})` buyer `i` is tied and wins with positive probability at a price
   below his value (`claim_10_report_threshold`). The proposition is right, because this surplus
   is at most the one from the truth.
6. **Discrete signals (p. 151).** The book says that truth-telling is an ex post equilibrium of
   the generalized VCG mechanism also with discrete signals, under (10.4). This is false if ties
   are broken with equal probabilities, as (10.2) prescribes: with `v_1 = x_1` and
   `v_2 = min(x_1, 1) + x_2` buyer 1 gains at `(1, 0)` by reporting `2`
   (`claim_10_discrete_printed_false`). It is true if ties are broken by a fixed priority
   (`claim_10_discrete`), and with equal probabilities if `v_i ≥ v_j` at `x_i` implies `v_i > v_j`
   at the next signal (`claim_10_discrete_strict`).
7. **Proposition 10.2 (p. 152), the mechanism.** For the same reason `proposition_10_2` uses the
   generalized VCG mechanism with priorities. `proposition_10_2_strict` has equal probabilities
   and the stronger crossing condition.
8. **Proposition 10.2 (p. 152), full rank.** The proof uses rank `t_i`, the number of rows. With
   the largest rank that the size of the matrix allows the proposition is false
   (`full_rank_columns_false`). Rank `t_i` requires that buyer `i` has at most as many signals as
   there are profiles of the others' signals (`card_le_of_rank`).
9. **"The slightest degree of correlation" (pp. 150, 153).** With two buyers and two signals each,
   full rank is the same as dependence (`claim_10_two_signals`). In general it is stronger. With
   three signals, correlated private values and (10.4), every mechanism can earn less than the
   expected highest value (`claim_10_slightest_correlation_printed_false`).
10. **Private values in the optimal mechanism (p. 153).** The payment is said to be that of a
   second-price auction plus `c_i(x_{-i})`. With discrete values (10.3) can exceed the second
   price, if the winner's possible values skip the values of the others
   (`claim_10_private_price_printed_false`). It is the second price if values equal the signals
   (`claim_10_private_price`). The second-price auction plus suitable `c_i(x_{-i})` always
   extracts all surplus (`claim_10_private_extraction`).
11. **Departures.** Payments are expected payments over the draw among tied buyers. In the general
   theory signals are elements of arbitrary types, and the allocation of an arbitrary mechanism is
   an element of the simplex only where this is needed. "Dominant strategy" means optimal whatever
   the others report, with no strict inequality. Statements about Bayesian-Nash equilibria with
   continuous signals assume that interim payoffs are finite. For discrete signals the beliefs at
   a signal of probability zero are set to zero; full row rank excludes such signals
   (`marginal_pos_of_rank`).
