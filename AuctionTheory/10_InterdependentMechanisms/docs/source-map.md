# Source map: Mechanism design with interdependent values (Chapter 10)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapter 10 (pp. 145-155). Lean names are relative to `Krishna.InterdependentMechanisms`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Chapter 10: the revelation principle (p. 145)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 145 | Revelation principle: Proposition 5.1 with interdependent values and signals of any joint distribution; same outcomes, same interim payoffs | `mechanismGame`, `directOf`, `revelation_bayesian` |
| p. 145 | Direct mechanisms `(Q, M)`; the set of distributions over buyers | `truthful`, `lotteries`, `outcomePayoff` |
| p. 147 | The version for ex post equilibria | `IsExPostEq`, `revelation_exPost`, `isExPostEq_iff_noRegret`, `IsExPostEq.isExPost` |

## 10.1 Efficient mechanisms (pp. 146-148)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 146 | Efficient allocation | `EfficientRule`, `efficientRule_iff_welfare` |
| p. 146 | None of the common auction forms is efficient in general | Not formalised here: a reference to Chapters 6, 8 and 9 |
| p. 146 | Single crossing condition | `Krishna.EnglishEfficiency.Valuations.SingleCrossing` (Chapter 9) |
| Example 10.1, p. 146 | The values violate single crossing at `x_1 = 1` | `example_10_1_not_singleCrossing` |
| Example 10.1, p. 146 | Who has the higher value | `example_10_1_values` (corrected at `x_1 = 0`) |
| Example 10.1, pp. 146-147 | The two incentive constraints contradict each other | `example_10_1_constraints` |
| Example 10.1 | No mechanism, with any messages, has an efficient ex post equilibrium | `example_10_1` |
| Example 10.1 | The same for Bayesian-Nash equilibria: constant signal of buyer 2, or beliefs that do not depend on `x_1` | `example_10_1_bayesian`, `example_10_1_independent` |
| Example 10.1, "no loss in supposing that it is a constant" | False for Bayesian-Nash equilibria with correlated signals | `example_10_1_correlated` |
| p. 147 | Pivotal buyers | `IsPivotal` |
| (10.1), p. 147 | Bounds on the difference of payments, and `v_i(y_i, x_{-i}) ≥ v_i(z_i, x_{-i})` | `equation_10_1` |
| p. 147 | An increase in his signal cannot make a buyer lose | `claim_10_monotone` |
| pp. 147-148 | Single crossing is necessary for efficiency | False as stated: `claim_10_necessary_printed_false`, `claim_10_vacuous_printed_false`, `claim_10_three_way_printed_false`. True: `claim_10_weak_crossing` |

## The generalized VCG mechanism (pp. 148-150)

| Source | Claim | Lean |
| --- | --- | --- |
| (10.2), p. 148 | The allocation, with equal division of ties | `equalShare`, `equation_10_2`, `generalizedVCG` |
| (10.3), p. 148 | The payment `v_i(y_i(x_{-i}), x_{-i})` with the infimum as printed; it is attained | `topSignals`, `pivotalSignal_isLeast`, `equation_10_3` |
| Figure 10.1, p. 149 | At a positive `y_i` the price is the value of another buyer | `claim_10_price` |
| p. 149 | The winner pays `v_j(y_i(x_{-i}), x_{-i})` | False if `y_i = 0`: `claim_10_price_printed_false` |
| pp. 148-149 | With the second-highest value as the price, the winner would report a lower signal | `secondHighestValue`, `claim_10_second_highest` |
| p. 149 | Reports do not influence the price paid | `pivotalSignal_update`, `threshold_payoff` |
| Proposition 10.1, p. 149 | Truth-telling is an efficient ex post equilibrium | `proposition_10_1`, `proposition_10_1_game`; under a weaker global condition `proposition_10_1_crossesOnce` |
| p. 149 | The winner has a nonnegative surplus | `proposition_10_1_nonneg` |
| Proof of Proposition 10.1 | A report `z_i ≤ y_i(x_{-i})` gives zero surplus | False at `z_i = y_i(x_{-i})`: `claim_10_report_threshold` |
| p. 150 | Private values: the ordinary second-price auction | `claim_10_private_second_price` |
| p. 150 | Private values: truth-telling is a dominant strategy | `claim_10_private_dominant` (optimal whatever the others report) |
| p. 150 | Two buyers: the allocations and payments of the English auction equilibrium of Proposition 9.1 | `claim_10_two_buyers` |
| p. 150 | Neither detail free nor anonymous | `claim_10_not_anonymous` |

## 10.2 Optimal mechanisms: discrete signals (pp. 150-151)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 150 | Informational rents come from exclusive information | `information_rent`, `independent_no_extraction` |
| p. 151 | Discrete signals and values | `DiscreteValuations` |
| (10.4), p. 151 | Discrete single crossing | `DiscreteValuations.SingleCrossing` |
| p. 151 | Truth-telling is an ex post equilibrium of the generalized VCG mechanism also with discrete signals | False with equal division of ties: `claim_10_discrete_printed_false`. True: `claim_10_discrete` (priority among tied buyers), `claim_10_discrete_strict` |
| p. 151 | Extracting all surplus is the best possible outcome for the seller | `revenue_le_surplus`, `extraction_consequences`, `revenue_eq_surplus` |
| p. 151 | Joint distribution of the signals | `SignalLaw` |
| p. 152 | Matrix of beliefs | `SignalLaw.beliefs`, `SignalLaw.sum_beliefs` |
| p. 152 | Independent signals: identical rows, rank one | `independent_beliefs`, `independent_rank` |

## Full surplus extraction (pp. 151-153)

| Source | Claim | Lean |
| --- | --- | --- |
| Proposition 10.2, p. 152 | Truth-telling is an efficient ex post equilibrium with expected payoffs exactly zero | `proposition_10_2`; with the book's mechanism `proposition_10_2_strict`; hypotheses satisfiable: `proposition_10_2_instance` |
| Proposition 10.2 | "Full rank" means full row rank | `full_rank_columns_false`, `card_le_of_rank` |
| Proof, p. 152 | The vector `c_i` with `Π_i c_i = u_i*` | `exists_lottery` |
| Proof, pp. 152-153 | The Crémer-McLean mechanism; truth-telling remains an ex post equilibrium | `withLottery`, `withLottery_exPost`, `withLottery_payoff`, `cremer_mcLean` (for every ex post incentive compatible mechanism) |
| pp. 151-153 | The mechanism is optimal | `proposition_10_2_optimal` |
| p. 153 | The slightest degree of correlation is enough | True for two buyers with two signals: `claim_10_two_signals`, `rank_two_signals`. False in general: `claim_10_slightest_correlation_printed_false` |
| First remark, p. 153 | Private values: second-price auction plus `c_i(x_{-i})`, with truth-telling dominant | `claim_10_private_extraction`, `claim_10_private_price`; the payment (10.3) can differ: `claim_10_private_price_printed_false` |
| Second remark, p. 153 | The payments `c_i` as a lottery whose expected value depends on the own signal | `withLottery_payoff` |
| Third remark, p. 153 | Payoffs can be negative at some realizations | `problem_10_3_exPost_loss`, `problem_10_4` |
| p. 153 | With almost independent signals the payments may be very large | `cremer_mcLean_payments`, `claim_10_large_payments`, `claim_10_unbounded_payments` |
| p. 153 | With independent signals the seller cannot extract all surplus | `independent_no_extraction` |

## Problems (pp. 153-154)

| Source | Claim | Lean |
| --- | --- | --- |
| Environment | Values 10 and 20, equal with probability 2/5 | `twoValues`, `sameLaw`, `sameLaw_rank`, `sameLaw_surplus` |
| Problem 10.1 | The generalized VCG mechanism; expected revenue 12 | `problem_10_1_mechanism`, `problem_10_1_exPost`, `problem_10_1` |
| Problem 10.2(a) | Incentive compatible and individually rational | `problem_10_2_a`, `problem_10_2_interim` |
| Problem 10.2(b) | Expected revenue 18 | `problem_10_2_b` |
| Problem 10.2(c) | All equilibria, in mixed and in pure strategies | `problem_10_2_c`, `problem_10_2_c_pure`, `problem_10_2_c_participation` |
| Problem 10.3 | Additional payments 18 and -12, unique; revenue 18 | `problem_10_3`, `cremer_mcLean_payments` |
| Problem 10.4 | No such mechanism exists | `problem_10_4` |

## Chapter notes (pp. 154-155)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 154 | Crémer and McLean (1988): a weaker condition on beliefs is enough | `ConvexlyIndependent`, `convexlyIndependent_of_rank`, `cremer_mcLean_bayesian`, `cremer_mcLean_bayesian_revenue` |
| p. 155 | McAfee, McMillan and Reny (1989): almost full extraction with continuous signals | Not formalised: cited from the literature without a precise statement |
| p. 155 | McAfee and Reny (1992): efficient bilateral trade with correlated information | Not formalised: cited from the literature without a precise statement |
