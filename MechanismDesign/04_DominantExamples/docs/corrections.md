# Corrections and departures: Dominant strategy mechanisms: examples (Chapter 4)

Page and item numbers refer to Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015).

1. **Proposition 4.1 (pp. 79-80).** The book does not define general mechanisms formally. Here a
   mechanism is in strategic form, strategies may be randomised, and the payments are assumed to be
   integrable under the proposed strategies (`IsIntegrablePlay`); without this the expected payments
   in part (ii) are not defined. See `proposition_4_1`, `proposition_4_1_general`.
2. **Section 4.2.4, description of the price (p. 83).** If bidder `i` wins with probability one, his
   payment is said to be the type with which he would have tied, or the lowest type if there is no
   such type. The case that the price is the type with score zero is missing: with types in `[0, 1]`
   and `ψ_i(x) = x - 1/2` the type `1` who faces the type `0` pays `1/2`, but there is no tie at the
   type `1/2`. Refuted in `claim_4_2_price_printed_false`; the complete case distinction is
   `claim_4_2_price`.
3. **Proof of Proposition 4.4 (p. 83).** A buyer who wins with probability one is said to get
   strictly positive utility, because he pays less than his type. He may pay exactly his type
   (`claim_4_2_winner_utility_printed_false`). Weak inequalities suffice, and the proposition is
   true as printed (`proposition_4_4`, `claim_4_2_winner_utility`).
4. **First application of Proposition 4.4 (p. 84).** Definition 4.3 requires continuous `ψ_i`, but
   the assumptions of Section 3.2.1 and Assumption 3.1 do not make the virtual valuations
   continuous. If they are continuous, the canonical auction is optimal
   (`claim_4_2_revenue_canonical`). The conclusion of the text, that one of the optimal auctions
   makes truth telling a dominant strategy, is true without continuity (`claim_4_2_revenue`); the
   auction is then a threshold mechanism with an infimum in place of the minimum.
5. **Second application of Proposition 4.4 (p. 84).** The canonical auction with `ψ_i(x) = x` is the
   second-price auction if there are at least two buyers with the same interval of nonnegative
   types (`claim_4_2_second_price`), as in the model of the book. With different intervals a winner
   pays at least his own lowest type. The statements about welfare do not need a common interval
   (`claim_4_2_welfare_expost`, `claim_4_2_welfare`).
6. **Mechanisms of Propositions 3.8 and 3.9 (p. 88).** That they include canonical mechanisms needs
   continuous virtual valuations, as in item 4. The rules of Chapter 3 produce the good if the sum
   of the scores is greater than `c`, Definition 4.4 also if it is equal to `c`; the difference has
   probability zero (`claim_4_3_second_best`, `claim_4_3_profit`).
7. **Proof of Proposition 4.8 (p. 89).** The proof distinguishes agents with `θ̂_i > 0` and
   `θ̂_i = 0`, where `θ̂_i` is the lowest type with which the good is produced for some type of the
   other agent, and claims that an agent with `θ̂_i > 0` pays `θ̂_i`. The comparison has to be with
   the lowest possible type, not with `0`: for types in `[1, 2]`, the cost `1` and equal shares the
   good is always produced and `θ̂_i = 1`, but the agents pay `1/2`
   (`claim_4_3_cutoff_payment_printed_false`; corrected: `claim_4_3_cutoff_payment`). The
   proposition is true as printed. The proof of `proposition_4_8` does not use the distinction: it
   shows first that the payments are the same whenever the good is produced
   (`claim_4_3_constant_payments`).
8. **Three agents (p. 90).** "Proposition 4.5 does not generalize" and "not of the form described in
   Proposition 4.5" refer to Proposition 4.8.
9. **Steg's example (p. 90).** Besides `2 (b - hi) ≥ c` the example needs `b < 2 hi`. If `b ≥ 2 hi`
   the good is produced at most if agents 1 and 2 have the highest type, and the mechanism has fixed
   cost shares after all (`claim_4_3_steg_degenerate`). Both conditions hold for types in `[0, 1]`,
   `b = 3/2`, `c = 1` (`claim_4_3_steg`, `claim_4_3_steg_instance`). Individual rationality of
   agent 3 is proved for nonnegative types.
10. **Problem (c) (p. 94).** The problem refers to Proposition 4.5, but because of item 8 it may be
   meant for Proposition 4.8. Both versions are answered (`problem_4_c`,
   `problem_4_c_fixedShares`); the answer is no in both cases, apart from degenerate shares.
11. **Propositions 4.9-4.12, pp. 90-93.** The book states them without proof. They are correct as
   printed, for deterministic trading rules, and are proved here.
12. **Proposition 4.12, p. 93, closedness.** The assumption that `{θ | q(θ) = 1}` is closed is needed
   for the printed form: a trader whose value is equal to the price may refuse to trade
   (`proposition_4_12_closed_needed`). Without it the price is still fixed, and
   `proposition_4_12_general` describes which decisions of indifferent types are possible.
13. **Random trading rules (extension of Proposition 4.12).** The book restricts attention to
   deterministic rules. For random rules the balanced mechanisms are the mixtures of fixed prices
   (`claim_4_4_random_prices`). Upper semicontinuity of the probability of trade replaces
   closedness; for deterministic rules the two are equivalent
   (`isClosed_iff_upperSemicontinuousOn`).
14. **p. 91, canonical mechanisms among the optimal mechanisms of Chapter 3.** Definition 4.5 asks
   for strictly increasing and continuous functions. The functions of Propositions 3.13 and 3.14 are
   continuous if the densities are, which is added as a hypothesis in
   `claim_4_4_canonical_second_best` and `claim_4_4_canonical_profit`; the second one also assumes
   that `θ_S + F_S / f_S` and `θ_B - (1 - F_B) / f_B` are strictly increasing. The budget of a
   canonical second-best mechanism is balanced in expectation, but not at every type vector if the
   intervals of types overlap: a canonical mechanism with an exactly balanced budget never trades,
   or the two intervals have only one common point (`claim_4_4_canonical_balanced`).
15. **Seller's utility.** The seller is agent `0` with the allocation `-q` and the payment `-t_S`, so
   that `expostUtility` is her utility over the value `θ_S` of keeping the good. The propositions
   are stated with the printed `q`, `t_S`, `t_B` (`isDSIC_trade_iff`, `isExPostIR_trade_iff`).
16. **Problem (e), p. 94.** "Pays to the other agent" is read for both agents, as printed: a seller
   who names the higher value keeps the good and pays the buyer. Therefore ex post individual
   rationality fails for the seller. Values are nonnegative in the statements about individual
   rationality. The results hold for every probability with which a draw is decided in favour of
   the buyer.
