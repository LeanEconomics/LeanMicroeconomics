# Corrections and departures: Stochastic choice under risk (Chapter 4)

Page and item numbers refer to Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025).

1. **Definition 4.6 and Proposition 4.8 (p. 49).** Risk aversion compares a lottery with the prize
   `p̄`, its expected value, but `p̄` need not belong to the set `Z` of prizes
   (`claim_4_1_mean_outside`). `RiskAverse` requires the comparison for the lotteries whose mean is
   a prize. With this reading `proposition_4_8` holds for every set of real prizes; for convex `Z`
   nothing changes (`mean_mem_of_convex`, `concaveOnPrizes_iff`).
2. **Theorem 4.17, uniqueness (p. 55, footnote 6).** The normalized utilities are those with value
   zero at a fixed prize and largest absolute value one. With a single prize there are none, so
   uniqueness (`theorem_4_17_unique`) needs two prizes; see `theorem_4_17_single_prize`.
3. **Separating menus (p. 56).** The construction needs utilities that are not constant and of which
   no two represent the same preference. This is part of a normalization that the text does not
   state; it is a hypothesis of `claim_4_4_separating_menu`.
4. **Table 4.1, row 2, Positivity (p. 58).** I.i.d. AREU satisfies Positivity if the shocks have
   full support (`IIDAREURep.positivity`), but not for all smooth shocks: with uniform shocks some
   lotteries are never chosen (`claim_4_6_positivity_printed_false`).
5. **Linearity in i.i.d. AREU (p. 57).** The text says that i.i.d. AREU violates Linearity. This is
   true iff the Bernoulli utility `v` is not constant (`claim_4_6_areu_linearity_iff`); for constant
   `v` Linearity holds (`claim_4_6_areu_linearity_printed_false`). Extremeness is violated for every
   `v` if there are two prizes (`claim_4_6_areu_not_extreme`).
6. **Table 4.1, rows 4 and 5 (p. 58).** Monotonicity of REU needs utilities that are increasing (row
   4) or concave (row 5) with probability one, which Definition 4.12 does not require. For i.i.d.
   AREU the bound `> 1/2` needs a strictly increasing `v`, and `< 1` needs full support. See
   `claim_4_6_fosd_reu`, `claim_4_6_cv_reu`, `claim_4_6_fosd_areu`, and the counterexamples
   `claim_4_6_fosd_printed_false` and `claim_4_6_cv_printed_false`.
7. **Example 4.24 (p. 58).** The text says that an i.i.d. AREU with a risk-averse `v` gives
   `ρ(p', q') > ρ(p, q)`. What is needed is `E_q v > E_p v` (`example_4_24_areu`). Risk aversion is
   not enough, because `p` has the larger mean: with the increasing and strictly concave
   `v(z) = z - z²/1000000` the inequality is reversed (`example_4_24_printed_false`).
8. **Risk aversion in i.i.d. AREU (p. 59).** The text says that for a mean-preserving spread `p` of
   `q` there is a level of `θ` above which `ρ_θ(p, q)` is increasing. With full support this is true
   if the lotteries differ only at payoffs that are at least zero (CARA) or at least one (CRRA). If
   they differ at a smaller payoff, `ρ_θ(p, q)` is eventually strictly decreasing
   (`claim_4_6_cara_areu`, `claim_4_6_crra_areu`). Counterexamples are the sure payoff `-1` against
   an equal chance of `-2` and `0` for CARA, and `1/2` against an equal chance of `1/4` and `3/4`
   for CRRA (`claim_4_6_areu_cara_printed_false`, `claim_4_6_areu_crra_printed_false`).
9. **Mixtures with a large weight (p. 59).** The text says that with a quasi-concave `V` and
   `V(p) > V(q)` the mixture `αp + (1-α)q` is weakly preferred to both lotteries if `α` is large
   enough. For a linear `V` this fails for every `α < 1`
   (`claim_4_7_simple_large_weight_printed_false`). If it holds for one `α`, it holds for all larger
   ones (`claim_4_7_simple_large_weight`). The optimal weight exists if `V` is continuous on the
   segment and is unique if `V` is strictly quasi-concave
   (`claim_4_7_simple_optimal_weight`).
10. **Definitions 4.12 and 4.13 (p. 52), departures.** `REURep` does not list properness, because it
   follows from the representation of `ρ` by maximizers. `IIDAREURep` names the common distribution
   `ν` of the shocks.
11. **Theorem 4.19 (ii) (p. 56), departure.** "Improper" is read as "not necessarily proper".
12. **Table 4.1, row 1 (p. 57), departure.** The book compares two lotteries with the same expected
   utility, which do not exist if there are two prizes and `v` is not constant, and uses an exact
   law of large numbers. `claim_4_6_realized_not_eu` uses a sequence of pairs of mixtures instead
   and covers every `v` as soon as there are two prizes.
13. **Page 59, "FOSD-monotone preference", and Proposition 4.26.** The book does not say whether the
   preference has to respect strict dominance. It has to: `FOSDMonotone` asks that weak dominance
   gives weak preference and strict dominance gives strict preference. With weak monotonicity only,
   total indifference represents every stochastic choice function, and the proposition is false on
   every interval with more than one point (`proposition_4_26_weak_monotone_false`).
14. **Page 59, large weights, Borel lotteries.** The correction on mixtures with a large weight above
   also holds for Borel lotteries on an interval: `claim_4_7_large_weight` and
   `claim_4_7_large_weight_printed_false`.
15. **Page 60, violation of Regularity.** The informal claim is proved under explicit conditions: `V`
   is continuous for weak convergence and strictly monotone, and the optimum on the segment between
   `p` and `q` is unique and interior (`claim_4_7_not_regular`). This is our reading of "a point of
   strict convexity".
16. **Proposition 4.26, form of the representation.** As on p. 59, a Machina representation is a
   complete and transitive relation, not a utility function; the proposition claims no continuous or
   real-valued representation, and none is proved.
