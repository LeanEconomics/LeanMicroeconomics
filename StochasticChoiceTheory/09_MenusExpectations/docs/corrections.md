# Corrections and departures: Preferences over menus and rational expectations (Chapter 8)

Page and item numbers refer to Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025).

1. **Page 112, footnote 2.** The discount factor is said to be identified under stationarity. This
   needs enough variation in the payoffs. With two prizes and no lotteries the discount factors
   `1 / 3` and `1 / 2` give the same choices (`claim_8_1_stationary_printed_false`). With lotteries
   the statement is true; it is proved in the deterministic two-period case
   (`claim_8_1_stationary`).
2. **Theorem 8.11, p. 116.** The sets of preferences need not coincide if a state has a constant
   utility (`theorem_8_11_printed_false`). The book mentions in the proof the assumption that all
   states are relevant. We define the relevant preferences as those that are not the complete
   indifference and have positive probability, and prove that they coincide (`theorem_8_11`). If all
   states are relevant, this is the printed statement (`theorem_8_11_finite`). The remark on the
   infinite case is proved for the support of the distribution of the normalized utility, weighted
   by its scale (`theorem_8_11_support`).
3. **Definition 8.12, p. 117.** The definition asks for a random expected utility in the sense of
   Definition 4.12, which has no ties, with finitely many realizations. With three or more prizes
   this is impossible, because every expected utility preference has indifference curves
   (`definition_8_12_printed_vacuous`). We allow ties with an unspecified tie-breaking rule
   (`REUTieRep`): a lottery is chosen for sure where it is the unique best element of the menu, and
   only where it is a best element. Random expected utility without ties, uniform tie-breaking and
   the tie-breakers of Gul and Pesendorfer are special cases (`reuTieRep_of_reuRep`,
   `reuTieRep_of_uniform`, `reuTieRep_of_tieBreaker`). As in Definition 4.12, constant utilities
   have probability zero under the data generating process.
4. **Axiom 8.14, p. 117.** The book does not define a menu without ties. Ours is: in every
   representation of `ρ` with finitely many realizations the best element of the menu is unique with
   probability one (`WithoutTies`). It is enough to check one representation (`withoutTies_iff`).
   The menu `A` is nonempty and does not contain `p`.
5. **Definition 8.13 and Theorem 8.15, pp. 117-118.** Read as a property of the representation at
   hand, Rational Expectations is not implied by Sophistication: the scale of the utility can
   compensate for wrong beliefs (`theorem_8_15_printed_false`). The theorem is true if the pair has
   Rational Expectations when some representation has them (`HasRationalExpectations`,
   `theorem_8_15`).
6. **State-independent scale, p. 118.** The states have to be nonredundant, that is, have positive
   probability and different preferences (`Nonredundant`, `claim_8_3_scale`). Without this
   assumption only the expected scale given the preference is identified, up to one factor
   (`claim_8_3_expected_scale`).
7. **Definition 8.16 and Theorem 8.17, pp. 118-119.** The preferences of period 2 are those with
   positive probability. Rational Expectations again means that some representation has them
   (`HasSingletonExpectations`), and ties are treated as in item 3.
8. **Definition 8.1, p. 112 (departure).** A decision tree is described by its payoff today and its
   continuation menu, so that smaller domains such as the simple domain are covered. The equation
   holds almost surely, and the utilities are adapted and integrable. A last period is modelled by a
   single alternative with utility zero afterwards.
9. **Definitions 8.3 and 8.7, pp. 115-116 (departure).** The expected maximum is required to be
   integrable for every menu. In Definition 8.7 the utility is an expected utility function almost
   surely, as in Definition 4.12.
