# Corrections and departures: The theorems of Roberts and Hylland (Propositions 7.7 and 10.12)

Page and item numbers refer to Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015).

1. **Proposition 7.7, p. 136.** The book cites Roberts' theorem without proof, with weights
   `kᵢ > 0` and the maximum over all alternatives; in this form it is false
   (`Borgers.DominantDesign.proposition_7_7_printed_false`). It is proved here with weights that are
   nonnegative and not all zero and the maximum over the range of the rule (`proposition_7_7`). If
   every alternative is chosen for some types, the maximum is over all alternatives
   (`roberts_of_surjective`).
2. **Proposition 7.6, p. 135.** False as printed
   (`Borgers.DominantDesign.proposition_7_6_printed_false`). The corrected statement adds weak
   monotonicity in the type of every agent who is not influential (`proposition_7_6`); if every
   agent is influential, the printed conclusion holds (`proposition_7_6_influential`).
3. **Propositions 7.6 and 7.7, the set of alternatives.** The book assumes that it is finite. The
   corrected propositions hold without this assumption, but this adds no rules with infinitely many
   decisions: the range of a flexible rule that satisfies PAD on the unrestricted domain is finite
   (`roberts_range_finite`).
4. **Proposition 7.7, flexible rules.** The assumption cannot be dropped. For two agents and two
   alternatives the unanimity rule is surjective and implementable, but it maximises no weighted
   criterion (`proposition_7_7_two_alternatives_false`).
5. **Proposition 10.12, p. 196: negative unanimity is redundant.** The statement asks for positive
   and negative unanimity. With at least three candidates negative unanimity follows from positive
   unanimity and incentive compatibility (`hylland_negative_of_positive`). Negative unanimity alone
   is not enough: drawing a pair of candidates at random and choosing the one that agent 1 prefers
   is a counterexample (`hylland_negative_not_sufficient`).
6. **Proposition 10.12, p. 196: generality.** The book states the result, without proof, for two
   agents and three candidates (`proposition_10_12_book`). It is proved here for any finite number
   of agents and any finite set of at least three candidates (`proposition_10_12`). With two
   candidates it is false (`hylland_two_candidates_false`).
7. **Definition 10.11, p. 178: measurability.** The book notes that its definition of a Bayesian
   equilibrium leaves out measure-theoretic structure. `IsBayesianMechanismEquilibrium` compares
   integrals under the beliefs without a measurability condition on the strategies. Such a
   condition is not needed for Proposition 10.12: at the types with certainty the integrands are
   constant almost surely.
8. **Definition 10.7, p. 177.** The printed condition asks for types `τ_i` and `τ_-i`, and then
   uses `τ_-i` again as a bound variable of the event that has probability one.
   `HasLargeVarietyOfCertainties` states only the type `τ_i`; types of the others with the given
   payoff types exist because the event has probability one.
9. **Type spaces.** The type space enters Proposition 10.12 through three functions: the utility
   function of a payoff type, the payoff type of a type, and the belief of a type about the types
   of the others. Belief hierarchies are not used. The assumption that every utility function
   without ties belongs to a payoff type (p. 195) is the hypothesis that the maps `U i` are
   surjective; several payoff types may have the same utility function.
