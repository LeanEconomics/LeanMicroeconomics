# Corrections and departures: Dominant strategy mechanisms (Chapter 7)

Page and item numbers refer to Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015).

1. **Proposition 7.3, p. 132.** False as printed, because a convex function can jump at the boundary
   of its domain: with two agents and types in `[0, 1]`, two mechanisms with the same decision rule
   can differ by more than functions of the types of the others (`proposition_7_3_printed_false`).
   It holds if the utilities are also continuous in the type (`proposition_7_3`); continuity along
   segments suffices (`proposition_7_3_segment`), and for open type spaces the printed statement is
   true (`proposition_7_3_isOpen`).
2. **Corollary 7.1, p. 134.** False as printed for the same reason (`corollary_7_1_printed_false`)
   and true with continuity (`corollary_7_1`), for open type spaces (`corollary_7_1_isOpen`) and on
   the unrestricted domain (`corollary_7_1_unrestricted`).
3. **Display (7.1), p. 134.** The text calls (7.1) the difference of the payments that the agent
   receives. With the printed sign it is the difference of the payments that the agent makes
   (`equation_7_1`); the difference of the receipts has the opposite sign
   (`claim_7_3_externality`).
4. **Text after (7.1), p. 134.** "Proposition 7.3 and its proof show that efficient decision rules
   can be implemented" refers to Proposition 7.4 (`claim_7_3_efficient_implementable`).
5. **Proposition 7.7, p. 136.** False as printed (`proposition_7_7_printed_false`), for two reasons.
   The weights cannot all be positive: a dictatorship over three alternatives satisfies PAD and is
   flexible (`proposition_7_7_positive_weights_false`). The maximum has to be taken over the range
   of the rule: a dictator who may choose three of four alternatives maximises no weighted criterion
   over all four (`proposition_7_7_range_needed`). In the corrected statement the weights are
   nonnegative and not all zero, and the maximum is over the range. The direction from the
   maximisation to PAD is `proposition_7_7_converse`. The other direction is Roberts' theorem, which
   the book cites without proof; it is stated as `RobertsStatement` and proved in
   `../10_RobertsHylland` (`Borgers.RobertsHylland.robertsStatement`).
6. **Proposition 7.6, p. 135.** False as printed (`proposition_7_6_printed_false`): in a
   dictatorship over three alternatives whose ties are broken against a second agent, PAD holds and
   the rule is flexible, but it is not weakly monotone in the type of the second agent. The
   corrected statement is an equivalence: a flexible rule on the unrestricted domain is
   implementable if and only if it satisfies PAD and is weakly monotone in the type of every agent
   who is not influential (`proposition_7_6`). An agent is influential (`IsInfluential`) if a change
   of the types can overturn a decision for `a` in favour of `b` although all other agents move
   in favour of `a` against `b`; this holds exactly if the weight of the agent is
   positive (`isInfluential_iff`). If all agents are influential, PAD suffices
   (`proposition_7_6_influential`). Both results have the corrected statement of Roberts' theorem
   as an explicit hypothesis, which `../10_RobertsHylland` removes.
7. **Proposition 7.8, p. 136.** Correct with the positive weights printed in Proposition 7.7
   (`proposition_7_8_printed`), also if the maximum is only over the range (`proposition_7_8`). With
   the nonnegative weights of the corrected Proposition 7.7 it fails
   (`proposition_7_8_zero_weight_fails`). The rule is then implementable if and only if it is
   implementable in the type of every agent with weight zero (`proposition_7_8_iff`), which on the
   unrestricted domain means weakly monotone (`proposition_7_8_iff_unrestricted`). It suffices that
   the reports of these agents are ignored (`proposition_7_8_ignoring`), or that ties are broken by
   further weighted criteria in one of which the agent has a positive weight
   (`proposition_7_8_lexicographic`).
8. **Proposition 7.10, p. 138.** Needs a number of agents other than one, since the proof divides by
   `N - 1`. With one agent every efficient rule has a budget balanced VCG mechanism, but the
   condition requires constant welfare (`proposition_7_10_printed_false`).
9. **Proof of Proposition 7.10, p. 138.** The functions `τᵢ` are defined on `Θ₋ᵢ`, not on `Θᵢ`. In
   (7.8) `f(θ₋ᵢ)` is `fᵢ(θ₋ᵢ)`.
10. **Text at the end of Section 7.5, p. 140.** That individually rational VCG mechanisms have no
   surplus is true in the trade model if the lowest type of the buyer is at most the highest type
   of the seller (`claim_7_5_trade_no_surplus`). Otherwise trade is always efficient, and there are
   such mechanisms with a surplus (`trade_surplus_if_always_efficient`). In the public goods model
   it is proved if the lowest valuations add up to at most the cost (`claim_7_5_public_no_surplus`).
11. **Problem (b), p. 140.** Strict monotonicity of `μᵢ` is not enough. The payments `μᵢ⁻¹(pᵢ)`,
   with VCG payments `pᵢ`, exist if `μᵢ` is onto (`problem_7_b`) or if the payments of some VCG
   mechanism are values of `μᵢ` (`problem_7_b_range`). For a bounded `μᵢ` an efficient rule can fail
   to be implementable (`problem_7_b_onto_needed`).
12. **Problem (c), p. 140.** The answer is no, for every interval of values with more than one
   point. Nothing is assumed about the allocation in case of a tie, and the good may be allocated at
   random (`problem_7_c`).
13. **Propositions 7.2 and 7.3, Corollary 7.1 (generality).** Finiteness of the set of alternatives
   and boundedness are not needed in Proposition 7.2 (`proposition_7_2_general`). In Proposition 7.3
   and Corollary 7.1 the type spaces may be convex subsets of any real topological vector spaces.
14. **Section 7.2, p. 131 (added hypotheses).** The statements on beliefs and on random payments
   assume that the utilities from reports and the payments are integrable (`claim_7_1_bayesian`,
   `claim_7_2_deterministic_payments`).
15. **Definitions (departure).** The type vector `(θᵢ', θ₋ᵢ)` is written as `θ` with the component
   of agent `i` replaced by `θᵢ'`, so that statements for all `θ₋ᵢ` are statements for all `θ`. The
   functions `τᵢ` and `fᵢ` are functions on the set `Others Θ i` of the vectors `θ₋ᵢ`.
