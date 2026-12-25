# Corrections and departures: Robust mechanism design (Chapter 10)

Page and item numbers refer to Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015).

1. **Display (10.8), p. 175.** The proof of Proposition 10.1 says that the conditional distribution
   of `θ₋₁` given the vector `τ` of all types depends only on the belief type of player 1. The
   condition must be the type `τ₁` of player 1 alone. As printed the statement is false
   (`equation_10_8_printed_false`: two players with independent, uniform types); the corrected one
   is `equation_10_8`. The proof and the proposition are right with this correction.
2. **After Proposition 10.1, p. 175.** The text says that with a further column in Figure 10.1 "both
   players' belief types would be stochastic". It should say payoff types, conditional on the belief
   types (`claim_10_3_stochastic`).
3. **Definition 10.6, p. 177.** In the definition of a finite type the condition `β̂ᵢ(τᵢ) = bᵢ`
   should be that the *hierarchy* of beliefs of `τᵢ` is `bᵢ`, in the notation of p. 173
   `b̂ᵢ(τᵢ) = bᵢ`: the belief `β̂ᵢ(τᵢ)` is a distribution on `T₋ᵢ` and `bᵢ` is a hierarchy
   (`IsFiniteType`).
4. **Definition 10.7, p. 177.** The definition asks for types `τᵢ` and `τ₋ᵢ`, but `τ₋ᵢ` is not used
   (it is a bound variable in the event which follows). `LargeVarietyOfCertainties` asks only for
   `τᵢ`.
5. **Proposition 10.3, p. 180.** The reduced direct mechanism is defined by choosing for each payoff
   type a type with this payoff type. This is possible only if every payoff type occurs in the type
   space (`claim_10_6_choice_iff`), which is not assumed. `proposition_10_3` takes the choice as
   given. In Proposition 10.4 the large variety of certainties implies that a choice exists.
6. **Proposition 10.1, p. 174.** Full support of the prior is not needed; it is enough that the
   vector of belief types has positive probability (`proposition_10_1_general`).
7. **Lotteries and beliefs.** Beliefs, priors and lotteries over alternatives are distributions with
   finite support on arbitrary sets, not probability measures on finite sets or products of
   intervals. For finite type spaces and for the space of finite types nothing is lost.
8. **First-order beliefs, p. 170.** In the recursive construction of hierarchies the first-order
   beliefs are distributions on pairs of a payoff type and an element of a one-point set. This is
   only a change of notation (`firstStage`, `claim_10_3_first_order`).
9. **Universal type space, Definition 10.5, p. 176.** It is not constructed here, since with beliefs
   of finite support it is not the space which the book means. The set of hierarchies is
   `Hierarchy`; results about large type spaces are stated for every type space with the properties
   used (`LargeVarietyOfCertainties`, `IsBeliefComplete`, `IsLocallyFinite`) and for the space of
   finite types, which is constructed (`finiteTypes`).
10. **Definition 10.4, p. 173.** `IsCommonPrior` requires positive probability of every type of
    every agent, so that the conditional distributions are defined. The definition covers finite
    supports only. The book also restricts common priors to finite type spaces. The claim that the
    space of finite types has no common prior is proved for arbitrary positive weights
    (`claim_10_4_no_common_prior`).
11. **Proposition 10.5, pp. 181-182.** The proof goes through the finite belief-closed subsets one
    after the other. If the sets of payoff types are not countable, there are uncountably many of
    them, and the steps have to be continued transfinitely. The proof here uses Zorn's lemma instead
    (`proposition_10_5_general`); no restriction on the payoff types is needed.
12. **Proposition 10.6, pp. 183-184.** The book sketches the proof with Farkas's lemma. The proof
    here separates a belief from the convex hull of the other beliefs (`exists_scoring`). It is
    added that condition (ii) is also necessary (`proposition_10_6_iff`). An alternative `q τ` may
    be a lottery if the utility `uᵢ(a, θ)` is an expected utility.
13. **Proposition 10.7 (v), p. 187.** The signs of the payments are reversed. The types in `T̂ᵢ`
   think that the event `T̂₋ᵢⱼ` is unlikely, so agent `i` must bet against it: `i` pays one dollar
   more and `j` one dollar less if `τ₋ᵢⱼ ∈ T̂₋ᵢⱼ`, and otherwise `i` pays `c` less and `j`
   pays `c` more (`proposition_10_7`). With the printed signs the proposition is false
   (`proposition_10_7_printed_false`: three agents with two types each).
14. **Proposition 10.7, pp. 186-187, the assumptions.** The bounds `0 ≤ p - ε` and `p + ε ≤ 1` follow
   from the conditions (i) and (ii) (`TypeSpace.IsBettingEvent.bounds`). If `p + ε = 1` the printed
   upper bound for the odds divides by zero; `proposition_10_7_general` has bounds without division,
   which then allow all odds above the lower bound. That there are at least three agents and that
   `T̂₋ᵢⱼ` is a proper subset need not be assumed.
15. **Proof of Proposition 10.8, p. 188.** The proof says that a type with another payoff type and
   *the same* beliefs exists because the type space has a large variety of certainties. This does
   not follow from Definition 10.7: the two types may have different beliefs which are both certain
   of `θ₋ᵢ`. The proposition is right, since the proof works with any such type
   (`proposition_10_8`).
16. **Proposition 10.9, p. 189.** In the quasi-linear case the gap in item 3 matters, and the
   proposition is false as printed (`proposition_10_9_printed_false`). If the payoff types are
   common knowledge, the type space has a large variety of certainties, but a mechanism can punish
   contradictory reports, and rules can be implemented which are not ex post implementable. The
   proposition holds if for every agent `i` and all `θ₋ᵢ` there is one belief which is certain of
   `θ₋ᵢ` and is held together with every payoff type of `i` (`TypeSpace.HasSharedCertainties`,
   `proposition_10_9`). The space of all finite types has this property
   (`proposition_10_9_finite_types`), and so has every type space in which each belief is held with
   every payoff type.
17. **Propositions 10.10 and 10.11, pp. 193-194, the assumptions.** Two agents are enough; the book
   assumes three. Some agent must have at least two payoff types, otherwise each agent has only one
   finite type. The auction is formalised with values in an interval `[lo, hi]`, `lo < hi`.
18. **Propositions 10.10 and 10.11, the bets.** The book derives the results from Proposition 10.7,
   but on the space of all finite types the conditions of that proposition cannot hold for all types
   (`claim_10_7_belief_complete_no_event`), and in the bilateral trade problem there is no third
   agent on whose type two agents could bet. The proofs here use a bet between two agents about
   their own types, and Proposition 10.5 for the choices of all other types (`exists_improvement`).
19. **Proposition 10.10, the payments.** Without a restriction on the payments of the designer the
   proposition holds for a trivial reason: the designer can pay every agent one dollar more
   (`claim_10_10_lump_sum`). `proposition_10_10` says more: the dominating mechanism has the same
   lottery over alternatives and the same revenue for every type vector.
20. **After Proposition 10.11, p. 195.** The ex post sum of the utilities of the agents is affected
   by transfers from and to the designer, and if welfare is this sum every mechanism is dominated
   (`claim_10_10_agents_sum`). The claim of the text is right if the transfers which the designer
   receives are added (`claim_10_10_surplus_transfers`, `claim_10_10_surplus`).
21. **Problem 10.13 (b), p. 203.** "Ex post Pareto dominates" should probably be "interim Pareto
   dominates". The equilibrium with a truthful buyer and a seller who chooses the price from which
   he expects more dominates the fixed price in the interim sense (`problem_10_b_interim`). No
   strategies in which some type of the seller chooses the price 0.4 with positive probability
   dominate ex post (`problem_10_b_never_expost`): he loses if the value of the buyer is above 0.5.
   As printed the statement is still true, for an equilibrium in which the price is always 0.5 and
   the buyer also buys if her value is exactly 0.5 (`problem_10_b`).
22. **Problem 10.13 (c), p. 203.** The dominating mechanism is better on a type space only if some
    types with inconsistent or optimistic beliefs exist. On every type space no type is worse off
    (`problem_10_c_weak`); the strict part is proved on the space of all finite types
    (`problem_10_c`), and for every type space with the properties used (`problem_10_c_general`).
23. **Definition 10.15, p. 192.** The book writes `uᵢ(g(τ))`. Utility may depend on payoff types, so
    the utilities are taken at the payoff types of `τ`; outcomes are lotteries, so utilities and
    transfers are expected values.
24. **Definition 10.16, p. 192.** The welfare of a mechanism with an equilibrium is defined through
    the direct mechanism with the same outcomes (`RanksAbove`), since Definition 10.14 is about
    direct mechanisms only.
25. **Proposition 10.13, p. 199, the condition on `η` in the proof.** The proof takes any `η` with
   `1/2 < η < 1` and says that both players prefer `b` to `p`-random dictatorship. Player 1 gets `p`
   and player 2 gets `1 - p` from random dictatorship, so this holds exactly if `η > max p (1 - p)`
   (`claim_10_11_agreement_preferred_iff`), and the strategies are an equilibrium exactly if
   `η ≥ max p (1 - p)` (`claim_10_11_agreement_equilibrium_iff`). For `p = 9/10`, `η = 3/5` both
   fail (`claim_10_11_agreement_printed_false`). The proposition is true (`proposition_10_13`).
26. **Propositions 10.13 and 10.15, pp. 199-200, arbitrary equilibria.** For all types other than the
   special ones the proofs take any Bayesian equilibrium in truthful strategies. This is not enough:
   on the space of finite types there is an equilibrium in truthful strategies which elects, for
   some types, the candidate whom both agents like least (`exists_truthful_equilibrium_worst`). It
   violates negative unanimity (`proposition_10_13_proof_printed_false`) and has less ex post equity
   than random dictatorship at some type vector (`proposition_10_15_proof_printed_false`). The
   proofs here use equilibria in which, in addition, nobody lists his worst candidate as acceptable;
   their existence is `exists_truthful_equilibrium`.
27. **Proposition 10.15, p. 200, `p = 0` and `p = 1`.** The proposition includes these weights, but
   the strategies which the proof takes from Proposition 10.13 are then not an equilibrium for any
   `η < 1` (`claim_10_11_agreement_degenerate`). The proposition is true (`proposition_10_15`). The
   proof here uses other types: one agent accepts the compromise because he wrongly believes that
   the others will refuse it.
28. **Endnote 8, p. 197.** The note says that a deterministic dictatorship (`p = 1`) is obviously not
   dominated in terms of interim Pareto welfare. On the space of finite types it is dominated, by
   the mechanism of Definition 10.20 with the same weight (`endnote_8_printed_false`); so
   Proposition 10.13 holds for all `p ∈ [0, 1]` (`proposition_10_13_all_weights`). The claim is true
   on type spaces with a common prior (`endnote_8_common_prior`).
29. **Proposition 10.15, p. 195, the number of candidates.** The book leaves open whether the
   proposition generalises to more than three candidates. It does, for any number of agents
   (`proposition_10_15_general`): if nobody lists his worst candidate, a compromise has at least the
   ex post equity one half, and random dictatorship has at most one half unless all agents agree on
   the best candidate (`truthful_equity`).
30. **Proposition 10.15, p. 201, the third case of the proof.** The proof says that random
   dictatorship has the welfare zero if the agents differ in the best and in the worst candidate.
   This is false: if player 1 ranks `a, c, b` and player 2 ranks `b, a, c`, the welfare is `p / 2`
   (`claim_10_11_zero_welfare_printed_false`). The comparison which the proof needs is
   `truthful_equity`.
31. **Misprints, pp. 200-201.** In the proof of Proposition 10.14 the joint probability of `b` and
   `c` is more than `1 - p`, not more than `p`. In the proof of Proposition 10.15 the set of player
   2 is `{c, b}`, not `{a, b}` (`claim_10_11_printed_sets_false`); the welfare of random
   dictatorship for the types of the example is 0, not 1 (`claim_10_11_agreement_equity`); and
   if both agents like the same candidate least and different candidates best, these are chosen with
   the probabilities `p` and `1 - p`, not 0.5 (`claim_10_11_half_printed_false`).
32. **Weakly dominated strategies, p. 198.** The claim that an untrue ranking of the acceptable
   candidates is weakly dominated by the true ranking needs a positive weight of the agent
   (`claim_10_11_true_ranking`). For the weight zero the ranking has no influence
   (`claim_10_11_true_ranking_zero_weight`). The claim on the most preferred candidate holds for all
   weights (`claim_10_11_add_best`).
33. **Type spaces in Section 10.11.** The propositions are proved for every type space with the
   properties which the proofs use, and then for the space of finite types. Propositions 10.13 and
   10.15 use that every type vector lies in a finite belief-closed subset, for the existence of
   equilibria, and that the type space contains the finite type spaces
   (`TypeSpace.ContainsFiniteSpaces`). Proposition 10.14 uses that every payoff type is held with
   certainty about any types of the others (`TypeSpace.CertainOfTypes`). The universal type space,
   which is not constructed here, contains the finite type spaces and has the property for
   Proposition 10.14, but not the property for the existence of equilibria.
34. **Numbers of agents and candidates.** The book has two agents and three candidates. The general
   versions have any finite number of agents, with a distribution `P` in the place of `p` and
   `1 - p`, and any finite number of candidates (at least three; at least two in Proposition 10.14).
   Propositions 10.13 and 10.15 need at least two agents. In Proposition 10.14 the mechanism may
   have infinitely many strategies.
