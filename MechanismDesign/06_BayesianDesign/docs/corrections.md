# Corrections and departures: Bayesian mechanism design (Chapter 6)

Page and item numbers refer to Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015).

1. **Proposition 6.2 (p. 117).** False as printed (`proposition_6_2_printed_false`), for the same
   reason as Proposition 5.8: a convex function on a convex set can jump at the boundary, and then
   the interim decision rule does not determine the interim payments up to a constant. It is true if
   `uᵢ(a, ·)` is also continuous on `Θᵢ` (`proposition_6_2`). Continuity along line segments is
   enough (`proposition_6_2_lineSegments`).
2. **Proposition 6.3 (p. 118).** At least two agents are needed. For one agent with two equally
   likely types, payments of 1 and -1 are ex ante budget balanced and have no ex post budget
   balanced equivalent (`proposition_6_3_one_agent_false`).
3. **"Equivalent" (pp. 118, 121, 127 and note 1).** Page 118 defines it by equal expected payments
   for all types *and all reports*. Note 1 and p. 127 say that Propositions 6.4 and 6.6 use the same
   notion. With this notion both are false, because it preserves incentive compatibility in both
   directions (`IsEquivalentFin.isBICFin_iff`, `proposition_6_4_strong_false`,
   `proposition_6_6_strong_false`). The notion that is meant is the one spelled out in Proposition
   6.4: the same rule and the same interim expected payments of *truthful* agents
   (`IsInterimEquivalentFin`; `IsEquivalentFin` is the notion of p. 118).
4. **Proposition 6.6 (p. 127), two agents.** For two agents and a prior of full support the
   identifiability condition holds if and only if the types are independent
   (`identifiable_two_agents_iff`). It then contradicts the Crémer-McLean condition, unless both
   agents have only one type (`cremerMcLean_identifiable_two_agents`). So the proposition has
   content only for three or more agents. An instance is `threeLaw`: three agents with two types
   each, where a type vector has probability 1/6 if all types are equal and 1/9 otherwise
   (`proposition_6_6_instance`).
5. **Proposition 6.6 (p. 127), proof.** The book refers to Kosenok and Severinov (2008) for the
   proof. The proof here is a different one, by the theorem of the alternative. It uses that the
   prior has full support, which the book assumes throughout Section 6.4. For at least two agents
   the two conditions are also necessary (`proposition_6_6_iff`).
6. **Definition 6.8 (p. 126).** The restriction to alternative distributions with `ν(θ) > 0` for all
   `θ` is immaterial if `μ` has full support (`identifiable_iff_all`).
7. **Proposition 6.4 (p. 121).** Full support of the prior is not needed. The Crémer-McLean
   condition implies that every type of every agent has positive probability
   (`CremerMcLean.marginal_pos`), and this is enough. The condition is also necessary
   (`proposition_6_4_converse`).
8. **Example 6.1 (p. 125).** "3 is the smallest integer" by which Figure 6.4 has to be multiplied is
   true if every lie has to be strictly worse than the truth. For incentive compatibility as in
   Definition 6.3 the factor 2 is enough: type 3 is then indifferent between the reports 2 and 3
   (`example_6_1_bic_iff`, `example_6_1_strict_iff`, `example_6_1_smallest_integer`,
   `example_6_1_printed_false`).
9. **Budget balance (p. 118).** The book argues that there is no Bayesian incentive-compatible,
   individually rational and ex post budget balanced mechanism if all candidates have "either a zero
   surplus or a deficit" in all states. The argument needs a deficit with positive probability; if
   the surplus is zero in all states, the budget is balanced. `claim_6_3_deficit` has this
   assumption.
10. **Belief revelation (p. 122).** False reports have to generate *positive* expected payments, not
    "negative" ones: the agent pays, as p. 124 says correctly (`exists_beliefScheme`).
11. **First-order condition (p. 123).** (6.6) is the condition for *minimising* the expected payment
    (6.3), not for "maximizing" it. The solution is the global minimum (`claim_6_4_log_rule`), if
    announcements that give probability zero to an event of positive probability are excluded; their
    expected payment is infinite.
12. **Remarks on the literature (p. 128).** "Proposition 1" should be Proposition 6.4.
13. **Genericity (p. 128).** "It is often true that for fixed finite type spaces generic probability
    distributions will satisfy" the condition is proved here for `#Θᵢ ≤ #Θ₋ᵢ` for all agents: the
    condition holds for a dense set of priors, and it is stable under small changes of the prior
    (`claim_6_4_6_generic`).
14. **Expectations (Sections 6.2 and 6.3).** The book does not discuss measurability and the
    existence of expectations. For general type spaces the assumptions are `IsRegularRule` for the
    decision rule and the utilities, and `HasInterimPayments` for the payments. The conditional
    distributions `μ(· ∣ θᵢ)` are given for every type and are related to `μ` by `IsConditional`;
    with finitely many types they are the usual ratios (`isConditional_finite`).
15. **Finite types (Section 6.4).** The definitions of Section 6.2 are used in a form with sums,
    which is proved to be the general one (`isBICFin_iff`, `isIRFin_iff`, `isExAnteBBFin_iff`,
    `isEquivalentFin_iff`, `isInterimEquivalentFin_iff`, `typesIndependentFin_iff`).
