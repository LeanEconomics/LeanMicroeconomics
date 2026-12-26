# Corrections and departures: Limits and extensions (Chapter 9)

Page and item numbers refer to Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001,
not to the published edition, in which some points may already be corrected.

1. **Proposition 9.1.** The statement omits condition (9.7), which the text assumes before it. If
   the first-best allocation satisfies (9.2), the first best is optimal and nothing is distorted.
   `InformedModel.proposition_9_1`, `InformedModel.proposition_9_1_no_conflict`,
   `InformedModel.proposition_9_1_printed_false`.
2. **(9.13) and (9.14).** (9.13) misplaces a parenthesis: the factor is `u'(Ū) - u'(U̲)`. Condition
   (9.14), which the book leaves to be checked ex post, holds at every optimal contract under (9.7);
   and so does the incentive constraint (9.1) that the first-order conditions leave out.
   `InformedModel.equation_9_8_13`, `InformedModel.proposition_9_1`,
   `InformedModel.optimal_iff_relaxed`.
3. **Proposition 9.1, uniqueness.** "The" optimal contract: existence is proved in general,
   uniqueness when `Φ(q) = S(q, θL) - S(q, θH)` is concave, an added hypothesis. The properties in
   the proposition hold at every optimal contract. `InformedModel.proposition_9_1_exists`,
   `InformedModel.proposition_9_1_unique`.
4. **p. 330.** The text says that the agent gets a negative payoff when `θL` realises and a positive
   one when `θH` realises. It is the reverse, as p. 329 and Figure 9.2a show.
   `InformedModel.proposition_9_1`.
5. **p. 331.** Ex ante contracting with risk neutrality never entails any allocative *inefficiency*;
   the draft prints "efficiency". Before (9.20), "(9.8) holds" refers to (9.7), and the output
   defined by (9.20) is above `q̲*`; the draft prints `q̲^IP < q̲*`.
   `InformedModel.equation_9_15_16`, `InformedModel.equation_9_20`,
   `InformedModel.claim_9_infinite_risk_aversion`.
6. **Remark 1, p. 333.** The signalling game need not have pooling equilibria. The capacity `x` can
   be a pooling equilibrium iff neither state prefers its best capacity at the price `θH`. The
   remark does not define the game; the formal version has a competitive market with a belief after
   every capacity. `InformedModel.claim_9_pooling_iff`.
7. **p. 336, "(9.25) is binding when" (9.28).** Condition (9.28) concerns (9.23) with the maximal
   penalty `P = l`. The maximal penalty is optimal in every regime. When (9.28) fails, the output of
   the inefficient agent rises towards `q̄*`. `EnforcementModel.equation_9_28_30`,
   `EnforcementModel.optimal_properties`, `EnforcementModel.enforced_bound`.
8. **(9.29), "sufficiently convex".** The assumptions of p. 335 do not give a solution of (9.29),
   nor uniqueness. The needed condition is that `(1-p)² c'(p)` is strictly increasing and unbounded.
   Existence of an optimal contract needs neither. `EnforcementModel.claim_9_probability`,
   `equation_9_29_printed_false`, `EnforcementModel.exists_optimal`.
9. **(9.31).** The last two terms have the wrong signs: `L^EP = L^SB + (1-ν) c(p) - pl/(1-p)`.
   `EnforcementModel.equation_9_31`, `EnforcementModel.equation_9_31_printed_false`.
10. **Proposition 9.2, first sentence.** It needs a bound on what the court can impose in total. If
   a refused contract may stipulate any payment by the agent, and only the additional penalty is
   bounded by his assets, a contract that is refused in equilibrium can do strictly better. The
   proposition holds if the enforced loss is at most `l/(1-p)`; with the endogenous penalties (9.24)
   this is automatic. `EnforcementModel.proposition_9_2`,
   `EnforcementModel.claim_9_endogenous_penalty`, `proposition_9_2_printed_false`.
11. **Proposition 9.3.** The threshold (9.39) needs `q̄* > 0`; otherwise it is `0/0`. At `δ = δ₀`
   the principal is indifferent. The threshold is always larger than one, so for `δ ≤ 1` separation
   is always better than pooling. `LongContract.proposition_9_3`,
   `LongContract.proposition_9_3_threshold_gt_one`.
12. **Remark 2, p. 342.** "It is optimal ... to randomize" is true for `δ ≥ δ₀`. For smaller
   discount factors complete separation can be optimal, as in an example for every `δ ≤ 1`. Complete
   pooling is never optimal if `q̄* > 0`. `BasicModelPartial.claim_9_partial_interior`,
   `BasicModelPartial.claim_9_partial_beats_pooling`,
   `BasicModelPartial.claim_9_partial_printed_false`.
13. **Proposition 9.4.** The probability without effort must be positive, `ν₀ > 0`, for the
   principal's best response to be defined at every belief. The equilibrium is then unique,
   including the boundary cases. `MixedModel.proposition_9_4`.
14. **p. 344, under-investment.** The condition `ψ/Δν ≥ Δθ q̄(ν₁)` must be strict: with equality the
   agent exerts effort for sure. `MixedModel.claim_9_under_investment`,
   `MixedModel.claim_9_under_investment_printed_false`.
15. **p. 346, investment by the principal.** With the status quo contract fixed in advance, the
   principal gets the social gain from his investment minus `Δθ q₀` times the increase in the
   probability of the low cost, so he invests too little.
   `MixedModel.claim_9_principal_investment_printed_false`.
16. **Section 9.6.1, assumptions.** Proposition 9.6 has `S'' = 0`, whereas the model has `S'' < 0`;
   the model here allows any concave surplus. Added hypotheses: a continuous density and positive
   outputs for all types (`LinearMenuModel.Interior`). The monotone hazard rate property follows
   from the hypothesis of the proposition. `LinearMenuModel.proposition_9_6`.
17. **(9.53).** The lower right entry of the Hessian is `-T''`, not `T''`; the printed matrix is
   never negative definite when `T'' > 0`. Moreover the Hessian gives only a local statement. The
   global one is proved directly from the convexity of the schedule. `equation_9_53`,
   `equation_9_53_printed_false`, `LinearMenuModel.claim_9_tangent_menu`.
18. **(9.55).** The factor is `exp(r ψ)`, not `exp(-r ψ)`. On pp. 351-352 the reference to (9.56)
   after (9.55) should be to (9.55), and "(9.56) and (9.58)" should be (9.56) and (9.57).
   `StaticEffort.equation_9_55`, `StaticEffort.equation_9_55_printed_false`.
19. **Proposition 9.7.** It needs that effort can be induced in the static model, `exp(rψ)(1-π₁) <
   1-π₀`, which Section 5.4.2 also needs. It is proved for all transfers and all effort strategies
   that depend on the history, for any number of periods; and for any finite number of outcomes if
   the static problem has a unique solution. `proposition_9_7_general`,
   `StaticEffort.repeated_optimal`.
20. **p. 353, the fixed fee.** It becomes infinitely large only in absolute value, and only if the
   static fixed fee is not zero; it can go to minus infinity. `claim_9_fixed_fee`.
21. **(9.60).** The coefficient of the Brownian motion is `σ`, not `σ²`, since the variance of
   output is `σ²`. `equation_9_60`, `equation_9_60_printed_false`.
22. **p. 353.** The utility function `-exp(-r x)` has constant absolute, not relative, risk
   aversion. `equation_9_61`.
23. **p. 355, assumptions on the cost of the signal.** `c_θss > 0`, `c_θs < 0` and `c_s(0, ·) = 0`
   for both types contradict each other. If `c_s(0, ·) = 0` for both types, the optimal signal is
   zero in the strictly concave problem of p. 356. The model requires `c_θs < 0`, strict concavity
   of the problem and a finite optimum; the signal is positive iff `ν c_s(s, θL) > c_s(s, θH)` for
   some `s > 0`. `SignalModel.claim_9_assumptions_inconsistent`,
   `SignalModel.claim_9_inada_printed_false`, `SignalModel.equation_9_71`.
24. **p. 355, who signals cheaply.** Under `c_θs < 0` signals are cheaper for the inefficient type,
   not for the efficient one. `SignalModel.claim_9_signal_cost`.
25. **(9.66).** The last two terms cancel as printed. They should be `c(s̲, θL) - c(s̲, θH)`.
   `SignalModel.equation_9_66`.
26. **p. 356, (P) and (P').** The participation constraint of the program is (9.68), not (9.67), and
   (P') omits the constant `-ν Δθ`. `SignalModel.claim_9_signal_optimal`.
27. **(9.71).** The factor is `ν/(1-ν)`, not `-ν/(1-ν)`; no positive signal solves the printed
   equation. `SignalModel.equation_9_71`, `SignalModel.equation_9_71_printed_false`.
28. **p. 357, (9.73) and (9.64).** The right-hand side of (9.73) is smaller than that of (9.64) iff
   the optimal signal is positive. `SignalModel.equation_9_72_73`.
29. **(9.85).** The last term should be `G(ε̂)/g(ε̂)`; the draft multiplies it by the left-hand
   side. The equation holds only if `ε̂ < ε̄`. `equation_9_85`, `proposition_9_8_printed_false`.
30. **Proposition 9.8, `ε̂ > 0`.** The monotone hazard rate property does not imply this. The slack
   is positive iff the left-hand side of (9.85) exceeds `G(0)/g(0)`, which fails for large errors.
   `claim_9_slack_sign`, `proposition_9_8_printed_false`.
31. **p. 360, `G(ε̂) < 1` and `q̄^BR > q̄^SB`.** For small errors the principal may prefer to
   exclude mistakes: then `ε̂ = ε̄`, `G(ε̂) = 1` and `q̄^BR = q̄^SB`. With uniform errors this is so
   whenever `ε̄` is at most a third of the left-hand side of (9.85). In general `q̄^BR ≥ q̄^SB`,
   strictly iff `ε̂ < ε̄` when `q̄^BR > 0`. `claim_9_trembling_corner`, `claim_9_uniform_slack`,
   `claim_9_trembling_distortion`, `claim_9_trembling_printed_false`.
32. **Proposition 9.8, uniqueness.** Existence is proved and the properties hold at every optimal
   contract. Uniqueness is not claimed. The constraints that the program omits hold if `2 ε̄ ≤ Δθ
   (q̲* - q̄*)` and `ε̄ < Δθ q̄^SB`. `proposition_9_8_exists`, `claim_9_inefficient_no_error`,
   `footnote_9_25`.
33. **Section 9.8.2.** The claim is verbal. The formal version has any finite number of types,
   strictly decreasing outputs, and an agent who moves only to a strictly better neighbour. The
   agent ends with the best payoff in the menu; if he is indifferent between his own contract and a
   neighbour he may stay at the neighbour. `OrderedMenu.claim_9_satisficing`.
34. **Section 9.9.** The optimality of the schedule `S(q) - T` is proved among all sets of options,
   not only menus with two options. `claim_9_information_gathering`.
35. **Continuous time, p. 353.** The optimality of linear contracts among all contracts of the
   continuous-time model is a cited result and is not proved. (9.63) is proved among linear
   contracts, for the output at the final date. `equation_9_63`.
36. **Footnote 12, p. 338.** The draft states the principle without a model. The formal game has
   finitely many deterministic options in period 1, chosen possibly at random, each with any
   promised menu for period 2. The principal then offers a finite menu, and each type separately
   keeps the promised menu or accepts the offer. Beliefs follow Bayes' rule on the path and are
   arbitrary off it; the offer is optimal after every option. No rule for ties is assumed. Random
   offers and random choices in period 2 are excluded. The principle holds for every contract and
   every equilibrium: `OptionContract.footnote_9_12`, `OptionContract.claim_9_no_loss`.
37. **Renegotiation-proofness, pp. 338-342.** The property depends on the beliefs, so it belongs to
   a contract together with the reports of period 1. The classes of the book agree with the game:
   separating contracts are those with an equilibrium with truthful reports and no renegotiation,
   pooling contracts those with one option and no renegotiation. For semi-separating contracts one
   direction is proved: every feasible one has such an equilibrium.
   `LongContract.separating_iff_equilibrium`, `LongContract.pooling_iff_equilibrium`,
   `PartialContract.feasible_equilibrium`.
