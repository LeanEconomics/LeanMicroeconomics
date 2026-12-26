# Corrections and departures: Incentive and participation constraints with moral hazard (Chapter 5)

Page and item numbers refer to Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001,
not to the published edition, in which some points may already be corrected.

1. **Page 188, `C_k^SB > C_k^FB`.** The inequality is said to be strict when an incentive constraint
   binds. The model allows a risk-neutral agent (`u'' ≤ 0`), for whom the constraint binds at an
   optimum that costs exactly `h(ψ_k)`. It is strict for a strictly risk-averse agent. Lean:
   `EffortTable.cost_gt_firstBest`, `claim_5_strict_printed_false`.
2. **(5.3)-(5.4) (p. 188).** The optimal utility levels are assumed to be interior. Then the
   multipliers exist without a constraint qualification, and participation binds. Existence and
   uniqueness of the least-cost contract need strict risk aversion, positive probabilities and
   closed sublevel sets of `h`, which hold for the standard utility functions. Lean:
   `EffortTable.equation_5_3`, `EffortTable.exists_isCostMin`.
3. **Validity of the local approach (p. 188).** The statement also needs the disutility of effort to
   be convex in the size of effort. It is proved here for finitely many outcomes; the book only
   proves the case of Section 5.2.3. Lean: `EffortTable.claim_5_local_approach`.
4. **Proposition 5.1 and p. 190.** "One can find values of `S̄ - S̲`" that satisfy (5.5) and (5.11)
   is not true for every technology for which `e₁` cannot be implemented. With `π = (1/10, 1/2,
   9/10)`, `ψ₁ = 1`, `ψ₂ = 19/10` and `h(u) = u + u²/200` no returns satisfy even (5.5); with `h(u)
   = u + u²/2` the return `26/5` satisfies both. The exact condition is that the lower bounds of
   (5.5) and (5.11) are below the upper bound of (5.5). Lean: `ThreeEfforts.proposition_5_1`,
   `ThreeEfforts.claim_5_returns_exist_iff`, `claim_5_returns_printed_false`,
   `proposition_5_1_instance`.
5. **Section 5.2.2 (p. 190).** `ψ' > 0` can hold only for `e > 0`, since `ψ'(0) = 0`. At `e = 0` the
   incentive constraint (5.15) is the inequality `t̄ - t̲ ≤ 0`. The assumption `ψ''' > 0` is
   weakened to a nondecreasing `ψ''`, and `ψ'' > 0` is assumed on `(0, 1)`. Lean: `EffortCost`,
   `EffortCost.equation_5_15`.
6. **Pages 192-195, regularity.** The densities and their derivatives in effort are continuous on
   the compact rectangle of efforts and outputs. A contract is measurable, with integrable payment
   and utility. The solution of the relaxed problem is taken to have a positive effort and payments
   that are interior almost everywhere. That a solution exists is not a consequence of the
   assumptions (p. 192), so it is a hypothesis of Propositions 5.2 and 5.3; a model in which it
   exists is solved explicitly. Lean: `EffortModel`, `EffortModel.proposition_5_2`,
   `EffortModel.proposition_5_3`, `linearModel_solution`, `claim_5_no_optimum`.
7. **Page 194, misprints.** The first integral runs over `[q̲, q̄]`, not `[0, q̄]`. The incentive
   constraint that a constant payment violates is (5.20), not (5.22).
8. **Proposition 5.2 (p. 194).** The solution is determined only up to null sets, so that it is
   strictly increasing outside a null set. Lean: `EffortModel.proposition_5_2`,
   `EffortModel.relaxed_unique`.
9. **CCDF (p. 195).** `F_ee > 0` for all `(q, e)` is impossible at the extreme outputs, where `F` is
   constant in effort. The property used is that `F(q|·)` is convex for every `q`. Lean:
   `EffortModel.CCDF`, `EffortModel.agent_concave`.
10. **Remark 2 (p. 195).** With `q = e + ε` and `ε` distributed on the whole line, CCDF makes the
   density of `ε` nondecreasing. A probability density on the whole line cannot have this property.
   So CCDF is not only hard to justify there but impossible. Lean: `claim_5_noise_ccdf`,
   `claim_5_noise_impossible`.
11. **Proposition 5.3 (p. 195).** The participation constraint is (5.19), not (5.18). MLRP is needed
   only at the effort of the solution. The principal's problem may have several optimal efforts; the
   statement is that the solution of the relaxed problem solves the original one, that every
   solution of the original problem solves the relaxed one, and that the contract is unique for a
   given effort. Lean: `EffortModel.proposition_5_3`.
12. **(5.29) (p. 195).** The multiplier of the bracket `∫ u(t) f_ee dq - ψ''` is `λ`, that of the
   incentive constraint (5.20), not `μ`. The derivative of the participation constraint in effort is
   zero by (5.20). In the solved example the printed condition fails. Lean:
   `EffortModel.equation_5_29`, `EffortModel.equation_5_29_printed_iff`,
   `equation_5_29_printed_false`.
13. **Page 197.** "`C₁^SB = ψ₁` is the first-best cost" should read `C₁^FB`.
14. **(5.36) and (5.38) (p. 200).** The strict inequalities need `π₀ > 0`. For `π₀ = 0` the
   second-best cost of one effort is the first-best cost, and the two incremental costs are equal.
   The contract that pays only after two successes is the only optimal one if `π₀ > 0`. Lean:
   `SymTasks.equation_5_36`, `SymTasks.equation_5_38`, `SymTasks.costTwo_isCostMin`.
15. **Figure 5.2 (p. 199).** The figure shows an interval of benefits with exactly one effort
   whenever `π₀ ψ₂/(π₁ + π₀) ≥ ψ₁`. This interval is nonempty iff `ψ₂ ≥ 3 ψ₁`, which does not
   follow: for `π₀ = 1/2`, `π₁ = 3/4`, `ψ₁ = 1`, `ψ₂ = 13/5` the condition of the caption holds and
   one effort is never optimal. Lean: `SymTasks.figure_5_2`, `figure_5_2_printed_false`.
16. **Proposition 5.4 (p. 201).** The verbal statement is made precise with the incremental cost
   `C₂^SB - C₁^SB` in comparison with `ψ₂ - ψ₁`, for `π₀ > 0`: it is larger iff `π₀ ψ₂ > (π₁ + π₀)
   ψ₁`, when only the local constraints bind, and smaller iff the opposite strict inequality holds,
   when only the global one binds. In the case of equality both bind and the two costs agree. Lean:
   `SymTasks.proposition_5_4`.
17. **(5.40) (p. 202).** The last coefficient on the left is `(1 - π₁)²`, not `1 - π₁²`; (5.43) is
   right. Lean: `SymTasks.feasible_sym_iff`.
18. **Quadratic inverse utility, `h(u) = u + r u²/2` (pp. 203-218, 227-230).** The function
   increases only for `u ≥ -1/r`. The formulas of Propositions 5.5 and 5.7 and of the costs hold if
   the lowest utility level of the optimal contract is at least `-1/r`. This is a hypothesis of each
   statement, satisfied for all small `r`, and it is checked in the examples. Lean:
   `SymTasks.proposition_5_5`, `TwoTasks.proposition_5_7`, `SymTasks.proposition_5_5_instance`,
   `TwoTasks.figure_5_7_instance`.
19. **Proposition 5.5 (p. 203).** The three regimes and their bounds are right. The local
   constraints bind iff `ψ₂ ≥ ρ ψ₁` and the global one binds iff `ψ₂ ≤ 2 ψ₁`, with `ρ = (Δπ² + 2 π₁
   (1 - π₁))/(Δπ² + π₁ (1 - π₁))`; at the end points one of the binding constraints has the
   multiplier zero. The contract is optimal among all contracts on the four outcomes, not only among
   those that treat the tasks alike. Lean: `SymTasks.proposition_5_5`.
20. **(5.48) (p. 204) and (5.55)-(5.56) (p. 207).** In (5.48) `π(1 - π)` is `π₁ (1 - π₁)`. In (5.55)
   and (5.56) the term `ψ²/2` in the bracket is `ψ₁²/2`, as in (5.54). On p. 206 the rule for one
   effort is (5.45), not (5.46). The incentive cost per local constraint on p. 207 is `r (ψ₂ - ψ₁)²
   π₁ (1 - π₁)/(2 Δπ²)`; the square of `Δπ` is missing. Lean: `SymTasks.equation_5_45_5_50`,
   `SymTasks.equation_5_51_5_56`, `SymTasks.equation_5_56_iff`.
21. **Proposition 5.6 (p. 208).** The verbal statement is made precise: whenever both efforts are
   second-best optimal they are first-best optimal, some benefits make them optimal only in the
   first best, and the range of benefits with one effort is longer than in the first best. Lean:
   `SymTasks.proposition_5_6`.
22. **Pages 210-211.** The utility levels (5.133)-(5.136) are in Appendix 5.3, not in Appendix 5.2.
23. **Page 213, noisier performance.** The comparison keeps `Δπ²` and `ΔS²` fixed and increases `π₁²
   (1 - π₁²)`. The statement on the areas of Figure 5.7 is proved in this form. Lean:
   `TwoTasks.claim_5_noisier`.
24. **(5.69) (p. 215).** The first inequality uses `t̄ > t̲`, printed as `t̲ > t̲`. The middle term
   equals `ψ/Δπ(I)` and the last inequality is strict. Lean: `Tenancy.equation_5_69`.
25. **Interlinking (p. 215).** That the contract with a verifiable investment "may no longer be
   optimal" is made exact: it stays optimal iff it satisfies (5.66). Both cases occur for
   logarithmic utility, according to the cost of the investment. The payments must be admissible
   with and without the cost of the investment. Lean: `Tenancy.claim_5_interlinking`,
   `Tenancy.claim_5_interlinking_instance`.
26. **(5.70), (5.74) and (5.75) (p. 217).** The first terms of the costs are `ψ₁`, `ψ₂` and `ψ₁`,
   not `ψ₁²`, `ψ₂²` and `ψ₁²`. Lean: `Ownership.equation_5_70`, `Ownership.equation_5_74`,
   `Ownership.equation_5_75`.
27. **Maintenance (p. 217).** The program (5.71)-(5.72) leaves out the deviations in which the owner
   neglects the asset. They are not profitable if `V` is at least the highest income of the agent at
   the optimal contract. Lean: `Ownership.claim_5_maintenance`.
28. **Power of incentives (p. 218).** The comparison of (5.76) and (5.77) does not need a small `r`:
   the agent who owns the asset has higher-powered incentives for every convex inverse utility
   function. Lean: `Ownership.claim_5_high_powered`.
29. **Slope of the incentive constraint (p. 221).** The printed condition `(1 - π₀)/(1 - π₁) >
   g'(ū₀) > g'(u̲₀) > π₀/π₁` cannot hold for a concave `g`, since `ū₀ > u̲₀`. The two derivatives
   are interchanged; the condition is `(1 - π₀)/(1 - π₁) > g'(u̲₀) ≥ g'(ū₀) > π₀/π₁`. Lean:
   `NonSep.claim_5_slope`.
30. **A slack participation constraint (pp. 221-222).** The book argues with Figure 5.9 only. It is
   proved here for `u₀(t) = log(1 + t)` and `u₁(t) = log(1 + t) - k/(1 + t)`, with `π₀ > 0` and `k ≥
   Δπ/(π₀ (1 - π₁))`. Lean: `claim_5_rent`.
31. **The risk premium in (5.84) (p. 222).** The signs of the two exponents are interchanged. The
   premium is `c(π, x) = (1/r) ln(π exp(-r (1 - π) x) + (1 - π) exp(r π x))`; the printed formula is
   `c(π, -x)`. Lean: `equation_5_84`, `equation_5_84_printed_false`.
32. **(5.87)-(5.88) (p. 223).** The solution `Δt^SB` exists iff `exp(r ψ) < (1 - π₀)/(1 - π₁)`.
   Otherwise no contract induces effort, because the utility function is bounded above. The
   condition is missing in the book. Lean: `CaraInducible`, `caraFeasible_iff`,
   `equation_5_87_5_88`, `caraInducible_instance`.
33. **Remark 3 (p. 224).** The explicit solution has a wrong sign. With mean-variance preferences it
   is `(1 - √(1 - (2 r ψ/Δπ)(1 - π₁ - π₀)))/(r (1 - π₁ - π₀))` when the root exists and `π₀ + π₁ ≠
   1`, and `ψ/Δπ` for `π₀ + π₁ = 1`. The printed value never solves the equation. The limit `ψ/Δπ`
   for small `r` is right. Lean: `claim_5_mean_variance`, `claim_5_mean_variance_printed_false`.
34. **(5.93) (p. 225).** On the left `(1 - π) u(t̲)` is `(1 - π₁) u(t̲)`. Lean: `SchemeFeasible`.
35. **The multiplier `λ` (p. 226).** The printed `λ = (π₁ (1 - π₁)/Δπ)(u'(t̲) - u'(t̄))` lacks the
   denominator `π₁ u'(t̲) + (1 - π₁) u'(t̄)`; its sign is right. Lean: `equation_5_96_5_97`.
36. **(5.98)-(5.102) (p. 226).** Existence of the optimal scheme is proved if utility is unbounded
   below, the average output is an admissible transfer and the utility level `u(π₁ q̄ + (1 - π₁) q̲)
   + (1 - π₁) ψ/Δπ` is available. Lean: `equation_5_98_5_99`, `claim_5_less_effort`.
37. **Appendix 5.1, `h'(u) = r u` (p. 227).** The derivative of `h(u) = u + r u²/2` is `1 + r u`. So
   `μ = 1 + r ψ₂`, not `r ψ₂`, in (5.107) and in Appendix 5.3 (p. 230). The utility levels are not
   affected. Lean: `TwoTasks.contract_isLevelMin`.
38. **(5.106) (p. 227).** The factor of `λ_g Δπ` is `2 - π₁ - π₀`, not `1 - π₁ - π₀`; (5.117) is
   right.
39. **(5.113) and (5.119) (p. 228).** In (5.113) `ψ` is `ψ₂`. In (5.119) the factor is `1 - π₁ -
   π₀`, not `1 - π₁ + π₀`, as in (5.116). Lean: `SymTasks.equation_5_111_5_113`,
   `SymTasks.equation_5_118_5_120`.
40. **(5.126) (p. 229).** The denominator is `2 Δπ² (Δπ² + 2 π₁ (1 - π₁))`. The cost in the
   intermediate regime of weak complements, which the book leaves out, is added. Lean:
   `SymTasks.equation_5_124_5_126`.
41. **Appendix 5.3 (p. 230).** In (5.129) `λ` is `λ²`, the multiplier of (5.58). The denominators in
   (5.131) and (5.132) are `(Δπ¹)²` and `(Δπ²)²`. In (5.134) the second term of the bracket is
   `-π₁²/Δπ²`, not `(1 - π₁²)/Δπ²`. Lean: `TwoTasks.proposition_5_7`.
42. **Notation of Sections 5.3.5 and 5.5.** The probabilities `π(e, I)` of the high output are the
   four numbers of `Tenancy`; the inequality `∂π/∂I > 0` is stated as a comparison of the two
   investment levels. The disutility `ψ₁` of Section 5.5 is the `ψ` of Chapter 4.
