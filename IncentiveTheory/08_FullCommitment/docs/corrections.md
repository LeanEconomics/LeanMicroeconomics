# Corrections and departures: Dynamics under full commitment (Chapter 8)

Page and item numbers refer to Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001,
not to the published edition, in which some points may already be corrected.

1. **Section 8.2, standing assumptions (p. 293).** The book allows `δ ≥ 0`. The theorems assume
   `δ > 0`: with `δ = 0` nothing is determined in period 2. Outputs are nonnegative, transfers are
   real, and mechanisms have arbitrary message sets.
2. **Remark 2 (p. 295).** The text says that with participation in every period the distribution of
   the rents is completely determined, `Δθ q̄` in each period for the efficient type. Only
   `U₁ + δU₂ = Δθ(1 + δ)q̄` is determined, with `U₁, U₂ ≥ 0`; the inefficient type gets zero in each
   period. Lean: `DynModel.claim_8_remark_2`, `DynModel.claim_8_remark_2_attained`,
   `DynModel.claim_8_remark_2_printed_false`.
3. **(8.7)-(8.8) (p. 298).** The text says that both constraints bind after every first report.
   After an efficient first report they need not bind: some of the rent can be paid in period 2.
   Lean: `DynModel.claim_8_period2_rents`.
4. **(8.11) (p. 299).** The reader is asked to check that (8.11) is not relevant. This holds for
   nonnegative correlation, and for an agent with the utility (8.6). For an agent who is risk
   neutral after deviations it can fail with negative correlation. Lean:
   `DynModel.claim_8_11_slack`, `DynModel.claim_8_11_iff`, `DynModel.claim_8_11_necessary`,
   `DynModel.claim_8_11_can_bind`.
5. **Proposition 8.2 (pp. 299-300).** The statement needs the condition given after it,
   `δν₂(θ̲)(q̄* - q̄₂(θ̄)) ≤ q̄₁`. The condition is sufficient, and necessary when the second draw
   of an efficient first type is random. Lean: `DynModel.proposition_8_2_attained`,
   `DynModel.proposition_8_2_condition`.
6. **(8.16) (p. 300).** The first term of period 2 is printed with `q̄₂(θ̲) = q̄*`; it must be the
   distorted output `q̄₂(θ̄)`, because (8.10) binds. Lean: `DynModel.equation_8_16`,
   `DynModel.equation_8_16_printed_false`.
7. **Display after Proposition 8.2 (p. 300).** The rent `U̲₁ = Δθ q̄₁ + δΔθ(q̄₂(θ̄) - q̄₂(θ̲))`
   lacks the factor `ν₂(θ̲)` in its second term, which the next line of the text has. Lean:
   `DynModel.rent1`, `DynModel.rent1_nonneg_iff`.
8. **p. 306, after (8.33).** The text deduces from `λ ≥ 0` that the promise after a high output is
   at most the one after a low output. The inequality is the opposite one, and strict. Lean:
   `claim_8_33_printed_false`, `claim_8_memory`.
9. **Section 8.4.2, hypotheses.** The agent is strictly risk averse, `0 ≤ π₀ < π₁ < 1`, and utility
   levels are interior where first-order conditions are used. For a utility function that takes
   every value there is no further hypothesis (`proposition_8_3_univ`). Program (P') is proved
   equivalent to (P), with all effort strategies as deviations.
10. **(8.37)-(8.42) and Proposition 8.4 (pp. 307-310).** The quadratic `h` is increasing, and an
   inverse utility, only for `u ≥ -1/r`. The formulas need all printed levels to be in this range,
   which is an explicit hypothesis. An instance is `proposition_8_4_instance`.
11. **Section 8.4.4 (p. 308).** The text shows with the quadratic example that the optimum with
   commitment violates (8.43). Lean proves it for every agent whose marginal cost `h'` is convex:
   `claim_8_reneging_violated`, `claim_8_reneging_binds`.
12. **Slack incentive constraint (p. 312).** The bound `u(t₂(q₁, q̄)) - u(t₂(q₁, q̲)) > ψ/(δΔπ)`
   should be `> ψ/Δπ`: the disutility of period 2 is discounted too. Lean: `claim_8_slack`,
   `claim_8_slack_printed_false`.
13. **Infinite horizon, definition of the problem (p. 313).** Contracts and strategies are functions
   of the whole history of outputs. A strategy counts as a deviation when its expected discounted
   utility converges absolutely, which is automatic for bounded levels; for the optimal quadratic
   contract it holds under every strategy. The principal's cost must converge absolutely under high
   effort. Lean: `LongRun.Implements`, `LongRun.Feasible`.
14. **(8.59)-(8.66) (pp. 314-315).** Existence and concavity of the value function are proved for a
   compact interval of utility levels, the boundedness that the theorem cited in footnote 12 needs.
   The first-order conditions need interior levels in the current and the next period.
   Differentiability of the value function is derived. Lean: `LongRun.exists_least`,
   `LongRun.claim_8_value_concave`, `LongRun.equation_8_59_8_66_general`.
15. **p. 315, after (8.65).** "`Ū(U) < U̲(U)`" is a misprint for `Ū(U) > U̲(U)`. Lean:
   `equation_8_66_8_68`, `LongRun.equation_8_59_8_66_general`.
16. **Range of the quadratic `h` (pp. 315-318).** The book uses `h(u) = u + ru²/2` where it is
   increasing and lets promises be any real numbers. The levels (8.71)-(8.72) leave the range
   `u ≥ -1/r` after enough low outputs (`claim_8_range_printed_false`). The explicit solution is
   therefore stated for `h` on all of ℝ, with the hypothesis `0 ≤ 1 + r(ψ + (1 - δ)U)`. Proposition
   8.5 is proved also on the true range (`proposition_8_5_utility`).
17. **(8.73) (p. 316).** The display omits the constant `δα`, and the coefficient of `U` must be
   `(1 - δ)(1 + rψ) + δβ`, so that `β = 1 + rψ` and not `1 + r`. Lean: `equation_8_73`,
   `equation_8_73_printed_false`, `equation_8_73_display_printed_false`.
18. **(8.74) (p. 316).** The coefficient of `U` is `(1 - δ)(1 + rψ)`, not `(1 - δ)(1 + r)`. Lean:
   `equation_8_74`.
19. **Uniform convergence (p. 316).** The value per period converges uniformly over bounded sets of
   promises, not over all promises. Lean: `proposition_8_5`, `claim_8_uniform_printed_false`.
20. **Proposition 8.5 (p. 316).** The book argues with the quadratic value function. Lean proves the
   result for every convex `h` that is differentiable and nondecreasing at `ψ` and has interior
   static second-best levels. The contract used pays each reward over many periods.
21. **Binomial probability (p. 318).** `C(i, n) π₁^i (1 - π₁)^(n - i)` should be
   `C(i, n) π₁^n (1 - π₁)^(i - n)`. Lean: `claim_8_binomial`, `claim_8_binomial_printed_false`.
22. **Limit of the transfers (p. 319).** The transfers do not converge in law: the variance of the
   promises grows without bound. Only the normalised promises converge. Lean: `claim_8_clt`,
   `claim_8_transfers_printed_false`.
23. **Appendix 8.1, period without effort (p. 320).** The appendix keeps the promise `U` after a
   period without effort. The equality of marginal costs gives the promise `U - ψ` and the level
   `(1 - δ)U + δψ`. Lean: `claim_8_no_effort_best`.
24. **(8.77) and the condition after it (p. 320).** With the continuation of the book the condition
   is `ΔπΔS > ψ + rψ²/2 + (1 - δ)rπ₁(1 - π₁)ψ²/(2Δπ²) + (1 - δ)rψU`. The printed one has the factor
   `(1 + δ)(1 - δ)²` in place of `1 - δ`, and is said not to depend on `U`. With the best
   continuation the threshold is `effortThreshold`. Lean: `equation_8_77`,
   `equation_8_77_printed_false`, `appendix_8_1`.
25. **Conclusion of Appendix 8.1 and footnote 11 (pp. 314, 320).** "As soon as inducing effort in a
   static relationship is optimal, it remains optimal at any period" is false, already at the start
   with `U = 0` (`appendix_8_1_printed_false`: `π₀ = 1/10`, `π₁ = 9/10`, `ψ = r = 1`, `δ = 1/2`,
   `ΔS = 2`). With quadratic `h` on ℝ, high effort after every history is never optimal when effort
   can be chosen, because promises are unbounded (`claim_8_effort_not_always`). The results of
   Section 8.4.6 are therefore about contracts that induce high effort in every period. When
   `ΔπΔS ≥ ψh'(ψ)`, Proposition 8.5 holds with a free choice of effort
   (`proposition_8_5_free_effort`).
26. **Footnote 3 and p. 291 (moral hazard with permanent or correlated outputs).** These remarks
   have no model in the book. In `footnote_8_3` the single output is repeated in all periods. In
   `claim_8_correlated_outputs` the agent plans the effort of period 2 at the start, and the first
   output is a signal in the sense of Section 4.7.1.
