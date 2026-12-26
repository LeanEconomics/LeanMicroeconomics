# Corrections and departures: Response times (Chapter 9)

Page and item numbers refer to Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025).

1. **Theorem 9.9, p. 129.** The theorem is stated for an arbitrary boundary `b : T → R₊`. It is
   false if the boundary jumps down. With `δ = σ = 1` and a boundary equal to a large constant
   `K` before time 1 and to 0 from then on, the agent stops at time 1 with positive probability
   while `|M|` is strictly between the two values; if the choice then follows the sign of the
   signal, the choice probability is not the printed one (`theorem_9_9_printed_false`).
   Definition 9.8 does not even say what is chosen at such a time, so every choice is possible
   (`theorem_9_9_undefined_choice`). The theorem is proved for a continuous boundary `b ≥ 0` with
   `b 0 > 0` (`theorem_9_9`).
2. **Definition 9.8, p. 128.** The boundary may never be reached. For `b t = 1 + t`, `δ = 0` and
   `σ = 1` this has positive probability, so no probability distribution `ρ` on `{ℓ, r} × [0, ∞)`
   is induced (`definition_9_8_no_distribution`). In Lean, `IsDDMPlus` requires that the boundary
   is reached almost surely; this holds for every bounded boundary (`isDDMPlus_exists`).
3. **Theorem 9.7, p. 127.** The formula `(b / δ) tanh (b δ / σ²)` for the mean time is `0 / 0` at
   `δ = 0`, which Definition 9.6 allows. The mean is then `b² / σ²`, the limit of the formula
   (`theorem_9_7`, `claim_9_4_mean_time_limit`).
4. **P. 127, comparison of the two functions.** "The psychometric function is flat where the
   chronometric function is steep and vice versa" is not true in general: for large `δ` the first
   tends to 1 and the second to 0, so both are flat there (`claim_9_4_large_drift`).
5. **Theorems 9.7 and 9.9, "for any `t`".** The time has no atoms, so the conditional choice
   probability `ρ_t` is determined only up to a null set of times. The Lean statements hold for
   almost every `t` with respect to the distribution of the time.
6. **Definitions 9.6 and 9.8.** The choice is required to be a random variable (measurable),
   without which the joint distribution of choice and time is not defined.
7. **P. 129, the chronometric function of the time-dependent model.** It is shown to be
   decreasing in `|δ|` in the weak sense, with the mean time in `[0, ∞]`, for continuous
   boundaries `b ≥ 0` with `b 0 > 0` (`claim_9_5_chronometric`). The mean may be infinite. For a
   constant boundary the monotonicity is strict (`claim_9_4_chronometric`).
8. **Proposition 9.10, p. 130.** The Lean theorem says that the first time at which `|μ t|`
   reaches the decreasing boundary `k` is optimal, among all stopping times combined with all
   choices known at the stopping time. The book writes "the" optimal time `τ*`; that every
   optimal time agrees with this one almost surely is OPEN here. What is missing is a proof that
   stopping is strictly worse than continuing before the boundary is reached, for an arbitrary
   stopping time, and strictly better than continuing afterwards. The boundary `k` is shown to be
   nonnegative; the book has a real function.
9. **Theorem 9.5 (p. 125).** The constants `k` and `b` need not be positive. If waiting is too
   expensive, the agent stops at once: for `η = σ = 1`, a symmetric prior and `γ = 1` no rule with
   `k > 0` or `b > 0` is optimal, `theorem_9_5_printed_false`. The theorem holds with `k ≥ 0` and
   `b ≥ 0`, and they are positive exactly when at even odds waiting has a positive value:
   `theorem_9_5`, `theorem_9_5_symmetric`. A sufficient condition is `γ < Φ(η/σ) - 1/2`,
   `theorem_9_5_small_cost`.
10. **Theorem 9.5 (p. 125), "the" optimal stopping time.** The solution is unique only up to
   probability zero, and only if the prior log odds are not exactly on the boundary, where the
   agent may be indifferent: `theorem_9_5_unique`. In general every solution stops no earlier than
   the threshold rule, and waits longer only while the log odds are on the boundary.
11. **Forced choice (p. 125).** The running sum has the standard deviation `√t σ`, so that the
   probability of choosing `ℓ` in the state `ℓ` is `1 - Φ((w - tη) / (√t σ))`:
   `claim_9_3_forced_choice`. The printed denominator is `√(2t) σ`:
   `claim_9_3_forced_choice_printed_false`.
12. **Footnote 6 (p. 123).** The set `Γ^t` in the condition is not defined. If it is read as the set
   `Σ^t` of histories after which the agent stops at time `t`, the condition is not sufficient:
   `footnote_6_printed_false`. It has to be the set of histories at which the agent has stopped at
   some time up to `t`: `footnote_6`. For a stopping time with finite values every sequence of
   messages must also stop at some time: `footnote_6_finite`.
13. **Stopping problem (9.1) (p. 124).** Stopping times are finite with probability one, not at every
   sample point, because the optimal rule never stops on some sequences of messages that have
   probability zero. The objective is an extended real number, equal to `-∞` if the expected cost
   is infinite. Ties between options are allowed and broken in any measurable way.
14. **Constant boundaries for other messages (p. 126).** For arbitrary i.i.d. messages the optimal
   rule has two constant thresholds for the belief, `a ≤ 1/2 ≤ b`: `claim_9_3_constant_boundary`.
   One threshold for `|L_t|`, as in (9.3), is proved for messages whose two laws are exchanged by a
   symmetry of the message space: `claim_9_3_symmetric_boundary`.
15. **Fast and slow choices in the Wald model (p. 121).** In discrete time the log odds can jump
   over the boundary, so that accuracy need not be the same at every time. Proved is a common lower
   bound for all times, on average over the two states: `claim_9_1_wald_accuracy`. Accuracy is
   constant in the continuous-time model of Theorem 9.7.
16. **Example 9.13 (p. 132).** The variance `T₀` of the starting point presupposes that the noise of
   the signal is `σ = 1`.
17. **Example 9.14 and Appendix A.9.1 (pp. 132 and 174).** The proof uses only independence across
   options, nondecreasing right-continuous paths and the Poisson law of each process at each time.
   Independent increments are not used. For the sum of the processes only its Poisson law at each
   time is proved, which is what the calculation needs.
18. **Footnote 17 (p. 132).** Accuracy is strictly decreasing for a boundary above one if not all
    options have the same utility; if all have the same utility it is constant. As conditional
    probabilities are unique only up to times of probability zero, the claim is about one version
    of them: `footnote_17`.
19. **Linear accumulators (p. 133).** The result that they have no predictive content is stated for
    one menu, positive response times and slopes that may be correlated:
    `claim_9_7_linear_vacuous`.
