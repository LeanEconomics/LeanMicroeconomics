# Corrections and departures: Choquet expected utility (Chapters 15 and 16)

Page and item numbers refer to Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008).

1. **Section 17.4, p. 223, both displayed identities.** The text writes `∑ pᵢ u(xᵢ)` as
   `∑ (p₁ + ... + pᵢ) [u(xᵢ) - u(xᵢ₊₁)]` "with the convention `xₙ₊₁ = 0`", and rewrites `V` in the
   same way. Both need `u(0) = 0`, which the book assumes on p. 221 but not here. In general the two
   sides of the first identity differ by `(∑ pᵢ) u(0)`. See `claim_17_4_expected_utility`,
   `claim_17_4_weights`, `claim_17_4_expected_utility_general` and the counterexample
   `claim_17_4_expected_utility_printed_false`.
2. **Chapter 15, p. 206, utilities attached to the states.** The text says that they are positive
   linear transformations of each other, with the ratios of the probabilities as coefficients. This
   holds for states of positive probability. AA1-AA5 allow states of probability zero, where the
   utility is constant. See `claim_15_state_utilities` and
   `claim_15_state_utilities_printed_false`.
3. **Chapter 15, p. 205, axiom AA5.** Printed with `f, g ∈ X`; acts (`f, g ∈ F`) are probably
   meant. Theorems 7 and 8 hold with either reading, outcomes being identified with constant acts:
   `theorem_7_outcomes`, `theorem_8_outcomes`.
4. **Uniqueness of `u` (pp. 205 and 215).** "Unique up to positive linear transformations" means
   `a u + b` with `a > 0`. `theorem_7_unique` and `theorem_8_unique` also state the converse: all
   these functions represent the preference.
5. **Theorem 7, p. 205.** `μ` is a probability vector on the finite set `S`, and the integral is a
   sum. `theorem_7_measure` states the existence part with a measure and an integral.
6. **Formula (23), p. 212.** The book states it for `f ≥ 0` and extends the integral by a shift.
   With `v(S) = 1` the formula itself is correct for every `f` (`equation_23`), and it agrees with
   the definition by a shift (`claim_16_2_negative`). `choquet` is defined for every `f` by the
   second form of (23), with single states as events.
7. **Proof of Theorem 8, pp. 215-216.** The book finds a probability vector on every cone of
   comonotonic vectors and then shows that they come from one capacity. The proof here constructs
   certainty equivalents and uses induction on the support of a function. The statement about the
   cones is a consequence: `claim_16_4_cone_representation`.
8. **Section 17.3, pp. 221-222.** That the two values are "not equal" and the strict inequality in
   the limit need `u($10) ≠ 0` and `u($10) > 0`. These are explicit hypotheses in
   `claim_17_3_representations` and `claim_17_3_discontinuity`.
9. **Section 17.4, p. 224, `V` as a Choquet integral.** `claim_17_4_choquet` assumes that `u` is
   non-decreasing, as on p. 222, so that `u(x₁) ≥ ... ≥ u(xₙ)`, and that `u(0) = 0`.
