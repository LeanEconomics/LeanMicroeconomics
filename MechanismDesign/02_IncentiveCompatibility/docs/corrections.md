# Corrections and departures: Incentive compatibility (Chapter 5)

Page and item numbers refer to Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015).

1. **Display (5.2), p. 97.** Printed identically to (5.1). It must be the constraint that the second
   type does not report the first one, `u(a¹, θ²) - u(a², θ²) ≤ t(θ¹) - t(θ²)`; only then do the two
   displays imply (5.3). Lean: `equation_5_1`, `equation_5_2`, `proposition_5_1`.
2. **Text before (5.16), p. 102.** The payment scheme is said to make the utility `u(q(θ), θ)`
   equal to `V(θ)`. The utility net of the transfer, `u(q(θ), θ) - t(θ)`, is meant, as (5.16)
   shows.
   Lean: `equation_5_16`.
3. **Problem (c), p. 112.** The problem asks to replace the "inf" in the definition of `V` in
   Proposition 5.2 by a "min" if the set of alternatives is finite. The definition (5.12) has a
   supremum, so a maximum is meant. The claim is false: with types in `[0, 1]`, utility `a θ` for
   `a = 0, 1` and the rule which gives `1` to all types except `0`, the supremum `V(1) = 1` with
   fixed type `0` is not attained (`problem_5_c_printed_false`,
   `problem_5_c_counterexample_value`). In the same example
   the infimum (5.26) of the proof of Proposition 5.6 is not attained
   (`problem_5_c_payment_infimum`). The supremum is a maximum if the set of types is finite
   (`problem_5_c_finite_types`), or if the set of alternatives is finite and for all alternatives
   `a, b` in the range of the rule the least value of `u(b, θ) - u(a, θ)` over the types with
   alternative `b` is attained (`problem_5_c_finite_alternatives`).
4. **Problem (d), p. 112.** The question "for which values" has the answer "for none": with
   `0 < θ_a < θ̄_a` and `0 < θ_b < θ̄_b` the type space is one-dimensional with respect to no
   order of the alternatives (`problem_5_d`).
   With degenerate intervals allowed it is one-dimensional exactly
   if it has a single member (`problem_5_d_iff`).
5. **Text after Definition 5.8, pp. 105-106.** The embedding of a one-dimensional type space in the
   real line by a utility difference needs two alternatives which `R` orders strictly. If `R` ranks
   all alternatives equally, a type space with at least two members is one-dimensional exactly if
   all types are indifferent between all alternatives, and no utility difference distinguishes the
   types. Lean: `claim_5_6_embedding`, `oneDimensional_of_no_strict_pair`. This is also the only
   case in which "or both" in Definition 5.8 can occur (`claim_5_6_or_both`).
6. **Proposition 5.6, p. 107.** Finiteness of the set of alternatives and boundedness of the type
   space are not needed (`proposition_5_6_general`). The proof assumes for simplicity that the
   alternatives in the range of the rule are strictly ordered; the formalised payment scheme works
   with one member of each indifference class (`IsLadder`, `proposition_5_6_transfer`). The infimum
   in (5.26) is finite without boundedness, because it is at least the value of the step to any type
   on the rung below (`ladderStep_wellDefined`).
7. **Proposition 5.3, p. 103 (departure).** Convexity of the type space is used only to have a
   convex function on the type space.
   For an arbitrary type space the result holds with a convex function
   on its convex hull (`proposition_5_3_convexHull`) and, for lotteries, with a finite convex
   function on the whole space (`proposition_5_3_lotteries_univ`).
   For unbounded rules the whole space is not
   possible (`proposition_5_3_univ_needs_bounded`).
8. **Section 5.2, p. 96 (added hypotheses).** The statements on random payments assume that the
   payments and the utilities are integrable, and for random alternatives that the utility is a
   measurable function of the alternative.
9. **Definition 5.5, p. 99 (departure).** A sequence of length `k + 1` is the initial part
   `s 0, …, s k` of a function on the natural numbers. The set of types may be empty in
   Proposition 5.2.
10. **Problem (e), p. 112 (departure).** Only the strict monotonicity of the value function of
    Section 2.3 on the nonnegative quantities is assumed, not its smoothness and concavity.
11. **Definition 5.10 and Proposition 5.7, pp. 108-109.** The definition of a rich type space asks
   that every utility function representing the order `R` is the utility of some type. It does not ask
   that every type represents `R`, and without this Proposition 5.7 is false, also with finitely many
   alternatives: `proposition_5_7_printed_false` adds the constant utility functions (rich for
   universal indifference) to the three types of Figure 5.1. With the utilities of the types equal to
   the functions that represent `R` (`IsRichDomain`) the proposition is proved: `proposition_5_7`.
12. **Proposition 5.7, p. 109, finiteness.** The book gives no proof and assumes that `A` is finite,
   and explains by this assumption why the result does not cover lotteries. The proof given here does
   not use finiteness. For lotteries the conclusion does fail (`claim_5_7_lotteries`: three outcomes,
   all Bernoulli utilities), but because expected utilities are only the linear functions of the
   lottery, so that the type space is not a rich domain (`claim_5_7_lotteries_not_richDomain`).
13. **Proposition 5.8, p. 109.** False as printed: a convex function can jump at the boundary of its
   domain. With types `[0, 1]` and an alternative worth one unit to type `1` and nothing to the other
   types, every price between zero and one implements the rule that gives this alternative to type `1`
   only (`proposition_5_8_printed_false`). The proposition holds if `u(a, θ)` is also continuous in
   `θ` (`proposition_5_8`), for any set of alternatives and any convex subset of a real topological
   vector space. Continuity along segments suffices (`proposition_5_8_segment`), and the printed
   statement is true for open type spaces (`proposition_5_8_isOpen`).
14. **Proposition 5.9, p. 110, hypotheses.** Completeness and transitivity of `R` and comparability of
   types other than the lowest one are not needed, and `proposition_5_9` does not assume them.
15. **Proof of Proposition 5.9, p. 111.** In (5.30) `t(θ, θ)` is a misprint for the transfer `t(θ)` of
   the lowest type. The proof says that the alternative chosen for the lowest type is either strictly
   better than the outside option in `R` or equal to it. It can also be a different alternative that
   `R` ranks equally; the step (5.31) then follows from the second part of Definition 5.6.
