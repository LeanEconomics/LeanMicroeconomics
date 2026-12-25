# Corrections and departures: Random utility (Chapters 1 and 2)

Page and item numbers refer to Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025).

1. **Utility differences (p. 6).** The text says that a comparison `u(x) - u(y) > u(z) - u(w)` can
   always be reversed by another utility for the same preference. This is false if
   `x ≽ z ≻ w ≽ y`: `claim_1_2_intensity_printed_false`. For `x ≻ y` and `z ≻ w` the reversal is
   possible iff `z ≻ x` or `y ≻ w`: `claim_1_2_intensity`.
2. **Proposition 1.10 (p. 14).** "Improper" has to mean "not necessarily proper"; this is what
   `proposition_1_10` proves. If it means "not proper", then (i) does not imply (ii): the rule that
   always chooses the same element of a pair has no representation with uniform tie-breaking and a
   random utility with ties, `proposition_1_10_printed_false`. Part (iii) can be obtained with a
   random utility that is not proper if `X` has two elements, `proposition_1_10_improper_gp`.
3. **Proof of Proposition 1.10 (p. 14), misprints.** The difference that has to be smaller than one
   is that of two values of the rescaled tie-breaker `W`, not of `U`, and the event in the last
   display is a subset of the product of the two state spaces. The Lean proof does not rescale: it
   ranks the alternatives in the lexicographic order of `(U, W)`.
4. **Example 1.15 (p. 17), S-shape.** For a strictly increasing `γ` the psychometric functions need
   not be S-shaped (convex, then concave): `example_1_15_s_shape_printed_false`, where `γ` has two
   jumps. They are S-shaped for `γ` affine, with inflection at `y`
   (`example_1_15_s_shape_linear`), and for `γ = log`, with inflection at `y e^{-2σ²}`
   (`example_1_15_s_shape_log`).
5. **Footnote 13 (p. 17), misprint.** The second utility is that of `y`, not of `x`.
6. **Definition 1.4 (p. 7).** `Δ(Z)` is defined for finite `Z` only, but used for an arbitrary `X`.
   Here a stochastic choice function gives nonnegative numbers with sum one on the menu and zero
   outside it; `scfEquiv` is the translation.
7. **Definitions 1.7 and 1.8 (pp. 11-12), departure.** `ℝ^X` has the product σ-algebra. It is the
   Borel σ-algebra if `X` is countable, and it contains all events `N(x, A)` for every `X`.
8. **Proof of Proposition 1.12 (p. 16), departure.** Uniform distributions on unit cubes inside the
   order cones replace the truncated normal distributions, so the shocks are also bounded.
9. **Section 1.8 (p. 18), added hypothesis.** The utilities are integrable; otherwise the social
   surplus is not defined.
10. **Criterion for convex hulls (p. 25).** It is stated for any set `Q`. The maximum exists for all
   `λ` only if `Q` is suitable, for example compact: `claim_2_3_hull_criterion`. For an open
   interval it fails, with a maximum and with a supremum:
   `claim_2_3_hull_criterion_printed_false`. The book
   uses it for a finite set, where it is true.
11. **Vectors of natural numbers (p. 25).** That `λ ∈ ℕⁿ` suffices is true for the vectors `p_≽`
   (`claim_2_3_natural_weights`), but not for every finite set `Q`:
   `claim_2_3_natural_not_general`.
12. **Theorem 2.12, arbitrary domain (p. 26), made precise.** For data on a family `D` of menus,
   random utility means that the data are the maximum probabilities of a random utility function for
   the menus in `D` (`HasRUOn`). This is the same as an extension to a random utility stochastic
   choice function on all menus, `theorem_2_12_domain`.
13. **Proof of Proposition 2.13 (p. 26), misprint.** "Theorem 2.3" is Proposition 2.3.
14. **Footnote 3 (p. 27), added hypothesis.** Non-uniqueness for full support needs at least four
   alternatives (`footnote_3_full_support`); for at most three the distribution is unique
   (`proposition_2_13`). The characterization of uniqueness is cited without a statement; the
   condition used here, that no two preferences in the support cross, is ours.
15. **Proposition 2.16 (p. 28).** False as printed. If `x` is chosen from `{x, y}` for sure, then
   shocks with mean zero require `v(x) ≥ v(y)`: `proposition_2_16_printed_false`. It is true if
   every alternative is chosen from `X` with positive probability: `proposition_2_16`. Positive
   probabilities on all pairs are not enough: `proposition_2_16_pairs_not_enough`. "Mean zero"
   includes that the shocks are integrable, and the new shocks may be defined on another probability
   space.
16. **Proposition 2.17 (p. 28).** False as printed, because Definition 1.11 requires a density: the
   common shock `η = -ε(x)` makes the shock of `x` zero, `proposition_2_17_printed_false`. True for
   random utility without the density (`proposition_2_17_random_utility`), and for additive random
   utility iff the new shocks are smooth (`proposition_2_17_iff`), in particular if `η` is
   independent of `ε` (`proposition_2_17`).
17. **"As correlated as we want" (p. 28).** Independent shocks with equal positive variances and an
   independent common shock give every correlation in `[0, 1)`: `claim_2_4_common_shock`.
18. **Propositions 2.3 and 2.7, departure.** The proofs use Falmagne's theorem instead of a direct
   construction. The explicit distribution of the book for three alternatives is
   `proposition_2_3_distribution`.
