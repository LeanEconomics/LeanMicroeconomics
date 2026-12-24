# Corrections and departures: Supermodular functions and their maximizers (Sections 2.6-2.7)

Page and item numbers refer to Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998).

1. **Section 2.6.1, p. 43, complementary activities.** The text says that activities are
   complements if the additional utility of an activity is increasing with the set of other
   available activities, as a restatement of increasing differences on `{0,1}^S`. For a finite set
   `S` the two are equivalent (`claim_2_6_marginal_iff`). For an infinite `S` increasing differences
   do not imply the statement on sets (`claim_2_6_marginal_infinite_false`), because increasing
   differences only compare sets that differ in finitely many activities.
2. **Example 2.6.2(f), p. 46, last sentence.** `min {αᵢ : i ∈ S}` is not defined at the empty set.
   With the value `c` there, the function is supermodular if `αᵢ ≤ c` for all `i`
   (`example_2_6_2_f_sets`), and with at least two indices this is also necessary
   (`example_2_6_2_f_sets_iff`). The convention `+∞` for the empty minimum agrees with this.
3. **Section 2.6.1, p. 47, text before Theorem 2.6.3.** The pairs in the theorem are described as
   the pairs of distinct increasable covers. This is right when the covers are taken in
   `X ∩ ×ᵢ {x'ᵢ, x''ᵢ}` (`claim_2_6_four_points_iff_covers`), as in the book's proof. With the
   increasable covers of `X` itself the condition is too weak to imply supermodularity
   (`claim_2_6_covers_in_set_false`). Theorem 2.6.3 itself is correct as printed.
4. **Theorem 2.6.4, p. 48, and multiplicative separability, p. 65.** At least one factor is needed
   (`n ≥ 1`): with no factors the empty sum is `0` and the empty product is `1`, while every
   function is a valuation. The hypothesis is `[Nonempty ι]`.
5. **Lemma 2.6.4, p. 56.** In "for all `zᵢ'` in `Zᵢ'` for `i'` in `{1, …, n} \ {i}`" the `n` is a
   misprint for `k`. The Lean statement uses the index set of the functions `fᵢ`.
6. **Twice differentiable functions, pp. 42, 53, 54.** The Lean statements ask only for the
   derivatives that occur in them. On `ℝⁿ` the function and its derivative are differentiable. On
   `x ≥ 0` the partial derivatives are derivatives of the function on all of `ℝⁿ`, so they exist
   also at the boundary; for a cost function that is continuous for `x ≥ 0` the criterion for weak
   cost complementarity also holds with derivatives at `x > 0` only
   (`claim_2_6_weakCostComplementarity_deriv_interior`).
7. **Example 2.6.11, pp. 65-66.** The prices form a convex set of positive numbers with an interior
   point, which the book leaves implicit. "Log-supermodular in `(p, t)`" needs `t` in a lattice, not
   only in a partially ordered set.
8. **Weaker hypotheses than in the book.** Theorem 2.6.1 and Theorem 2.6.5 hold on every subset, not
   only on sublattices, with the definitions of this project. Theorem 2.6.6 holds for every subset
   of `ℝⁿ × T` and every partially ordered `T`. Lemma 2.6.2(a) allows `aᵢ ≥ 0`, and part (b) every
   set `X`. The claims on subadditivity and economies of scope (p. 54) need `c 0 ≥ 0` only. The
   claim on pp. 59-60 for a product of `n` chains also holds for infinitely many chains
   (`claim_2_6_singleCrossing_partition`).
9. **Different proofs.** Theorem 2.6.3 is proved directly, without Theorem 2.2.3(c). Lemma 2.6.3
   adds one product at a time, by induction, with the prices of the book. In Example 2.6.7 the
   rational number is chosen between the values at `(z, 0)` and `(z, 1)`, without the infimum and
   supremum of the book.
10. **Conventions.** Domains are subsets of a type, and the product sets of the book are
    sets `Set.univ.pi S`. In the Cobb-Douglas function `0 ^ 0 = 1`. Corollary 2.6.2 is stated for a
    probability measure on `W` and functions that are integrable for each `x`.
11. **Corollary 2.7.2, p. 71.** The set `I` of optimized products need not be nonempty or different
   from the set of all products; `corollary_2_7_2` and `example_2_7_1` take any `I` and any set of
   products, finite or not.
12. **Example 2.7.2, p. 72.** The conclusion about `h(p - ε uⁱ) - h(p)` is stated for `0 < ε ≤ pᵢ`.
   The bound `ε ≤ pᵢ` is not needed (`example_2_7_2`), because the net value is assumed finite at
   every price vector in `ℝⁿ`.
13. **Theorems 2.7.8 and 2.7.9, pp. 73-74.** Compactness of `X` is used only in part. The extension
   exists whenever inequality (2.7.5) holds for some `γ ≥ 0`, for example when the function is
   Lipschitz on `X` (`theorem_2_7_8_of_penalty`, `theorem_2_7_8_lipschitz`), and a nonempty closed
   sublattice of `ℝⁿ` is already a set of maximizers of a supermodular function
   (`theorem_2_7_9_closed`).
14. **Departure: finite suprema.** "Finite on the projection" in Theorem 2.7.6 is the hypothesis that
   the objective is bounded above on each section; sections at points of the projection are
   nonempty. In Corollary 2.7.3 "finite for each `p`" is stated as `X` nonempty and
   `f(x) - p · x` bounded above on `X` for each `p`. The versions ending in `_isLUB` take any
   function whose values are the least upper bounds.
15. **Departure: domains.** The domain in Theorems 2.7.1, 2.7.2 and 2.7.5 and Corollary 2.7.1(a) is a
   sublattice `S` of a lattice, which may be empty in the three theorems; the case of a whole
   lattice is `S = Set.univ`. In Corollary 2.7.1(b) the index set of `ℝⁿ` may be infinite.
16. **Departure: continuously differentiable.** In Theorem 2.7.8 this is Mathlib's `ContDiffOn ℝ 1`
   on the compact convex set, which may have an empty interior.
17. **The analogue for concave functions, p. 73.** The text gives no hypotheses for the extension
   result for continuously differentiable concave functions. `claim_2_7_concave_extension` assumes a
   function that is concave and continuously differentiable on a nonempty compact convex set.
