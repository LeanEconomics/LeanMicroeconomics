# Corrections and departures: Increasing optimal solutions and complementarity (Sections 2.1, 2.8 and 2.9)

Page and item numbers refer to Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998).

1. **Section 2.8.1, domains.** The book takes the decision variables in a lattice `X` and the
   parameters in an ordered set `T`. The Lean statements have a set `X` that contains the feasible
   sets and a set `D` of parameters, inside a lattice and an ordered set. The book's statements are
   the case of whole types (`theorem_2_8_1_univ`); a sublattice of `ℝⁿ` is covered too.
2. **Section 2.8.1, empty sets.** The book orders only nonempty sets. `InducedLE` holds trivially
   for an empty set, so nonemptiness of the feasible sets is a hypothesis only where a maximizer is
   asserted to exist, as in `theorem_2_8_3_a_finite`. `problems_increasing_solvable_iff` shows that
   restricting to parameters with an optimal solution does not change the meaning.
3. **Theorem 2.8.3(a), p. 77.** The compact case is stated for lattices whose topology has closed
   rays `[a, ∞)` and `(-∞, a]`, of which `ℝⁿ` is an example.
4. **Theorem 2.8.5, p. 79.** The book does not say what differentiability and partial derivatives
   mean at a boundary point of `X`. `theorem_2_8_5` takes `f` differentiable at each point of `X` as
   a function on `ℝⁿ`; `theorem_2_8_5_within` needs only some derivative within `X`. That `X` is a
   sublattice is not needed.
5. **Second derivatives, p. 77.** The convex product set on which `f` is twice differentiable is a
   product of convex sets of real numbers. Only the partial derivatives that occur are assumed to
   exist. The book uses the letter `S` both for this set and for the set with sections `S_t`.
6. **Corollary 2.8.1, p. 81.** The conditions `1 ≤ |I| ≤ n - 1` and that `X` is nonempty are not
   needed, nor is a finite number of products.
7. **Corollary 2.8.3, p. 82.** That `0` is in `X` is needed only for the second statement, to have
   feasible vectors for every set of available products.
8. **Theorem 2.8.8, p. 84.** The statement speaks of "any two distinct `t` in `T`", but `T` is not
   defined. The proof uses vectors in `ℝⁿ`, and `theorem_2_8_8` is stated for `T = ℝⁿ`.
9. **Theorem 2.8.12, p. 88.** The hypothesis is printed with the set of parameters `t` for which
   `f(x, t)` has a maximizer on `S_t`; the perturbation `w(x)` is missing there. Read this way the
   theorem is false, because the set can be empty: `theorem_2_8_12_printed_false` has `X = ℕ`,
   `T = {0, 1}`, `f(x, 0) = x / (x + 1)` and `f(x, 1) = f(x, 0) / 2`. With the parameters for which
   `f(x, t) + w(x)` has a maximizer the theorem holds: `theorem_2_8_12`.
10. **Theorem 2.8.9 and Corollaries 2.8.4 and 2.8.5, pp. 85-86.** The induced set order of the book
   is an order on nonempty sets. The nonemptiness of the sets `S_t` is an explicit hypothesis of
   `theorem_2_8_9`, `corollary_2_8_4` and `corollary_2_8_5`. Compact sets can be replaced by closed
   sets in Theorem 2.8.9 (`theorem_2_8_9_closed`).
11. **Theorem 2.8.13, p. 90.** The hypothesis is about every partially ordered set `T`. The chain
   with two elements is enough (`theorem_2_8_13`); `theorem_2_8_13_univ` has the printed hypothesis,
   for `T` in the lowest universe.
12. **Section 2.9, (A) implies (B), p. 93.** Increasing differences imply supermodularity if the
   feasible set is a product of sets of numbers (`claim_2_9_A_iff_B`), but not on every sublattice:
   `claim_2_9_A_not_imp_B`. The other equivalences hold on every sublattice.
13. **Section 2.9, properties (C), (E) and (F), p. 93.** Price monotonicity on the whole feasible set
   only does not imply supermodularity, and the same holds for (E) with fixed levels and for (F) if
   the perturbations are linear: `claim_2_9_whole_set_not_enough`. `PropertyC` and `PropertyF` are
   therefore stated for all sublattices of the feasible set, and `PropertyE` includes monotonicity
   in the feasible set. With all separable perturbations and bounded differences the whole feasible
   set is enough: `claim_2_9_E_fixed_levels`, `claim_2_9_F_whole_set`.
14. **Section 2.9, (H) implies (G), p. 93.** In property (H) the consumption levels of some products
   "or" the feasible set are the parameter. Monotonicity in the levels alone does not imply (G):
   `claim_2_9_IJ_not_imp_G`. `PropertyH` contains both parts.
15. **Section 2.9, (H) implies (I), p. 93.** Corollary 2.8.4 needs compact feasible sets and an upper
   semicontinuous objective function. These are hypotheses of `claim_2_9_H_imp_I`.
