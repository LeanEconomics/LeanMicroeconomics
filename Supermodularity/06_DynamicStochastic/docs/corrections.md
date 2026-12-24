# Corrections and departures: Dynamic and stochastic decision problems (Sections 3.8-3.10)

Page and item numbers refer to Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998).

1. **Theorem 3.9.1, p. 160.** The equivalence is printed for each closed convex cone of functions of
   the parameter. The direction from probabilities of increasing sets to expectations of increasing
   functions is false: for one distribution and the cone of nonnegative functions, all probabilities
   are in the cone and the expectation of `h = -1` is not (`theorem_3_9_1_printed_false`). The proof
   says that the case of nonpositive `h` is similar to that of nonnegative `h`, and it is not. The
   printed statement holds for nonnegative `h` (`theorem_3_9_1_nonneg`), and for all `h` if the cone
   contains the constant function `-1` (`theorem_3_9_1`). This condition is the weakest possible
   (`theorem_3_9_1_exact`). The cones of Corollary 3.9.1 contain all constant functions, so the
   corollary is correct as printed.
2. **Section 3.9.1, pp. 159-163, conventions.** Distribution functions on `ℝⁿ` are replaced by
   probability measures, on any measurable space with a preorder where the proof allows it.
   Increasing sets are assumed to be Borel sets, as on p. 159, and expectations are taken of
   measurable functions that are integrable for each distribution. In Corollary 3.9.1(b) the set of
   parameters is a sublattice and in (c) a convex set, as printed.
3. **Example 3.9.1(a), p. 162.** The Weibull families are stochastically decreasing and convex for
   each `α` for which such a family exists; `α > 0` is needed only for existence
   (`example_3_9_1_a`, `weibull_exists`).
4. **Lemma 3.9.4 and Theorem 3.9.2, pp. 164-165.** The proofs apply Corollary 3.9.1 to `f_{i+1}`,
   which is defined, and shown to be increasing, on the set `T_{i+1}` of states only and not on
   `ℝᵐ` as the corollary requires. The step is valid when the distributions of the next state are
   concentrated on the Borel set `T_{i+1}`: `corollary_3_9_1_a_support`,
   `corollary_3_9_1_b_support`. The proof extends increasing Borel subsets of `T_{i+1}` to
   increasing Borel subsets of the whole space (`exists_measurable_upperSet_extension`).
5. **Subsection 3.9.2, pp. 163-164, measurability.** The book assumes on p. 159 that all functions
   are measurable when needed. Here this is the hypothesis `MeasurableValues` on the value
   functions, and `claim_3_9_measurable_values` derives it from measurable data when all decisions
   are in one countable set. The maximum over decision rules is over rules with measurable expected
   values (`IsAdmissible`).
6. **p. 166.** "`f(t)` is increasing and supermodular on `S`" should read "on `T`"
   (`claim_3_9_limit_increasing`, `claim_3_9_limit_supermodular`).
7. **p. 166, infinite horizon.** The sets of feasible decisions may depend on the state here, which
   the book excludes. The result quoted from Blackwell is proved for measurable data and decisions
   in a countable set (`claim_3_9_blackwell`); the book has one finite set of decisions.
8. **p. 166, random environment.** The transition is written as a distribution of the next
   environment, which depends on the present environment only, followed by a conditional
   distribution of the second component given both environments (`EnvironmentModel`). No order on
   the environments is used.
9. **Example 3.9.4, p. 168.** The state is the level of sales `min(u, w)` of the last period, and
   `F_{x,t}` is the distribution of demand `w`. The next state therefore has the distribution of
   `min(u, w)`, which the book does not mention. Its families are stochastically increasing and
   supermodular because those of demand are (`salesLaw_family`), and the conclusion holds.
   Nonnegative demand is assumed.
10. **Example 3.9.5, pp. 168-169.** The book says that an alternative form of Theorem 3.9.2 applies.
   The argument is given here: the gain in `g_i` from a better state is increasing in the decision
   (`maintenance_difference`), and Theorem 2.8.1 in the form of Lemma 2.8.1 applies
   (`example_3_9_5`). For `m > 1` neither the distributions nor the returns need be supermodular
   (`example_3_9_5_not_supermodular`).
11. **Theorem 3.8.1, p. 154, setting.** A random lower bound is a function of the previous decision
   and of a random element, and the hypothesis `z_i(x) ≤ x` is for each value of the random
   element. Each `X_i` is nonempty, which the book includes in the statement that `X_i` is
   increasing in `i`. The theorem is proved for each sequence of realizations
   (`theorem_3_8_1_finite`, `theorem_3_8_1_compact`), in expectation (`theorem_3_8_1_expected`) and
   for the dynamic program (`theorem_3_8_1_recursion`). The last assumes that the value functions
   are integrable, as the book does on p. 152.
12. **p. 155, dynamic definition of myopic decisions.** The book says that Theorem 3.8.1 still
   holds. More is true: under its hypotheses each sequence that is myopic in the dynamic sense is
   myopic in the first sense and optimal (`claim_3_8_dynamic_optimal`).
13. **Theorem 3.8.2, p. 157.** The return `r_i(x)` is defined only for `x ∈ N_i`, so that
   "increasing and concave in `i`" refers to the periods in which `x` is available. The assumption
   of p. 156 that the requirements of available activities are available is not needed for the
   theorem; it is used for the formulation as a maximum closure problem in the network with
   the nodes `N_i` (`claim_3_8_maximum_closure`).
14. **Theorems 3.10.2 and 3.10.3, pp. 172-173.** "A single product (so `m = 1`)" should read
   "(so `n = 1`)": `n` is the number of products and `m` the number of periods (p. 170). The
   theorems are proved for a single product and any number of periods. The same slip occurs before
   Lemma 3.10.1 on p. 173, and on p. 172 the vector `c_{t,i}` of unit costs is in `ℝⁿ`, not `ℝᵐ`.
15. **Critical levels, p. 173.** The text says that critical levels exist under the conditions of
   Theorem 3.10.3. They are exactly the minimizers over all real levels `z` of
   `c_{t,i} z + L_i(z, t) + γ ∫ f_{i+1}(z - w, t) dF_{t,i}(w)` (`claim_3_10_critical_level_iff`),
   so this minimum has to be attained. The attained minima over `z ≥ x` in (3.10.1) are not
   enough: with one period, unit production cost one and no holding or penalty cost there is no
   critical level (`claim_3_10_critical_level_may_not_exist`). With the minimum over all `z`
   attained for each `t`, the claims of the text hold, including the increasing selection
   (`claim_3_10_critical_levels_increasing`).
16. **Section 3.10, p. 169, conventions.** The book assumes measurability and integrability "when
   needed". In Theorem 3.10.1 the function `f(x, t, w)` is assumed measurable in `w` and integrable
   with respect to `F_t` for the same `t`. The integral of a difference at `t''` with respect to
   `F_{t'}`, which the proof uses, then exists (`preserving_integrable`). In Corollary 3.10.1
   measurability follows from concavity.
17. **Subsection 3.10.2, p. 171, attained minima.** The theorems on the inventory problem assume
   only that the expected future costs exist and that the costs to be minimized are bounded below
   (`WellPosed`), which follows from attained minima (`wellPosed_of_attained`). Sets of minimizers
   that may be empty are compared in the induced set order. Both assumptions of the book are
   derived from conditions on the data in `growth_wellPosed` and `growth_minimaAttained`, and for
   the costs of Lemma 3.10.1 in `claim_3_10_conditions_single` and `claim_3_10_conditions_convex`.
18. **Equation (3.10.2), p. 172.** The equation contains the mean demand, so finite means are a
   hypothesis in Theorems 3.10.3 and 3.10.4, for the periods before the last one. In
   Lemma 3.10.1 demand has a finite mean too.
19. **Subsection 3.10.2, generality.** The discount factor `γ` is any nonnegative number (the book
   has `1/2 ≤ γ ≤ 1`), parameters are in a subset of any chain, and convexity of the production
   cost is needed for nonnegative production only. The upper bounds on production of the remark on
   p. 170 do not depend on the parameter `t`.
