# Corrections and departures: Supermodular games (Chapter 4)

Page and item numbers refer to Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998).

1. **Section 4.1, p. 177.** The remark that `S = ×ᵢ Sᵢ` if and only if `S(x) = S` for each `x` in `S`
   needs a finite set of players (`claim_4_1_product_iff`). It fails for infinitely many players: let
   `S` be the set of sequences in `{0, 1}` with finitely many ones
   (`claim_4_1_product_infinite_false`).
2. **Definition of a supermodular game, p. 178.** The payoff functions are defined on `S`, but the
   conditions concern `fᵢ` on `Sᵢ × S₋ᵢ`, which can be larger than `S`. In `Game` the payoff functions
   are defined for all joint strategies, and `Game.IsSupermodular` has the printed conditions. It is
   not enough to impose the two conditions only where the joint strategies are feasible: in
   `claim_4_1_restricted_conditions_false` (`m₁ = m₂ = 2`, `S` with four elements) the game then has
   two equilibrium points, and neither a greatest nor a least one. A condition that uses feasible
   points only and is enough for all results is
   `fᵢ(p) + fᵢ(q) ≤ fᵢ(p ⊓ q) + fᵢ(p ⊔ q)` for `p` and `q` in `S` with `p₋ᵢ ≤ q₋ᵢ`
   (`Game.IsCrossSupermodular`, with `lemma_4_2_2_b_feasible`, `theorem_4_2_1_feasible` and others).
   If each strategy space is a chain, then the restricted conditions are enough
   (`claim_4_1_feasible_chains`).
3. **Theorem 4.2.2, p. 183.** The theorem is false as printed when `S^t` depends on `t`, for two
   reasons. First, the payoffs have increasing differences in `(yᵢ, x₋ᵢ)` within each game only.
   `theorem_4_2_2_printed_false` has two players, `T = {0, 1}`, `S^t = {0, 1} × {t}`,
   `f₁(x) = x₁(1 - 2x₂)` and `f₂ = 0`; the equilibrium points are `(1, 0)` and `(0, 1)`. Second, the
   payoffs are supermodular in `yᵢ` on `Sᵢ^t` only and not on the union of these sets.
   `theorem_4_2_2_printed_false_one_player` has one player, `S^t = {0, 1} × {t}` in `ℝ²` and
   `f(a, s) = a + s - 2as`. The corrected `theorem_4_2_2` has supermodularity in `yᵢ` on `⋃ₜ Sᵢ^t`
   and increasing differences in `yᵢ` and the pair `(x₋ᵢ, t)`; `theorem_4_2_2_union` has the printed
   conditions on the unions of the sets `Sᵢ^t` and `S₋ᵢ^t`. The printed hypotheses are enough if `S`
   does not depend on `t` (`theorem_4_2_2_common`).
4. **Theorem 4.2.2, proof, p. 183.** The proof applies Theorem 2.5.2, which has one domain for all
   parameters, but the domain `S^t` of `Y(x, t)` varies with `t`. `fixedPoint_family` extends
   Theorem 2.5.2 to domains that increase in the induced set order.
5. **Theorem 4.2.3, p. 184.** The theorem is true as printed. Its proof cites Theorem 4.2.2, whose
   printed form is false; the argument is correct because all games have the same payoff functions,
   which satisfy the condition of item 2 on all of `S`. The set `N'` may be empty.
6. **Strategy spaces.** The results are stated for lattices with a topology for which the order is
   closed. The book's case `ℝ^{mᵢ}` is stated in `lemma_4_2_2`, `theorem_4_2_1_euclidean`,
   `theorem_4_2_2_euclidean` and `theorem_4_2_3_euclidean`; the numbers `mᵢ` need not be finite. For
   finite `S` no topology is needed (`lemma_4_2_2_finite`, `theorem_4_2_1_finite`).
7. **Quasisupermodular games, p. 184.** For an arbitrary set of players the best joint response
   correspondence is the product of the best response correspondences, as on p. 177. For Lemma 4.2.2
   that product is studied without the assumption `S = ×ᵢ Sᵢ`, except where values in `S` are
   claimed. The correction of Theorem 4.2.2 applies to the ordinal version too
   (`theorem_4_2_2_quasi`).
8. **Compactness of the set of equilibrium points, p. 182.** Lower semicontinuity of a
   correspondence is defined with sequences, as on p. 188 (`IsLscCorrOn`).
9. **Section 4.3.1, p. 188.** With `q` an upper bound on the number of elements of the chains in
   each `Sᵢ`, `q ^ n` is called an upper bound on the number of feasible joint strategies. This is
   false: for `Sᵢ = {0, 1}²` the chains have at most `3` elements, but `S` has `4 ^ n` elements
   (`claim_4_3_1_strategies_bound_printed_false`). It is true if `q` bounds the number of elements
   of each `Sᵢ` (`claim_4_3_1_strategies_bound`), for example if each `Sᵢ` is a chain.
10. **Section 4.3.2, p. 191.** It is said that a joint strategy generated in step (b) of
   Algorithm 4.3.2 is an equilibrium point if and only if it is the same as the previous joint
   strategy. "Only if" fails when the equilibrium point is generated for the first time: with one
   player, `S = {0, 1}` and `f(x) = x` the sequence is `0, 1, 1, ...`
   (`claim_4_3_3_stopping_printed_false`). The correct statement compares with the next joint
   strategy: `x^k` is an equilibrium point if and only if `x^{k+1} = x^k`
   (`claim_4_3_3_stopping_rule`).
11. **Section 4.3.2, p. 191, misprints.** In the text before Theorem 4.3.3, "Part (a) of
   Theorem 4.3.2" and "Part (b) of Theorem 4.3.2" are parts of Theorem 4.3.3, and "step (b) of
   Algorithm 4.3.1" in the sentence on part (b) is step (b) of Algorithm 4.3.2.
12. **Adding one element to `Sᵢ`, pp. 188 and 193.** The increase of the bounds by `n - 1` or `0`,
   and by `0` or `1`, is for the bounds with `qᵢ` (`q`) equal to the largest number of elements of
   a chain in `Sᵢ` (`S`), `IsChainNumber`. With `qᵢ` equal to the number of elements of `Sᵢ`, as
   the sentence on p. 188 introduces `qᵢ`, the first bound always increases by `n - 1`.
13. **Any optimal solutions, p. 195.** If the algorithms may choose any optimal solutions for which
   the sequence increases, then convergence to an equilibrium point, the stopping rule and the
   iteration bounds remain true (`claim_4_3_1_any_optimal`, `claim_4_3_3_any_optimal`), also for
   games that are not supermodular. Parts (c) of Theorems 4.3.1 and 4.3.3 and the word "least" in
   Theorems 4.3.2 and 4.3.4 are lost: in the game of Example 4.2.2 the sequences can leave the
   equilibrium point `(0, 0, 0)` and end at `(1, 1, 1)` (`claim_4_3_1_any_optimal_not_least`,
   `claim_4_3_3_any_optimal_not_least`).
14. **Hypotheses of Theorems 4.3.1 and 4.3.3.** Part (b) of Theorem 4.3.1 holds in every game for
   which the algorithm does not stop. In parts (d) the bounds on the number of elements of the
   chains are enough, and finiteness of `S` is not assumed separately. For finite `S` no topology
   is needed, and the equilibrium point that is reached is the least one (`theorem_4_3_1_finite`,
   `theorem_4_3_3_finite`).
15. **Players in Algorithm 4.3.1.** The players are `Fin n` with `n ≥ 1`; player `i + 1` of the book
   has index `i`. "At most `m` iterations of step (b)" means that `x^{k,i}` is an equilibrium point
   for some `k` and `1 ≤ i ≤ n` with `k n + i ≤ m`.
16. **Infinitely many players, p. 195.** With infinitely many players the best joint responses in
   Algorithm 4.3.2 are the product of the sets of best responses (`Game.simultaneousProduct`). For
   finitely many players and `S = ×ᵢ Sᵢ` this is the same algorithm
   (`claim_4_3_simultaneous_product`).
17. **Section 4.4.1, p. 196, supermodularity.** The demand functions are assumed to be increasing in
   the other prices with increasing differences, without a domain. If this is assumed on the set `S`
   of feasible price vectors only, the conclusion is false: `claim_4_4_1_feasible_only_false` has
   three firms, a finite sublattice `S` and no greatest equilibrium point.
   `claim_4_4_1_supermodular` has the conditions on `×ᵢ Sᵢ`.
18. **Section 4.4.1, existence.** The book states no semicontinuity for the demand. For the existence
   of the extreme equilibrium points `claim_4_4_1_equilibria` and `claim_4_4_1_entry` assume that
   `Dᵢ` is upper semicontinuous in the own price.
19. **Section 4.4.1, p. 197, entry.** The book adds for each firm a price at which it has no demand.
   With demands that are increasing in the other prices with increasing differences at all prices,
   such a price makes the demand for product `i` independent of the other prices
   (`claim_4_4_1_entry_no_interaction`). Two repairs: a firm that is not in the market has its
   greatest price, with no condition on its demand (`claim_4_4_1_entry`); or the conditions on the
   demand hold only at prices with positive demand, and the game is quasisupermodular
   (`claim_4_4_1_entry_no_demand`).
20. **Section 4.4.1, p. 197, unit costs as a parameter.** The set `S` does not depend on `t`, so the
   parameters are the vectors `t` with `S ⊆ ×ᵢ (tᵢ, ∞)` (`claim_4_4_1_log_parametric`).
21. **Theorem 4.2.2 in Section 4.4.** The printed Theorem 4.2.2 is false in general, but in all
   applications of Section 4.4 the set of feasible joint strategies does not depend on the
   parameter, and then its hypotheses are enough (`theorem_4_2_2_common`).
22. **Theorem 4.2.3 in Section 4.4.** The book says that the theorem "can be used to give conditions"
   for the equilibrium points to increase as players enter. The condition used is that a player who
   is not present has its least strategy (`Game.EntryMonotone`), together with nonempty compact
   strategy sets and upper semicontinuous payoffs.
23. **Section 4.4.2, p. 198.** Added: the demand is nonnegative, and the conditions on
   `cᵢ(z, xᵢ, τ)` are for `z ≥ 0`. The costs `cᵢ` and `κᵢ` may depend on all components of `xᵢ`.
24. **Section 4.4.4, p. 200, algorithms.** Convergence of Algorithms 4.3.1 and 4.3.2 to the least
   equilibrium point needs payoffs that are continuous in the joint strategy (Theorems 4.3.2 and
   4.3.4); this subsection has upper semicontinuity in the own strategy only, which is not enough by
   Examples 4.3.3 and 4.3.6.
25. **Section 4.4.5, p. 201.** The model of Milgrom and Roberts needs `α ≥ 0`, which is not stated
   (`claim_4_4_5_negative_alpha`).
26. **Section 4.4.8, p. 204.** For supermodularity only the capacities between nodes of `M` have to
    be nonnegative (`networkCut_supermodular`); for the selection game only the costs `b`
    (`claim_4_4_8_selection_supermodular`). The case of Lemma 3.7.1 that is needed is proved here,
    so there is no dependency on project 05.
