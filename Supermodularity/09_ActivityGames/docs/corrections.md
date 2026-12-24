# Corrections and departures: Activity optimization games (Sections 5.4-5.6)

Page and item numbers refer to Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998).

1. **Section 5.4, p. 245, an activity optimization game as a cooperative game.** The book calls
   each activity optimization game a cooperative game, and defines cooperative games on p. 208 by
   `f(∅) = 0` and superadditivity. Without complementarity superadditivity can fail, also in a
   playable game: `claim_5_4_superadditive_printed_false` (two players, no activities, return
   `-|S|²`). With complementarity it holds: `claim_5_4_superadditive`.
2. **Section 5.4, p. 245, the assumptions.** `IsActivityGame` states the assumption
   `sup {g(x, ∅) : x ∈ X(∅)} = 0` as `g(x, ∅) ≤ 0` on `X(∅)`, next to `g(0, ∅) = 0`; the two
   forms are equivalent by `claim_5_4_empty_iff`. Boundedness of the return is stated for each
   coalition, which is the same as one common bound by `claim_5_4_bounded_iff`, and it is
   automatic in playable games by `IsPlayable.bddAbove`.
3. **Section 5.4, pp. 246 and 248, misprints.** In the paragraph on the greedy algorithm (p. 246)
   the maximizers are taken over `S(π, j)`, for `X(S(π, j))`. In the definition of a supermodular
   parameter (p. 248) `X` stands for `x`. In Theorem 5.4.5 the parameter set must be a lattice,
   as in that definition.
4. **Section 5.5, conditions on returns at level zero.** For a supermodular parameter the book
   assumes that `r_i^t(0)`, or `b_i^t(0)` in Section 5.5.5, does not depend on `t`. It is enough
   that `r_i^t(0)` is submodular, and `b_i^t(0)` supermodular, in `t`: `claim_5_5_2_supermodular`,
   `claim_5_5_3_supermodular`, `claim_5_5_5_supermodular`. This is needed for the remark on p. 252
   on a parameter with separate components, where `r_i^t(0)` may depend on `t_i`:
   `claim_5_5_2_separate_components`.
5. **Sections 5.5.1 and 5.5.5, redundant conditions.** In the general welfare game
   `r_i(x_0, 0) = 0`, so the conditions on `r_i^t(0, 0)` hold for every family of such games. In
   the waste disposal game the same applies to `b_i^t(0) = 0`. The theorems on the consequences
   leave these conditions out.
6. **Section 5.5.4, p. 255, the vector of returns as the parameter.** The book takes the vector
   `r` of all returns as a complementary and supermodular parameter. The definitions require an
   activity selection game for each value of the parameter, so the public activities alone may not
   earn a profit. The set of these vectors need not be a lattice:
   `claim_5_5_4_returns_not_lattice`. The conclusions hold on each sublattice of this set by
   `claim_5_5_4_parameter_statics` and `claim_5_5_4_supermodular_charFn`. The monotonicity of
   optimal selections, of the greedy payoffs and of the Shapley value, and supermodularity of the
   characteristic function hold for all vectors of returns: `claim_5_5_4_returns`.
7. **Section 5.5.4, p. 254, one minimum cut problem for each coalition.** Lemma 3.7.5 concerns the
   problem with all activities. For a coalition `S` the unavailable activities are given a return
   `-K` with `K` larger than the sum of the positive returns: `claim_5_5_4_min_cut`. Leaving them
   out of the network would drop the costs `b_{j,k}` of selecting an available `j` without an
   unavailable `k`, which the coalition has to pay.
8. **Section 5.5.4, pp. 254-255, costs `b_{j,j}`.** The book has costs for distinct activities
   only. Here `b` is a nonnegative function of all pairs; `b j j` does not affect any profit or
   cut.
9. **Section 5.5.4, p. 256, misprint.** In the last display of the proof of Theorem 5.5.1 the last
   sum is over `S'`, not over `S`.
10. **Section 5.5.5, p. 258, the parameter in the purification costs.** The conditions that
   `c_i^t(z)` is decreasing in `t` for each `z` and has increasing differences in `(t, z)` are
   consistent, see `wasteInstance_statics`. If the cost `c_i^t(0)` for clean water does not depend
   on `t`, they hold only if `c_i^t(z)` does not depend on `t` for any `z`:
   `claim_5_5_5_parameter_constant`.
11. **Section 5.5.1, p. 250, the cost of private goods.** `claim_5_5_1_complementarity` assumes
   cost complementarity. The condition in the form of the book, concavity in each component and
   submodularity, implies it by `claim_5_5_1_cost_condition`. Economies of scope in the public
   goods (`claim_5_5_1_scope`) use submodularity of their cost for all `z ≥ 0`, and not only on
   `L_0`.
12. **Section 5.6.1, p. 259, the paths `P_i`.** The book does not say whether a path may visit a node
   twice. Here it may not, so `P_i` is finite and the minimum exists. Nothing is lost: by
   `claim_5_6_design_problem` the minimum over all multicommodity flows, with cycles allowed, is the
   same number.
13. **Section 5.6.2, pp. 261-262, the sets of strategies.** The book assumes finite sets `X_i`. The
   theorems on the max-min game assume only that the sets are nonempty and the returns are bounded
   (`IsZeroSumGame`), so that they apply also to the sets `[0, 1]` and to the mixed strategies of
   the last paragraph. For finite sets the bound is automatic (`isZeroSumGame_of_finite`), and
   only for them is it stated that minimum and maximum are attained (`claim_5_6_maxmin_attained`).
14. **Section 5.6.2, p. 262, mixed strategies.** The remark that Example 5.6.2 does not change with
   mixed strategies has two readings: each player randomizes alone, or players I and II use
   distributions on the joint strategies of their members. Both are proved
   (`claim_5_6_example_mixed`, `claim_5_6_example_jointMixed`), for the finite sets of the example.
