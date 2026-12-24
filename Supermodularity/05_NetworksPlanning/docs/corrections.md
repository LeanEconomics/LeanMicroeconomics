# Corrections and departures: Transportation, lot sizes, production planning and minimum cuts (Sections 3.4-3.7)

Page and item numbers refer to Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998).

1. **Theorem 3.4.1(a), p. 128.** The optimal cost is said to be supermodular in `(-S, D)` for
   `S ≥ 0`, `D ≥ 0` and `∑ D ≤ ∑ S`. This set of parameters is not a lattice when there is a factory
   and a customer: `(S, D) = (1, 1)` and `(2, 2)` at one factory and one customer are feasible, and
   their join, `S = 1` and `D = 2`, is not (`theorem_3_4_1_a_printed_false`). Corrected: the
   inequality holds whenever the join is feasible (`theorem_3_4_1_a`), `g` is supermodular on every
   sublattice of feasible parameters (`theorem_3_4_1_a_sublattice`), and the inequality holds for
   all parameters when infeasible problems have cost `⊤` (`theorem_3_4_1_a_ereal`). The proof in the
   book gives the last version, for the supremum of the dual objective.
2. **Theorem 3.4.1(a), p. 128, sets of factories and customers.** The feasible pairs of sets are not
   a lattice either (`theorem_3_4_1_a_sets_printed_false`). The corrected statements are
   `theorem_3_4_1_a_sets`, `theorem_3_4_1_a_sets_sublattice` and `theorem_3_4_1_a_sets_ereal`.
3. **Theorem 3.4.1(b) and (c), p. 128, sets of factories and customers.** The sets `Z(I, K)` lie in
   spaces of different dimensions, so that they cannot be compared as printed. Here a factory that
   is not open has price `⊤` and a customer who is not in the market has price `⊥` (`extendDual`);
   then the sets are increasing in the induced set order (`theorem_3_4_1_b_sets`), and so are their
   least elements (`theorem_3_4_1_c_sets`). In terms of real prices this is
   `theorem_3_4_1_b_sets_real` and `theorem_3_4_1_c_sets_real`. In the other reading, a missing
   factory or customer has capacity or demand `0` (`theorem_3_4_1_b_sets_zero`).
4. **Theorem 3.4.1(c), p. 128.** `Y(D, S)` is a misprint for `Y(S, D)`.
5. **p. 126.** Adding a customer is said to be the same as raising its demand from `0`. This needs
   nonnegative costs of shipping to that customer, which the book does not assume: more than the
   demand may be shipped, so with cost `-1` a customer with demand `0` lowers the optimal cost
   (`claim_3_4_zero_demand_printed_false`, `claim_3_4_zero_capacity`). The proof of Theorem 3.4.1
   for sets relies on this remark; the results for sets are proved here directly, for costs of any
   sign.
6. **Dual variables as marginal costs, p. 127.** The optimal cost need not be differentiable. The
   statements are that each optimal dual solution is a subgradient (`claim_3_4_dual_subgradient`)
   and that a derivative, where it exists in the interior, equals the dual variable up to sign
   (`claim_3_4_dual_marginal_capacity`, `claim_3_4_dual_marginal_demand`).
7. **Two-stage transshipment problem, pp. 129-130.** The equivalence with a transportation problem
   needs at least one warehouse (`claim_3_4_transshipment_equivalence`).
8. **Examples 3.4.1-3.4.3, pp. 130-131.** The costs that the book takes to be arbitrarily large only
   have to be at least `1`.
9. **Corollary 3.7.1(b), p. 146.** Printed: if only the edge from the node `x'` to the sink can have
   positive capacity among the edges that leave `x'`, then the collection of minimum cuts increases
   as `x'` is deleted from the network. This is false, because `x'` can be in the minimum cuts of
   the original network, and it is in no cut of the reduced network
   (`corollary_3_7_1_b_printed_false`, a network with three nodes). True, and proved in the book:
   the collection increases if `x'` is removed from each minimum cut of the original network
   (`corollary_3_7_1_b`), or if `x'` is added to each minimum cut of the reduced network
   (`corollary_3_7_1_b_added`). Part (a) is correct as printed.
10. **Proof of Theorem 3.5.2(b) and (e), pp. 136-137.** Printed: the problem minimizes a concave
   function over a nonempty compact convex set, and so some optimal production vector is an extreme
   point. This does not follow for concave functions that are not continuous on the boundary:
   `claim_3_5_compact_convex_not_enough` is a concave function on the unit disc without a minimum.
   The theorem is correct, because the set of feasible production vectors has finitely many extreme
   points and is their convex hull (`extremePlans_finite`, `feasiblePlans_eq_convexHull`).
11. **Production vectors, Section 3.5.2.** A production vector of the `k` period problem is a
   function on the natural numbers that is zero outside the periods `1, ..., k`. The cost functions
   are concave on `[0, ∞)`.
12. **Corollary 3.5.1(d), p. 138.** "The same as in any optimal production vector for the `i' - 1`
   period problem" is read as: for each optimal vector of the shorter problem there is an optimal
   vector of the longer problem that agrees with it in the periods `1, ..., i' - 1`
   (`corollary_3_5_1_d`). One vector cannot agree with several different ones.
13. **Theorems 3.6.1 and 3.6.2, pp. 140-141.** The continuity of the convex cost functions is not
   assumed, because a convex function on the whole real line is continuous. The theorems also state
   that optimal plans exist.
14. **Convexity of the optimal cost, p. 142.** `claim_3_6_convex` keeps the assumption of Theorem
   3.6.1 that the constraint sets are closed, so that the minimum exists.
15. **Capacities at the source and the sink, pp. 144-145.** The edge from the source to the sink is a
   component of both `c(s)` and `c(t)`. As in the formula on p. 145 its capacity is taken from
   `c(s)` (`paramCapacity`). Lemma 3.7.2 and Theorems 3.7.1 and 3.7.2 hold without the assumption
   that the two parameter vectors are nonnegative. The statements on the maximum flow value keep it.
16. **Corollary 3.7.1(a), p. 146.** It is not necessary to assume that the deleted node differs from
   the source and the sink.
17. **Theorem 3.7.7, p. 150.** The assumption that the set has at least two elements is not needed.
18. **Projects and facilities, p. 150.** The equivalence with the maximum closure problem uses only
   that the values of the projects are nonnegative. The costs of the facilities can have any sign.
