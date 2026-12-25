# Corrections and departures: Games, bargaining and matching (Chapter 10 and Section 12.2)

Page and item numbers refer to Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016).

1. **Page 144, lattice of game forms.** The game forms are nonempty products, and the book says that
   they form a lattice under inclusion with the intersection as meet. Two disjoint game forms have
   no common lower bound (`claim_10_1_lattice_printed_false`). The intersection is a game form when
   it is nonempty (`claim_10_1_meet`); joins always exist (`claim_10_1_join`).
2. **Page 144, definition of a line.** "For all `j ≠ i`, `S_i` is a singleton" should read `S_j`
   (`claim_10_1_isLine_iff`).
3. **Page 146, proof of Theorem 10.5.** The strict revealed relation is defined from any game form
   `S`. The order pair is then not acyclic in general, although N-congruence holds: player 1 is
   indifferent and player 2 wants to match on a `2 × 2` form
   (`theorem_10_5_printed_pair_not_acyclic`). With the strict relation restricted to lines of player
   `i` the pair is acyclic (`nCongruent_acyclic`), the rest of the proof uses only lines, and the
   theorem is true as stated (`theorem_10_5`).
4. **Theorem 10.4, page 146.** The book omits the proof. The theorem is true, and `c` is even team
   rationalizable (`theorem_10_4_team`). It fails for three players, even with two strategies each
   (`theorem_10_4_three_players_false`), and without `|c(S)| = 1`
   (`theorem_10_4_single_valued_needed`).
5. **Theorem 10.6, page 147.** The book omits the proof. The theorem is true as stated
   (`theorem_10_6`). Like Theorem 10.4 it is derived from a result on grids
   (`grid_exists_preference`): preferences on the rows and columns that satisfy two conditions
   on `2 × 2` squares extend to one preference relation on the grid.
6. **Theorem 10.7, page 148.** Type spaces must be nonempty: if one agent has no types, another
   agent with a type has no beliefs (`theorem_10_7_empty_types`). The proof here gives the
   environment explicitly instead of using Lemma 1.12, and shows that a common prior and identical
   utilities are possible (`theorem_10_7_common_prior`). The set of outcomes may be infinite.
7. **Page 148, uniqueness.** Strong rationalization does not make truth-telling the unique
   equilibrium of the direct revelation game. For the exclusive "or" of two binary types, every
   strongly rationalizing environment has a second equilibrium in which both agents misreport
   (`claim_10_2_not_unique`).
8. **Generality.** Theorem 10.1 needs finitely many players only, Theorems 10.2, 10.4, 10.5 and 10.6
   hold for infinite strategy sets, and Theorem 10.5 needs no finiteness at all. Theorem 10.3 for
   general budgets needs at least one agent (`theorem_10_3_general`). Preferences are complete and
   transitive on the whole set of strategy profiles, as in the book, and `c(S)` is nonempty.
9. **Theorem 10.8, p. 151.** The theorem repeats only "strictly increasing concave `g`". Smoothness
   of `g`, assumed on p. 150, is needed: for `g(z) = min(2z, z + 1)` the divisions `(1, 1)` and
   `(4, 1)` are `g`-rationalizable but not comonotonic. Lean: `theorem_10_8`,
   `theorem_10_8_smoothness_needed`.
10. **Assumptions of Section 10.3, p. 150.** "Smooth" utilities are read as continuous on `[0, ∞)`
   and continuously differentiable on `(0, ∞)`, which is what the book's construction gives; `g` is
   continuously differentiable on `(0, ∞)`, and may equal `-∞` only at `0`. The utilities in the
   definition of maxmin rationalizability are only strictly increasing and strictly concave with
   value `0` at `0`, as printed. Lean: `IsBargainingUtility`, `IsBargainingTransform`,
   `SmoothTransform`, `MaxminRationalizable`.
11. **Proof of Theorem 10.8, p. 151.** "It follows from the first-order conditions" leaves out shares
   equal to `0`: that all shares of a positive amount are positive uses the Inada conditions when
   `g(0)` is finite, and the value `-∞` otherwise. In the maxmin case the utilities need not be
   differentiable, and equality of the utilities is used instead. Lean: `shares_pos`, `foc_eq`,
   `claim_10_3_maxmin_equal`. The domain of `ϕ` is printed as `[0, ∞)` and should be the set of
   nonnegative vectors; and step VI (p. 153) asks only that the integrals from `0` to the smallest
   observation are finite, but they must also be equal across agents, as step I requires. Lean:
   `theorem_10_8_common_utilities`, `exists_common_utilities`.
12. **Preferences in Section 10.4, p. 154.** The linear orders of the book are complete, hence
   reflexive. The comparisons in the definition of a blocking pair have to be strict; otherwise
   every matched pair would block. Lean: `BlockingPair`.
13. **Minimal cycles, p. 154.** The definition asks that for *any* two vertices of the cycle both
   paths along the cycle are minimal. Two consecutive vertices are joined by an edge, so the longer
   path between them is never minimal, and only the walks `⟨a, b, a⟩` satisfy the definition (none
   at all if a path and its reversal are not distinct). With it Theorem 10.9 is false in both
   readings. Repaired: at least four vertices, and minimal paths between vertices that are not
   consecutive; equivalently, the cycle has no chord. Cycles that differ by a rotation or a reversal
   are not distinct. Lean: `claim_10_4_printed_minimal_cycle`, `MinimalCycle`,
   `minimalCycle_iff_chordless`, `sameCycle_iff_range`, `theorem_10_9`,
   `theorem_10_9_printed_false`, `theorem_10_9_printed_false_unoriented`.
14. **Theorem 10.9, p. 155.** The book omits the proof. The proof here assigns every nonzero entry to
   its row or its column, no row or column being used twice, and uses Hall's theorem. Lean:
   `stableRationalizable_iff_orientation`, `theorem_10_9`.
15. **Discussion of the example, p. 155.** "If women of type 3 were to prefer type 1 men" should read
   "women of type 2". Lean: `claim_10_4_example_step`.
16. **p. 156, "any path leaving a cycle must point away from the cycle".** False for a path that
   starts at an arbitrary vertex of the cycle: an edge to a third entry of a row that contains two
   entries of the cycle can point into the cycle. True for a suitable starting vertex on the same
   line. Lean: `claim_10_4_leaving_printed_false`, `claim_10_4_leaving_edge`.
17. **p. 157, matchings with transfers.** The book does not define the notions. Here a matching is
   rationalizable with transfers if it is the *unique* maximizer of the total surplus for some
   surplus matrix; without uniqueness zero surplus rationalizes everything. It is optimal for the
   men if for every type of men it is at least as good, in the sense of first-order stochastic
   dominance, as every stable matching with the same numbers of agents. All notions are equivalent
   to the absence of minimal cycles. Lean: `claim_10_5_transfers`.
18. **Proposition 12.2, p. 182.** False as printed, for two reasons. The condition `z < z'` for
    `U_i(z) - U_i(z') > 0` must be `z > z'`. And the numbers `M_i` must be indexed by the
    observation, not only by the amount: at a kink of the utility two observations with the same
    amount may need different supergradients. Counterexample: divisions `(1, 1)`, `(1, 1)`,
    `(2, 2)` with disagreement points `(0, 0)`, `(0, 1/2)`, `(0, 0)`. Lean: `proposition_12_2`,
    `proposition_12_2_printed_false`, `proposition_12_2_printed_false_values`.
19. **"Monotonic", p. 182.** Must mean strictly increasing: constant utilities rationalize every
    dataset. Lean: `claim_12_2_weakly_monotonic_trivial`,
    `claim_12_2_weakly_monotonic_printed_false`.
20. **Proof of Proposition 12.2, pp. 182-183.** The product of positive numbers is strictly
    quasiconcave, not "strictly convex". The set of utility gains is convex if the amounts sum to at
    most `M` and the utilities are continuous, but not with "sum equal to `M`" as printed. The proof
    here compares slopes of chords and needs neither. Lean: `claim_12_2_product_not_convex`,
    `claim_12_2_product_strictQuasiconcave`, `claim_12_2_gains_not_convex`,
    `claim_12_2_gains_convex`, `claim_12_2_first_order`.
21. **Construction in the proof of Proposition 12.2, p. 183.** The system does not force the numbers
    `M_i(x_i^k)` to be positive when observation `k` gives every agent the largest amount in the
    data; the utilities defined by the printed formula may then fail to be increasing. The solution
    has to be replaced by one with positive numbers first. At a disagreement outcome `0` a concave
    utility may have no supergradient; the finitely many inequalities can be satisfied all the same.
    Lean: `claim_12_2_marginal_can_be_negative`, `BargainingSystem.exists_pos`,
    `exists_finite_supergradient`.
