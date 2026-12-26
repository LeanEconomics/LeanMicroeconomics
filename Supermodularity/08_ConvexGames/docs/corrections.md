# Corrections and departures: Convex games (Sections 5.1-5.3)

Page and item numbers refer to Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998).

1. **Section 5.1, p. 209, cost games.** The text assumes only `c(∅) = 0` for a cost function `c` and
   says that `(N, -c)` is a cooperative game. By the definition on p. 208 a cooperative game is
   superadditive, so `c` must also be subadditive (`claim_5_1_cost_game_cooperative`). Without this
   the claim is false: `c(S) = |S|²` with two players (`claim_5_1_cost_game_printed_false`). The
   relation of the core and of convexity with `c` does not need it (`claim_5_1_cost_game`).
2. **Section 5.2.1, p. 218, the game `f + ε g`.** The text calls it a cooperative game, but it need
   not be superadditive, not even under the assumptions of Theorem 5.2.5 with `g ≥ 0`
   (`claim_5_2_epsGame_not_cooperative`). The definition of the `g`-`ε`-core does not need this, and
   for `ε` within the bound of Theorem 5.2.5 the game is convex, so it is superadditive.
3. **Section 5.2.1, p. 218, "for `ε` no greater than that number".** This has to be read with
   `ε ≥ 0`, as in Theorem 5.2.5. For negative `ε` the condition `ε ≤ min {ε₁, ε₂}` does not imply
   that `f + ε g` is supermodular (`claim_5_2_negative_epsilon`).
4. **Theorem 5.2.4(b), p. 217, number of vectors.** The bound `n + 1` is correct as printed
   (`theorem_5_2_4_b`), but `n` vectors are enough when there is a player, because the core lies in
   a hyperplane (`theorem_5_2_4_b_sharp`). With no players one vector is needed.
5. **Theorem 5.2.5, pp. 218-219, minimum of an empty collection.** The bounds `ε₁` and `ε₂` are
   extended real numbers (`EReal`), with value `+∞` when no pair of players qualifies, as the book
   says before the theorem. Otherwise they are attained (`epsOne_attained`, `epsTwo_attained`).
6. **Shapley value, p. 210.** The axioms are stated for a rule on a class of games
   (`IsShapleyRule`): "not affected by permutations of the players" means that renaming the players
   renames the payoffs. Uniqueness is proved on the class of superadditive games with `f(∅) = 0`,
   which is the book's class, and also on the smaller class of convex games.
7. **Weaker hypotheses than in the book.** A convex game is defined by supermodularity and
   `f(∅) = 0`; superadditivity is a consequence. Theorem 5.2.3 needs neither superadditivity nor
   `f(∅) = 0`. Theorem 5.2.6 needs only `f(∅) = 0`. In Section 5.2.2 the parameter set may be a
   preordered set, Theorem 5.2.7(a) and (b) hold for arbitrary functions on the coalitions, and the
   monotonicity in Theorem 5.2.7(c) does not need convex games.
8. **Theorem 5.2.8(b), p. 223, proof.** The book compares the permutations of two sets of players.
   The Lean proof adds one player at a time and splits the weights of the coalitions
   (`shapleyWeight_split`, `shapleyOn_le_insert`).
9. **Polymatroids, pp. 210 and 215-217.** The book mentions results on polymatroids without precise
   statements. The greedy algorithm for a polymatroid is taken with a truncation: the players with
   negative coefficients receive `0` (`truncatedGreedy`). The converse of Dunstan and Welsh is
   stated for positive coefficients, where no truncation is needed, and with `g(∅) = 0`.
10. **Section 5.2.3, p. 228, the set `C(y, i)`.** The text defines `C(y, i)` as the players covered by
   `i`, and then says that `i'` is in `C(y, i)` if and only if `i'` is in `B(y, i)` and there is no
   `i''` in `B(y, i) \ {i}` with `i'` in `B(y, i'') \ {i''}`. For an extreme point `y` the player
   `i' = i` satisfies this condition, although no element covers itself. The condition has to start
   with `i'` in `B(y, i) \ {i}`; this is the definition of `tightCovers`, and it agrees with the
   covering relation (`claim_5_2_covers_iff`). The printed formula is refuted for one player in
   `claim_5_2_covers_printed_false`.
11. **Algorithm 5.2.1, p. 231, step (d) for `j = 1`.** Step (c) sets `k = j - 1 = 0` for `j = 1`, and
   step (d) then refers to `π(0)`, which does not exist, and continues with `k = -1`. In `algStep`
   step (d) is skipped for `j = 1`. This agrees with the number `n(n-1)/2` of iterations of step (d)
   in the proof of Theorem 5.2.11.
12. **Theorem 5.2.11, p. 232, number of iterations of step (b).** The proof says that there are at
   most `n` iterations of step (b). If `m` players are chosen, then step (b) is executed `m + 1`
   times, the last time to stop (`theorem_5_2_11_terminates`). For every extreme point these are
   `n + 1` iterations (`claim_5_2_step_b_count`, `claim_5_2_step_b_printed_false`). The numbers for
   the steps (c) and (d) are correct, and so is the theorem.
13. **Section 5.2.3, p. 234, number of adjacent extreme points.** The bound `n(n-1)/2` is correct
   (`claim_5_2_adjacent_le`), but for `n ≥ 3` it is not attained. The covering pairs of a partial
   order form a graph without triangles, so by Mantel's theorem there are at most `n²/4` adjacent
   extreme points, rounded down (`claim_5_2_adjacent_le_sharp`), and this number is attained for
   each `n` (`claim_5_2_adjacent_sharp_attained`).
14. **Section 5.2.3, p. 232, definition of adjacent extreme points.** "Two points of `P` that are not
   on the line segment" is read as: neither of the two points is on it. If it were enough that one
   of them is not on it, then no two extreme points of a polyhedron with a point outside of their
   line segment would be adjacent. In a convex set the definition says that the line segment is an
   extreme subset (`isAdjacent_iff_isExtreme`). The equivalence with the rank condition is proved
   for all polyhedra, not only for the core (`claim_5_2_adjacent_iff_rank`).
15. **Algorithm 5.2.1, choices.** The choice in step (b) is an arbitrary function of the list of the
   players chosen before (`IsAdmissibleChoice`), so Theorem 5.2.11 covers each run of the algorithm.
16. **Theorem 5.2.13, distance and diameter.** `pathDistance` and `pathDiameter` are an infimum and a
   supremum of natural numbers. For the core of a convex game the minimum and the maximum in the
   book exist (`theorem_5_2_13_d_attained`).
17. **Weaker hypotheses than in the book.** Theorem 5.2.9(d) needs only `f(∅) = 0`. The termination of
   Algorithm 5.2.1 needs only `f(∅) = 0`. The necessity in Theorem 5.2.10 holds for each vector of
   the core, extreme or not, and for each function `f` (`le_of_max_of_tightLE`).
18. **Proofs.** Theorem 5.2.9(a) is derived from part (d), Theorem 5.2.9(e) from the fact that the
   tight sets of a strictly supermodular game form a chain, and the adjacency of extreme points
   that differ as in Theorem 5.2.12 directly from the definition by line segments. In Theorem
   5.2.13(b) the two phases of the construction in the book are one induction on the number of
   pairs of players in the wrong order.
19. **Section 5.3.1, p. 239.** The book leaves `c(0) = 0` implicit. Without it `f(∅) = 0` fails and
   the pair `(N, f)` is not a game. `theorem_5_3_1_a` and `theorem_5_3_1_b` assume it;
   `monopolyGame_supermodular` does not.
20. **Section 5.3.1, p. 239, supportable cost functions.** `claim_5_3_greedy_prices` and
   `claim_5_3_supportable` assume continuity and `c(0) = 0`. Continuity is needed, as in Lemma 2.6.3
   (`lemma_2_6_3_continuity_needed` in project 02).
21. **Section 5.3.2, p. 240.** Printed: `f` is supermodular if and only if `q ≥ ∑ rᵢ`. With one agent
   `f` is always supermodular, so "only if" fails (`claim_5_3_surplus_convex_iff_printed_false`,
   `claim_5_3_surplus_one_agent`). It is true with two or more agents
   (`claim_5_3_surplus_convex_iff`).
22. **Section 5.3.2, p. 241.** The conditions that `rᵢ` and `q - ∑ rₖ` (over `k ≠ i`) increase with
   the parameter are sufficient for a complementary parameter, and with two or more agents they are
   also necessary (`claim_5_3_surplus_complementary`, `claim_5_3_surplus_complementary_iff`). With
   one agent only `q` has to increase (`claim_5_3_surplus_complementary_one_agent`).
23. **Section 5.3.3, pp. 241-242.** That `g` is submodular and `(N, -g)` is a convex game needs
   `cᵢ ≥ 0`, because `g(∅) = 0`; with two or more flights it is equivalent
   (`claim_5_3_landing_convex_iff`). The book assumes `cᵢ > 0` only later, for the Shapley value.
24. **Section 5.3.4, p. 244.** The book says that a network exists whose minimum cuts decide whether
   a payoff vector is in the core, and does not describe it there. `claim_5_3_trading_min_cut` gives
   one with finite capacities.
