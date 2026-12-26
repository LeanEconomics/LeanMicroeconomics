# Corrections and departures: Lotteries and bets (Chapters 9 and 10)

Page and item numbers refer to Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008).

1. **P. 115, footnote 65.** Printed: one direction of the equivalence in V3 is sufficient. This is
   right for the implication from the ranking of the mixtures to the ranking of `P` and `Q`
   (`footnote_65_backward_suffices`). It is false for the other implication: the ranking that only
   asks whether an outcome is certain satisfies V1, V2 and "`P ≽ Q` implies
   `αP + (1-α)R ≽ αQ + (1-α)R`", but not V3 (`footnote_65_forward_printed_false`).
2. **P. 120, the two sets of weights.** Printed: the sets `{α : αx* + (1-α)x_* ≻ x}` and
   `{α : x ≻ αx* + (1-α)x_*}` are non-empty. The first is empty for `x = x*` and the second for
   `x = x_*` (`claim_9_3_1_sets_nonempty_printed_false`). Both are non-empty when `x` is strictly
   between the anchors (`claim_9_3_1_sets_nonempty`); at the anchors the weight is 1 or 0. The
   conclusion, a unique `α_x` for every `x`, is right (`claim_9_3_1_calibration`).
3. **P. 123, the displayed neighbourhood.** Printed: the union over `R` of
   `{αP + (1-α)R : α ∈ [0, ε_R)}`. At `α = 0` this contains `R`, so the set contains every lottery
   (`claim_9_3_3_neighbourhood_printed_false`). The weight `α` belongs on `R`. Also with this change
   such a union need not be an open set (`claim_9_3_3_star_not_open`): a set is open when it
   contains a star of this kind around each of its points (`LotteryOpen`, `RayOpen`). With this
   reading V2 is exactly continuity of the preference, given V1 and V3
   (`claim_9_3_3_continuity_iff`).
4. **P. 123, continuity of the vector operations.** Printed: the topology renders vector operations
   continuous. Addition is not jointly continuous, already in the plane
   (`claim_9_3_3_addition_printed_false`), and the even mixture of two lotteries on three outcomes
   is not jointly continuous (`claim_9_3_3_mixing_printed_false`). Each operation is continuous in
   one variable at a time (`claim_9_3_3_affine_continuous`,
   `claim_9_3_3_mixing_separately_continuous`). So a separation theorem for topological vector
   spaces cannot be used. `claim_9_3_3_separation` replaces it: in any real vector space, a convex
   set that is open along rays can be separated from a disjoint convex set.
5. **P. 123, "`A` is closed and `B` is open".** This is true relative to the set of all differences
   of two lotteries (`claim_9_3_3_A_closed`, `claim_9_3_3_B_open`), not in the space of all
   functions on `X`, where a non-empty `B` is never open (`claim_9_3_3_B_not_open_in_space`): its
   elements have sum zero. In `theorem_3_separation` both sets are therefore first extended to cones
   in the whole space (`ConeExt`).
6. **P. 133, misprint.** The indifference sign between `(1, 0, ..., 0)` and `(β, ..., β)` is
   missing. The statement proved is `claim_10_4_elicit_probability`.
7. **Lotteries.** They are elements of the type `SimpleLottery X` of the Kreps project
   `05_ChoiceUnderUncertainty`, which `lotteryEquiv` identifies with the book's set `L`, with the
   same mixtures (`claim_9_2_mixing`) and expected utilities (`expectedUtility_eq_finsum`).
8. **Theorem 3, one proof by reference.** `theorem_3` is derived from the Kreps versions of the
   theorem. `theorem_3_algebraic` and `theorem_3_separation` are separate proofs of sufficiency for
   an arbitrary `X`, along the lines sketched in the book.
9. **Geometric proof.** It is carried out for three strictly ranked outcomes, as in the book. The
   difficulty "near the boundaries" is avoided by moving every lottery to the side of the triangle
   that joins the best and the worst outcome (`claim_9_3_2_slide`). For larger sets of outcomes the
   parallel translation (`claim_9_3_2_parallel`), the replacement of outcomes
   (`claim_9_3_1_replacement`) and the patching of finite sets (`claim_9_3_patching`) hold as
   stated; the complete proof for them is the algebraic one.
10. **Theorem 4 for infinitely many states (p. 128).** The book only says that the extension is
    straightforward. Here bets are the bounded functions on the states, D2 refers to uniform
    convergence, and the probability is finitely additive (`claim_10_2_infinite_states`).
11. **P. 120, notation.** `P₁` stands for two different lotteries: the first element of the sequence
    of replacements (`Replaced`), which is indifferent to `P`, and the conditional lottery on
    `x₂, ..., xₙ`, which in general is not (`claim_9_3_1_split`).
