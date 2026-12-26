# Corrections and departures: Social choice and political science (Chapter 11)

Page and item numbers refer to Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016).

1. **McGarvey's Theorem, p. 159.** Printed for an arbitrary set `X` of alternatives; the proof writes
   `X = {x₁, ..., x_m}`. The theorem is false on every infinite `X`, because the group is finite:
   `mcgarvey_infinite_false`. It holds exactly for finite `X`: `mcgarvey_theorem`,
   `mcgarvey_iff_finite`. The size of the group in the proof, two agents for each pair `x ≻₀ y`, is
   right (`mcgarvey_theorem_size`); it is zero for complete indifference, where the book takes two
   opposed agents (`claim_11_1_opposed`).
2. **Theorem 11.2, p. 160.** Again `X` has to be finite, which is not said. On every infinite `X` some
   complete quasitransitive relation is not unanimity rationalizable:
   `theorem_11_2_infinite_false`, `theorem_11_2_iff_finite`. For finite `X`: `theorem_11_2`.
3. **Theorem 11.2, proof, p. 160.** The size `2 |{(x, y) : x, y are unranked}|` is right when the pairs
   `(x, x)` are counted as unranked by `≻₀` (`theorem_11_2_size`). The proof goes on with `x ≠ y`. If
   only such pairs are counted and `≻₀` ranks all distinct alternatives, the group is empty and does
   not rationalize `≽₀` (`claim_11_2_size_distinct_false`); if some two distinct alternatives are
   unranked, the smaller count works too (`theorem_11_2_size_distinct`).
4. **Theorem 11.2, proof, p. 160.** Of the transitive closure of `≻₀ ∪ = ∪ {(x, y)}` the book says that
   it is clearly antisymmetric and that transitivity remains to be shown. It is the other way round:
   `claim_11_2_closure`.
5. **Theorem 11.4, p. 161.** False as printed. As `∼₀` is reflexive, a cycle with `x_{i+2} = x_i`
   counts as triangulated, and the condition becomes too weak. On six alternatives let `l_i ≻₀ r_j`
   for `i ≠ j` in `{1, 2, 3}` and let all other pairs be ties. This relation is quasitransitive, every
   odd `∼₀` cycle is triangulated in the printed sense, and at least three agents are needed:
   `theorem_11_4_printed_false`. The necessity proved in the book is right
   (`theorem_11_4_necessity`). The corrected theorem, `theorem_11_4`, takes cycles whose consecutive
   members are distinct and asks for a chord `x_i ∼₀ x_{i+2}` with `x_i ≠ x_{i+2}`. Cycles that turn
   back must be kept (`crownRel_cycle_instance`), and it is enough to look at cycles that use no
   ordered pair of neighbours twice (`theorem_11_4_simple`). The set `X` may be infinite. The book
   omits the proof of sufficiency; it is given in the module `TransitiveOrientation`.
6. **Unanimity rule, p. 159.** The group has to be nonempty for `f_u` to take values in the complete
   relations: `claim_11_1_unanimity_complete`, `claim_11_1_unanimity_needs_agent`. The majority rule
   allows an empty group (`claim_11_1_majority_complete`).
7. **Theorem 11.5, p. 162.** Correct as printed, with `X` finite as assumed at the start of the section.
   Transitivity of `≽₀` is needed (`theorem_11_5_needs_transitive`); completeness is not. The word
   disjoint may be dropped (`theorem_11_5_all_sequences`).
8. **Chapter references, p. 173.** "Theorem 11.1" is McGarvey's Theorem, which carries no number;
   11.1 is the number of a remark.
9. **Theorem 11.13, second half, p. 172.** Printed: if `d < k`, then for all election sequences some
   consistent voting record is not Euclidean rationalizable. This is false when an election is
   repeated: with `d = 1`, `k = 2` and the same election twice, both consistent records are
   rationalizable (`theorem_11_13_printed_false`). It is true when the `k` elections are different
   (`theorem_11_13_refutation`). For different elections, no consistent record refutes the model iff
   the vectors `xᵢ - zᵢ` are linearly independent (`theorem_11_13_criterion`).
10. **Definition of consistency, p. 172.** "Either `(x, z) ∈ V` or `(z, x) ∈ V`" has to be exclusive.
   With the inclusive reading a record may contain both votes, no utility rationalizes it, and the
   first half of Theorem 11.13 fails for all `k ≥ 1` (`theorem_11_13_inclusive_false`). In the same
   definition `{x, z} ∈ Eᵢ` should read `{x, z} = Eᵢ`.
11. **Proof of Theorem 11.6, p. 165.** The ideal point must be built from `+uᵢ`, not from `-uᵢ`: with
   the printed one every ranking is reversed (`claim_11_2_simplex_ideal_point_reversed`,
   `claim_11_2_simplex_ideal_point_printed_false`). The corrected construction is
   `claim_11_2_simplex_ideal_point`. The theorem is true as stated.
12. **Theorem 11.6, p. 165.** "Preference relation" means weak order. For strict preferences the
   bound is sufficient but not necessary: three alternatives and two agents can always be placed on
   a line (`claim_11_2_strict_profiles`).
13. **Theorem 11.7, p. 168.** The cases `|X| = 2` and `|N| = 1` need `d ≥ 1`, which is not said. In
   dimension `0` a strict preference cannot be represented (`claim_11_2_convex_dimension_zero`).
14. **Misprints.** P. 165: the simplex is defined by `∑ xⱼ = x` instead of `∑ xⱼ = 1`. P. 166, case
   `d = 1`: the second agent puts `ρ(x₂)`, not `ρ(x₁)`, between `ρ(x₀)` and `ρ(x₁)`. P. 167,
   footnote 2: `y = ∑ yᵢ` should be `y = ∑ λᵢ yᵢ`, and `p` lies in `ℝᵈ`. P. 169, proof of 11.8:
   `y^{n₂}` should be `y^{k₂}`. P. 171, after (11.1): `λ(z,y)`, `μ(z,y)` should be `λ(x,y)`,
   `μ(x,y)`. Pp. 171-172: the weights `λ` lie in `ℝᴷ`.
15. **Proofs that differ from the book.** The "only if" half of Theorem 11.6 uses an affine
   dependence of the `d + 2` positions instead of the inversion; the facts about the inversion are
   proved separately. The case `d ≥ |N|` uses the intermediate value theorem instead of the
   implicit function theorem. In Theorem 11.9, (I) ⟹ (II) is an induction on the record instead of
   a theorem of the alternative; (III) and (IV), which the book does not argue, are proved. The
   omitted proof of Theorem 11.7 is given in full.
16. **More general statements.** Proposition 11.8 is proved for records on any set of alternatives;
   finiteness of the record is needed (`claim_11_2_infinite_record`). Theorems 11.9 and 11.11 and
   Remark 11.12 are proved in every real inner product space.
