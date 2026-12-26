# Corrections and departures: Mathematical preliminaries (Chapter 1)

Page and item numbers refer to Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016).

1. **P. 5, parenthesis on extensions.** Printed: "`B` is an extension of `R`" corresponds to
   `⟨R, P_R⟩` being an order pair extension of `⟨B, P_B⟩`. The two pairs are interchanged: it is
   `⟨B, P_B⟩` that extends `⟨R, P_R⟩` (`claim_1_3_extension_iff`). The printed version is refuted in
   `claim_1_3_extension_printed_false`.
2. **P. 5, transitive closure.** The sequences `x_1, ..., x_L` in the definition of `R^T` need
   `L ≥ 2`. With `L = 1` allowed, every `x` is related to itself and `R^T` is not the smallest
   transitive relation containing `R` (`claim_1_3_transClosure_printed_false`). The library uses
   `L ≥ 2` (`claim_1_3_transGen_iff_seq`, `claim_1_3_transGen_eq_inter`). For acyclicity `L = 1` is
   harmless, and it is allowed.
3. **P. 8, quasi-acyclicity.** The sequences `x_1, ..., x_L` again need `L ≥ 2`. With `L = 1` the
   definition forbids `x R x`, and Lemma 1.7 fails for every reflexive relation
   (`lemma_1_7_printed_false`). With `L ≥ 2` the lemma holds as stated (`lemma_1_7`,
   `claim_1_3_quasiAcyclic_iff_no_seq`).
4. **P. 13, Asplund's example.** Printed: the mapping that rotates every `x ∈ ℝ²` by `π/n` is
   cyclically monotone of order `n` but not `n + 1`. With the definition of p. 9, in which monotone
   means decreasing, this holds for minus the rotation (`claim_1_6_asplund`); the rotation itself is
   not cyclically monotone of order `n` for any `n ≥ 3` (`claim_1_6_asplund_printed_false`).
5. **Lemma 1.3, hypotheses.** The assumptions that `x` and `y` are distinct and unordered by `R`
   are not needed, so `lemma_1_3` does not have them.
6. **Theorem 1.9, second hypothesis.** It is enough that `⋃ ρ(x)` is nonempty and finite; that
   `ρ(x) ≠ ∅` for finitely many `x` only is not needed (`theorem_1_9_finite_values`). `theorem_1_9`
   has the hypothesis as printed.
7. **Theorem 1.9 and Corollary 1.10, infima.** The infimum in (III) is stated as a greatest lower
   bound in `ℝ` (`IsGLB`), so its existence is part of the statement.
8. **P. 12, superdifferential at a point of differentiability.** The claim that the gradient is the
   only supergradient needs `x` in the interior of the domain
   (`claim_1_4_superdifferential_differentiable`); at a boundary point it can fail
   (`claim_1_4_superdifferential_boundary`).
9. **Euclidean space.** `ℝⁿ` is `ι → ℝ` for a finite type `ι`, with Mathlib's supremum distance. Local
   nonsatiation is the same for the Euclidean norm of the book
   (`claim_1_2_locallyNonsatiated_euclidean`); continuity and interiors depend only on the topology.
