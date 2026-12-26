# Corrections and departures: Lattices, the induced set order and fixed points (Sections 2.2-2.5)

Page and item numbers refer to Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998).

1. **Generalized indicator functions, p. 15.** The book restates the definition as "the only level
   sets of `f` are `X`, `X'` and perhaps the empty set". The two agree when `X'` is a nonempty
   proper subset of `X` (`claim_2_2_generalizedIndicator_levelSets`). For `X' = X` they do not: a
   constant function whose value is the least element of the range has only these level sets, but
   there is no smaller value to take off `X'`
   (`claim_2_2_generalizedIndicator_levelSets_printed_false`). The Lean definition is the displayed
   one, with two values `y' < y''`.
2. **Lemma 2.2.4, Theorem 2.2.1 and Theorem 2.2.2, counts of sets and functions.** "The intersection
   of `n(n-1)/2` bivariate sublattices" is read as a family of `n(n-1)/2` sets in which repetitions
   are allowed (`lemma_2_2_4`, `theorem_2_2_1`, `theorem_2_2_2_a`, `theorem_2_2_2_b`). The empty set
   counts as a sublattice, as in the book; the proof of Lemma 2.2.4 there treats nonempty sets only,
   but the statement holds for the empty set too.
3. **Theorem 2.2.1 and Theorem 2.2.2(b), small `n`.** The proof of Theorem 2.2.1 treats `n ≥ 2`; the
   statement is also true for `n = 1`, with no bimonotone sets. Theorem 2.2.2(b) assumes `n ≥ 2`,
   but `n ≥ 1` is enough. `theorem_2_2_1`, `theorem_2_2_2_b` and `theorem_2_2_2_f` assume a nonempty
   index set. Lemma 2.2.4 and Theorem 2.2.2(a) do need `n ≥ 2`.
4. **Lemma 2.2.6(b), p. 22.** "A collection" of functions may be empty in `lemma_2_2_6_b`; the
   infimum of the empty collection is the greatest element of the chain, if there is one. The
   collection found in the necessity part is nonempty (`lemma_2_2_6_b_necessity`).
5. **Lemma 2.2.7, p. 25.** The collection of chains must be nonempty (`lemma_2_2_7`): with no
   factors there is no component on which a univariate or bimonotone function could depend.
6. **Theorem 2.2.3(c), p. 28.** The assumption that `S ∩ (×ᵢ {x'ᵢ, x''ᵢ})` differs from
   `{x', x'', x' ∨ x'', x' ∧ x''}` is not needed, and `theorem_2_2_3_c` omits it. The proof in the
   book chooses increasable covers inside two given increasable sets without comment; that they
   exist is `exists_increasableCover_subset`.
7. **Section 2.3, p. 29, closed intervals.** The text says that the supremum and infimum of "any
   subset" of a closed interval are the same in the interval as in the whole complete lattice.
   This holds for nonempty subsets (`claim_2_3_closed_interval` with `claim_2_3_sup_eq` and
   `claim_2_3_inf_eq`). It fails for the empty subset, whose supremum in `[1, 1] ⊆ {0, 1}` is `1`
   but in `{0, 1}` is `0` (`claim_2_3_closed_interval_empty_printed_false`). The book's definition
   of completeness speaks of nonempty subsets only, so nothing later is affected.
8. **Departure: `R^n`.** Theorem 2.3.1, its corollaries and the compact case of Theorem 2.4.3 are
   stated for `ι → ℝ` with any index type `ι`; the book has `ι` finite.
9. **Departure: nonemptiness.** The book compares nonempty sublattices only. `InducedLE` holds
   vacuously when one set is empty, so nonemptiness is a hypothesis where it is needed. It is
   dropped where it is not: in Lemma 2.4.1 (transitivity needs only the middle set to be
   nonempty), Lemma 2.4.2 (one set each), Theorems 2.4.2 and 2.4.7, and Lemma 2.4.3.
10. **Departure: sets of parameters.** Correspondences are increasing on a set `D` of parameters.
   The book's statements are the case `D = Set.univ`. The parameters need only a preorder where
   the book has a partial order.
11. **Departure: fixed points on a sublattice.** Theorems 2.5.1 and 2.5.2 and their corollaries are
   proved for a nonempty subcomplete sublattice `S` of a lattice, with values contained in `S`
   (names ending in `_on`), and for a complete lattice type.
