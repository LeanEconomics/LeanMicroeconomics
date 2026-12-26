# Corrections and departures: Classical abstract choice theory (Chapter 2)

Page and item numbers refer to Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016).

1. **p. 24, the example that Theorem 2.9 has no counterpart.** Printed: no transitive relation
   satisficing rationalizes the choice function. False: equality is transitive, and it satisficing
   rationalizes every choice function (`claim_2_2_no_counterpart_printed_false`,
   `claim_2_2_equality_satisficing`). True for complete transitive relations, that is, preference
   relations, which is what the comparison with Theorem 2.9 needs (`claim_2_2_no_counterpart`).
2. **pp. 18-19, proof of Proposition 2.7.** Printed: for single-valued choice the weak revealed
   relation is the union of the strict one and equality. False for an alternative that is never
   chosen, which is not revealed at least as good as itself
   (`claim_2_1_singleValued_revealed_printed_false`). The correct form restricts equality to chosen
   alternatives (`claim_2_1_singleValued_revealed`). The proposition is not affected.
3. **Theorem 2.9 and Corollary 2.11, pp. 20-21.** "All sets of cardinality at most three" must mean
   all nonempty ones: budgets are nonempty by definition, so with the empty set included the
   hypothesis is never satisfied (`claim_2_1_small_sets_nonempty`). The Lean condition is
   `ChoiceFunction.ContainsSmallSets`.
4. **p. 23, satisficing as an extension problem.** The description by the inclusion of the strict
   revealed relation in the strict part of the rationalizing relation is correct for complete
   relations (`claim_2_2_satisficing_iff_extends`). Without completeness the condition is only that
   no strict revealed comparison is reversed (`satisficing_iff_not_reversed`).
5. **p. 23, relations recovered from their choices.** The book states both facts for a finite set of
   alternatives and an acyclic strict part. They hold for finite budgets in an arbitrary set.
   Acyclicity is needed for the first (`claim_2_1_transitive_iff_acyclic_needed`), not for the
   second (`claim_2_1_quasitransitive_iff`).
6. **p. 16, order pairs.** The remark that order pairs capture precisely the revealed preference
   pairs is informal. A revealed pair satisfies two further restrictions
   (`claim_2_1_revealed_pair_restrictions`), and some reflexive order pairs are not revealed pairs
   (`claim_2_1_orderPair_not_revealed`).
7. **Random decision selection, p. 32.** Printed: for a monotonic preference over `X^Ω`, a
   single-valued choice function `c` dominates all of `X^Ω` iff it announces a best element
   of every budget. False: an element of `X^Ω` may pay alternatives that are in no budget
   (`claim_2_5_dominance_printed_false`). Only the "only if" half holds
   (`claim_2_5_dominance_printed_only_if`). True: `c` dominates the acts of all single-valued choice
   functions on the same budgets iff it announces best elements (`claim_2_5_dominance`).
8. **States of the mechanism, p. 31.** The corrected claim assumes that different budgets have
   different states; otherwise `c` may have no act (`claim_2_5_shared_state`). Payoffs in states
   that belong to no budget are held fixed; if they may vary, the claim fails
   (`claim_2_5_unassociated_state`). When every state belongs to a budget nothing is needed
   (`claim_2_5_dominance_all_states`).
9. **Proof of Theorem 2.23, p. 30.** The family `ℰ` is defined as all finite subsets of `Σ`. It must
   be the nonempty ones: `𝒞(∅)` is empty, so with `∅ ∈ ℰ` the collection `ℛ` would be empty. The
   definition `ChoiceFunction.Admissible` uses nonempty finite families.
10. **Proof of Theorem 2.23, p. 31.** In the last paragraph `𝒞(Σ¹) ∩ 𝒞(Σ², ≽²)` should read
   `𝒞(Σ²) ∩ 𝒞(Σ², ≽²)`. The theorem is not affected.
11. **Theorem 2.21, p. 27.** The assumptions that budgets are comprehensive and that `x > y ≥ z`
   implies `x > z` are not needed and are omitted from `theorem_2_21`. Both are needed in
   Theorem 2.19 (`theorem_2_19_needs_comprehensive`, `theorem_2_19_needs_strictWeakTrans`).
12. **Theorem 2.19 applied to Euclidean space.** The countable set of the utility statement exists
   for the order pair `⟨≥, ≫⟩` (`claim_2_3_countable_dense_strong`), but not for `⟨≥, >⟩` with two
   goods (`claim_2_3_no_countable_dense_gt`). For `⟨≥, >⟩` the theorem gives a preference relation
   only.
