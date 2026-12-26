# Corrections and departures: Finitely additive measures and qualitative probability (Sections 11.4 and 11.7)

Page and item numbers refer to Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008).

1. **P. 154, the three definitions of non-atomicity.** The book says that the three definitions
   coincide for σ-additive measures and that this fails for finite additivity.
   The exact picture: the third implies the second and the second the first, always
   (`claim_11_4_nonAtomic_thirds`,
   `claim_11_4_thirds_noAtoms`). On every σ-algebra, in particular for all subsets, the second and
   the third are equivalent for every finitely additive probability
   (`claim_11_4_thirds_iff_nonAtomic`,
   `claim_11_4_thirds_iff_nonAtomic_all_subsets`); they differ on algebras
   (`claim_11_4_thirds_not_nonAtomic`). The first is weaker than the second even for all subsets, on
   every infinite set (`claim_11_4_noAtoms_not_thirds`). Under σ-additivity on a σ-algebra all three
   agree (`claim_11_4_sigma_additive_coincide`).
2. **P. 160, the display after "satisfies also".** Printed: `B ≻ C` implies `μ(B) > μ(B)`.
   It must be `μ(B) > μ(C)` (`claim_11_7_strict_agreement`).
3. **P. 158, "P1-P5 are equivalent to (i)-(iv)".** The equivalence needs the convention `1 ≻ 0`
   stated earlier on the page: P1-P5 for two outcomes also allow `0 ≻ 1`, and then (iii) and (iv)
   fail for bets on the outcome 1. The convention is an explicit part of
   `claim_11_7_two_outcomes`, and `claim_11_7_two_outcomes_strict` shows that one
   of the two strict rankings always holds.
4. **P. 158, condition (iv).** It is needed: without it the relation that is indifferent between all
   events would satisfy the definition. The definition `IsQualitativeProb` includes it, as the book
   does.
5. **P. 159, "will typically not be unique".** Made precise as `claim_11_7_not_unique`: on a finite
   set with at least two states, a representing probability is never unique when no two
   different events are equally likely. With ties it can be unique (`claim_11_7_unique_example`).
6. **P. 159, the condition of Kraft, Pratt and Seidenberg.** The book does not state it. It is
   stated here in the form of Scott (1964), with balanced finite families of events
   (`BalancedCondition`, `claim_11_7_representability_condition`).
7. **P. 159, the counterexample.** The book does not print one. `fiveRel` is a counterexample on
   five states with no ties between different events. With the result for four states it
   shows that de Finetti's conjecture holds for a state space `S` exactly if `S` is finite with at
   most four elements (`claim_11_7_deFinetti_conjecture`).
8. **P. 160, fineness and tightness.** The book does not define them. The definitions (`IsFine`,
   `AlmostEquivalent`, `IsTight`) follow Savage, *The Foundations of Statistics*, Section 3.3. The
   book says that P6 implies both; for qualitative probabilities the converse holds too
   (`claim_11_7_fine_and_tight`).
9. **P. 160, footnote 88.** Savage's examples are cited, not described. The examples here are new
   constructions and exist on every infinite set (`claim_11_7_fine_not_tight`,
   `claim_11_7_tight_not_fine`, `claim_11_7_neither_fine_nor_tight`).
10. **Pp. 159-160, route of the proof.** The book splits events into equivalent halves first and
   defines `μ(B)` from the dyadic partitions. Here the probability is built first, as a limit along
   an ultrafilter of ratios of numbers of disjoint copies of small events, and the halves, the
   dyadic partitions and the brackets are then theorems (`RepresentationStrategy`). The
   statement proved is the same.
11. **P. 151, events as subsets.** A probability is a function on all sets of states with real
   values; its properties are required only for sets in a family `𝒜` of events.
   `isFiniteProb_iff_kreps` compares this with the definition of a finitely additive probability in
   the library for Kreps, *Microeconomic Foundations I*.
12. **P. 152, measures on the line.** For the line the measure is allowed to take the value
   infinity, as the length of the line is infinite. For `[0, 1]` only shifts that stay inside
   `[0, 1]` are considered (`claim_11_4_vitali_unit_interval`).
13. **P. 152, the integral.** The book gives no definition. `faIntegral` is the supremum of the
   integrals of functions with finitely many values below the given bounded function, for a
   probability on all subsets.
14. **P. 153, additional conditions for σ-additivity.** Villegas (1964) is cited only. The theorem
   here assumes that a non-atomic representing probability is given and shows that monotone
   continuity of the relation is then equivalent to its σ-additivity
   (`claim_11_4_monotone_continuity`). Villegas's own existence theorem is not formalised.
15. **P. 153, truth assignments.** The propositions are taken to be logically independent, so that
   every truth assignment is consistent (`TruthAssignment`).
