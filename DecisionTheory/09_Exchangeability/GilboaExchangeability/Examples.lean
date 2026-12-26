/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaExchangeability.Correlation

/-!
# Two examples of exchangeable variables that are not independent

Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (pp. 64-65).

* The joint distribution of two variables for a known `p`, with the tables for `p = 1/3` and
  `p = 2/3`.
* `p` is `1/3` or `2/3` with equal probability: the table with entries `5/18` and `2/9`.
* `p` is `0` or `1` with equal probability: the table with entries `1/2` and `0`; any one of the
  variables determines all the others.

In both examples the whole infinite sequence is exchangeable, the variables are identically
distributed, and they are not independent; hence the converse of "i.i.d. implies exchangeable" is
false. The tables are proved for any variables with the given mixture as their law, and such
variables exist on any space of the form `(ℕ → ℝ, coinMixture μ)`.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The joint and marginal probabilities of two different 0-1 variables whose law is a mixture with
mixing measure `μ`: the four cells of the table, then the two marginals of one variable. -/
theorem pair_table {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    {μ : Measure unitInterval} (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) {i j : ℕ}
    (hij : i ≠ j) :
    P.real {ω | X i ω = 0 ∧ X j ω = 0} = ∫ p, (1 - p : ℝ) ^ 2 ∂μ ∧
    P.real {ω | X i ω = 0 ∧ X j ω = 1} = ∫ p, (p : ℝ) * (1 - p) ∂μ ∧
    P.real {ω | X i ω = 1 ∧ X j ω = 0} = ∫ p, (p : ℝ) * (1 - p) ∂μ ∧
    P.real {ω | X i ω = 1 ∧ X j ω = 1} = ∫ p, (p : ℝ) ^ 2 ∂μ ∧
    P.real {ω | X i ω = 0} = ∫ p, (1 - p : ℝ) ∂μ ∧
    P.real {ω | X i ω = 1} = ∫ p, (p : ℝ) ∂μ := by
  have h := fun (A B : Finset ℕ) (hAB : Disjoint A B) => pattern_probability_of_law hX hlaw hAB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Finset.card_pair hij] using h ∅ {i, j} (Finset.disjoint_empty_left _)
  · simpa [and_comm] using h {j} {i} (by simpa using hij.symm)
  · simpa using h {i} {j} (by simpa using hij)
  · simpa [Finset.card_pair hij] using h {i, j} ∅ (Finset.disjoint_empty_right _)
  · simpa using h ∅ {i} (Finset.disjoint_empty_left _)
  · simpa using h {i} ∅ (Finset.disjoint_empty_right _)

/-- The point `1/3` of the unit interval. -/
noncomputable def oneThird : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩

/-- The point `2/3` of the unit interval. -/
noncomputable def twoThirds : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩

/-- The point `1/2` of the unit interval. -/
noncomputable def oneHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The parameter takes the values `a` and `b` with probability `1/2` each. -/
noncomputable abbrev evenPrior (a b : unitInterval) : Measure unitInterval :=
  bernoulliMeasure a b oneHalf

/-- The mean of a function under the prior that puts probability `1/2` on each of two points. -/
theorem integral_evenPrior (a b : unitInterval) (f : unitInterval → ℝ) :
    ∫ p, f p ∂(evenPrior a b) = (f a + f b) / 2 := by
  rw [evenPrior, integral_bernoulliMeasure]
  simp only [oneHalf, smul_eq_mul]
  ring

/-- The table for `p = 1/3` (Gilboa, p. 64): cells `4/9, 2/9, 2/9, 1/9`, marginals `2/3, 1/3`. -/
theorem claim_6_3_3_table_one_third {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : ∀ i, Measurable (X i))
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (Measure.dirac oneThird)) {i j : ℕ}
    (hij : i ≠ j) :
    P.real {ω | X i ω = 0 ∧ X j ω = 0} = 4 / 9 ∧ P.real {ω | X i ω = 0 ∧ X j ω = 1} = 2 / 9 ∧
    P.real {ω | X i ω = 1 ∧ X j ω = 0} = 2 / 9 ∧ P.real {ω | X i ω = 1 ∧ X j ω = 1} = 1 / 9 ∧
    P.real {ω | X i ω = 0} = 2 / 3 ∧ P.real {ω | X i ω = 1} = 1 / 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pair_table hX hlaw hij
  rw [h1, h2, h3, h4, h5, h6]
  simp only [integral_dirac, oneThird]
  norm_num

/-- The table for `p = 2/3` (Gilboa, p. 64): cells `1/9, 2/9, 2/9, 4/9`, marginals `1/3, 2/3`. -/
theorem claim_6_3_3_table_two_thirds {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : ∀ i, Measurable (X i))
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (Measure.dirac twoThirds)) {i j : ℕ}
    (hij : i ≠ j) :
    P.real {ω | X i ω = 0 ∧ X j ω = 0} = 1 / 9 ∧ P.real {ω | X i ω = 0 ∧ X j ω = 1} = 2 / 9 ∧
    P.real {ω | X i ω = 1 ∧ X j ω = 0} = 2 / 9 ∧ P.real {ω | X i ω = 1 ∧ X j ω = 1} = 4 / 9 ∧
    P.real {ω | X i ω = 0} = 1 / 3 ∧ P.real {ω | X i ω = 1} = 2 / 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pair_table hX hlaw hij
  rw [h1, h2, h3, h4, h5, h6]
  simp only [integral_dirac, twoThirds]
  norm_num

/-- **First example** (Gilboa, pp. 64-65): `p` is `1/3` or `2/3` with equal probability. The table
of two variables has cells `5/18, 2/9, 2/9, 5/18` and marginals `1/2, 1/2`. -/
theorem claim_6_3_3_table_mixed {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (evenPrior oneThird twoThirds)) {i j : ℕ}
    (hij : i ≠ j) :
    P.real {ω | X i ω = 0 ∧ X j ω = 0} = 5 / 18 ∧ P.real {ω | X i ω = 0 ∧ X j ω = 1} = 2 / 9 ∧
    P.real {ω | X i ω = 1 ∧ X j ω = 0} = 2 / 9 ∧ P.real {ω | X i ω = 1 ∧ X j ω = 1} = 5 / 18 ∧
    P.real {ω | X i ω = 0} = 1 / 2 ∧ P.real {ω | X i ω = 1} = 1 / 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pair_table hX hlaw hij
  rw [h1, h2, h3, h4, h5, h6]
  simp only [integral_evenPrior, oneThird, twoThirds]
  norm_num

/-- **Second example** (Gilboa, p. 65): `p` is `0` or `1` with equal probability. The table of two
variables has cells `1/2, 0, 0, 1/2` and marginals `1/2, 1/2`. -/
theorem claim_6_3_3_table_extreme {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (evenPrior 0 1)) {i j : ℕ} (hij : i ≠ j) :
    P.real {ω | X i ω = 0 ∧ X j ω = 0} = 1 / 2 ∧ P.real {ω | X i ω = 0 ∧ X j ω = 1} = 0 ∧
    P.real {ω | X i ω = 1 ∧ X j ω = 0} = 0 ∧ P.real {ω | X i ω = 1 ∧ X j ω = 1} = 1 / 2 ∧
    P.real {ω | X i ω = 0} = 1 / 2 ∧ P.real {ω | X i ω = 1} = 1 / 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pair_table hX hlaw hij
  rw [h1, h2, h3, h4, h5, h6]
  simp only [integral_evenPrior, Set.Icc.coe_zero, Set.Icc.coe_one]
  norm_num

/-- A prior that puts probability `1/2` on each of two different points is not a point mass. -/
theorem evenPrior_ne_dirac {a b : unitInterval} (hab : a ≠ b) :
    ¬ ∃ p, evenPrior a b = Measure.dirac p := by
  rintro ⟨p, hp⟩
  have h1 := congrArg (fun m : Measure unitInterval => ∫ q, (q : ℝ) ∂m) hp
  have h2 := congrArg (fun m : Measure unitInterval => ∫ q, (q : ℝ) ^ 2 ∂m) hp
  simp only [integral_evenPrior, integral_dirac] at h1 h2
  refine hab (Subtype.ext ?_)
  have h3 : ((a : ℝ) - b) ^ 2 = 0 := by
    rw [← h1] at h2
    linarith
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)

/-- In both examples, and for every prior on two different values of `p`, the variables are
exchangeable and identically distributed, but no two of them are independent (Gilboa, p. 65). -/
theorem claim_6_3_3_two_point_prior {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) {a b : unitInterval} (hab : a ≠ b)
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (evenPrior a b)) :
    Exchangeable X P ∧ (∀ i j, IdentDistrib (X i) (X j) P P) ∧
      ∀ i j, i ≠ j → ¬ IndepFun (X i) (X j) P := by
  have h := claim_6_3_3_mixture_exchangeable_variables hX _ bernoulliKernel hlaw
  refine ⟨h, claim_6_3_3_identically_distributed hX h, fun i j hij hind => ?_⟩
  exact evenPrior_ne_dirac hab
    (((claim_6_3_2_independent_iff_known hX hlaw hij).out 2 4).1 hind)

/-- The first example: exchangeable, identically distributed, not independent. -/
theorem claim_6_3_3_first_example {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i))
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (evenPrior oneThird twoThirds)) :
    Exchangeable X P ∧ (∀ i j, IdentDistrib (X i) (X j) P P) ∧
      ∀ i j, i ≠ j → ¬ IndepFun (X i) (X j) P :=
  claim_6_3_3_two_point_prior hX (fun h => by
    have := congrArg Subtype.val h
    norm_num [oneThird, twoThirds] at this) hlaw

/-- The second example: exchangeable, identically distributed, not independent. -/
theorem claim_6_3_3_second_example {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i))
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (evenPrior 0 1)) :
    Exchangeable X P ∧ (∀ i j, IdentDistrib (X i) (X j) P P) ∧
      ∀ i j, i ≠ j → ¬ IndepFun (X i) (X j) P :=
  claim_6_3_3_two_point_prior hX zero_ne_one hlaw

/-- In the second example one variable determines all the others: with probability one all the
variables are equal (Gilboa, p. 65). -/
theorem claim_6_3_3_extreme_determined {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i))
    (hlaw : P.map (fun ω i => X i ω) = coinMixture (evenPrior 0 1)) :
    ∀ᵐ ω ∂P, ∀ i j, X i ω = X j ω := by
  have h01 := zeroOneValued_of_law hX hlaw
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · subst hij
    exact Eventually.of_forall fun _ => rfl
  obtain ⟨-, h1, h2, -⟩ := claim_6_3_3_table_extreme hX hlaw hij
  rw [measureReal_eq_zero_iff] at h1 h2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2,
    h01 i, h01 j] with ω g1 g2 g3 g4
  simp only [not_and] at g1 g2
  rcases g3 with g3 | g3 <;> rcases g4 with g4 | g4
  · rw [g3, g4]
  · exact absurd g4 (g1 g3)
  · exact absurd g4 (g2 g3)
  · rw [g3, g4]

/-- **The converse is false** (Gilboa, p. 64): there is an exchangeable sequence of identically
distributed 0-1 variables that are not independent. The law is the first example of the book. -/
theorem claim_6_3_3_converse_false :
    ∃ Q : Measure (ℕ → ℝ), IsProbabilityMeasure Q ∧
      ZeroOneValued (fun i (x : ℕ → ℝ) => x i) Q ∧
      Exchangeable (fun (i : ℕ) (x : ℕ → ℝ) => x i) Q ∧
      (∀ i j : ℕ, IdentDistrib (fun x : ℕ → ℝ => x i) (fun x => x j) Q Q) ∧
      ¬ iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) => x i) Q := by
  have h := claim_6_3_3_first_example (P := coinMixture (evenPrior oneThird twoThirds))
    (X := fun i x => x i) (fun i => measurable_pi_apply i) Measure.map_id
  exact ⟨coinMixture (evenPrior oneThird twoThirds), inferInstance,
    coinMixture_zeroOneValued _, h.1, h.2.1, fun hind => h.2.2 0 1 zero_ne_one
      (hind.indepFun zero_ne_one)⟩

end Gilboa.Exchangeability
