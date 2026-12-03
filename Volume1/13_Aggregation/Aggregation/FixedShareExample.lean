/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.ClassicalDemand.UMPBasic

/-!
# Fixed income shares need not yield a representative consumer

Kreps, p. 313 and Problem 13.3, p. 327. Both consumers have income 20 at both prices;
the aggregate income is 40. Two explicit continuous, concave, locally nonsatiated
utilities rationalize the four individual observations. The two aggregate observations
cannot maximize any locally nonsatiated utility.
-/

namespace Kreps.Aggregation.FixedShareExample

open ClassicalDemand ConsumerChoice Preference

/-- The first price vector in the example on p. 313. -/
def priceA : Fin 2 → ℝ := ![1, 2]

/-- The second price vector in the example on p. 313. -/
def priceB : Fin 2 → ℝ := ![2, 1]

/-- Consumer 1's first observed bundle. -/
noncomputable def firstA : Fin 2 → ℝ := ![7, 13 / 2]

/-- Consumer 1's second observed bundle. -/
def firstB : Fin 2 → ℝ := ![7, 6]

/-- Consumer 2's first observed bundle. -/
def secondA : Fin 2 → ℝ := ![6, 7]

/-- Consumer 2's second observed bundle. -/
noncomputable def secondB : Fin 2 → ℝ := ![13 / 2, 7]

/-- The first aggregate bundle. -/
noncomputable def aggregateA : Fin 2 → ℝ := firstA + secondA

/-- The second aggregate bundle. -/
noncomputable def aggregateB : Fin 2 → ℝ := firstB + secondB

/-- A piecewise affine utility rationalizing consumer 1's observations. -/
def firstUtility (x : Fin 2 → ℝ) : ℝ := min (x 0 + 2 * x 1 - 19) (4 * x 0 + 2 * x 1 - 40)

/-- The coordinate-swapped utility rationalizes consumer 2's observations. -/
def secondUtility (x : Fin 2 → ℝ) : ℝ := min (x 1 + 2 * x 0 - 19) (4 * x 1 + 2 * x 0 - 40)

/-- The literal observations all exhaust individual income 20 (Kreps, p. 313). -/
theorem individual_spending :
    priceA ⬝ᵥ firstA = 20 ∧ priceB ⬝ᵥ firstB = 20 ∧
      priceA ⬝ᵥ secondA = 20 ∧ priceB ⬝ᵥ secondB = 20 := by
  norm_num [priceA, priceB, firstA, firstB, secondA, secondB, dotProduct, Fin.sum_univ_two]

/-- Both aggregate observations cost 40, while each costs 39.5 at the other price. -/
theorem aggregate_spending :
    priceA ⬝ᵥ aggregateA = 40 ∧ priceB ⬝ᵥ aggregateB = 40 ∧
      priceA ⬝ᵥ aggregateB = 79 / 2 ∧ priceB ⬝ᵥ aggregateA = 79 / 2 := by
  norm_num [priceA, priceB, aggregateA, aggregateB, firstA, firstB, secondA, secondB,
    dotProduct, Fin.sum_univ_two]

/-- The utility representing consumer 1 is continuous. -/
theorem firstUtility_continuous : Continuous firstUtility := by
  unfold firstUtility
  fun_prop

/-- The utility representing consumer 2 is continuous. -/
theorem secondUtility_continuous : Continuous secondUtility := by
  unfold secondUtility
  fun_prop

/-- Every affine utility on two goods is concave. -/
theorem affineTwo_concave (a b c : ℝ) :
    ConcaveOn ℝ Set.univ (fun x : Fin 2 → ℝ => a * x 0 + b * x 1 + c) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t _ _ hst
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [congrArg (fun z : ℝ => c * z) hst]

/-- The first piecewise affine utility is concave, hence has convex upper contours. -/
theorem firstUtility_concave : ConcaveOn ℝ Set.univ firstUtility := by
  convert (affineTwo_concave 1 2 (-19)).inf (affineTwo_concave 4 2 (-40)) using 1
  ext x
  simp [firstUtility, sub_eq_add_neg]

/-- The second piecewise affine utility is concave, hence has convex upper contours. -/
theorem secondUtility_concave : ConcaveOn ℝ Set.univ secondUtility := by
  convert (affineTwo_concave 2 1 (-19)).inf (affineTwo_concave 2 4 (-40)) using 1
  ext x
  simp [secondUtility, sub_eq_add_neg, add_comm]

/-- Both affine pieces have positive marginal coefficients, giving local nonsatiation. -/
theorem firstUtility_locallyNonsatiated :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref firstUtility) := by
  apply exercise_3_B_1b_orthant (by norm_num)
  intro x _ y _ hxy
  have h0 := hxy 0
  have h1 := hxy 1
  have hlt : firstUtility x < firstUtility y := by
    unfold firstUtility
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  exact ⟨hlt.le, not_le.mpr hlt⟩

/-- Consumer 2's coordinate-swapped utility is also locally nonsatiated. -/
theorem secondUtility_locallyNonsatiated :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref secondUtility) := by
  apply exercise_3_B_1b_orthant (by norm_num)
  intro x _ y _ hxy
  have h0 := hxy 0
  have h1 := hxy 1
  have hlt : secondUtility x < secondUtility y := by
    unfold secondUtility
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  exact ⟨hlt.le, not_le.mpr hlt⟩

/-- **Problem 13.3** (Kreps, p. 327): consumer 1's two choices are utility maximizing. -/
theorem firstUtility_rationalizes :
    firstA ∈ walrasianDemand firstUtility priceA 20 ∧
      firstB ∈ walrasianDemand firstUtility priceB 20 := by
  constructor
  · refine ⟨⟨?_, individual_spending.1.le⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num [firstA]
    · intro x hx
      have h := hx.2
      simp [priceA, dotProduct, Fin.sum_univ_two] at h
      rw [show firstUtility firstA = 1 by norm_num [firstUtility, firstA]]
      exact (min_le_left _ _).trans (by linarith)
  · refine ⟨⟨?_, individual_spending.2.1.le⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num [firstB]
    · intro x hx
      have h := hx.2
      simp [priceB, dotProduct, Fin.sum_univ_two] at h
      rw [show firstUtility firstB = 0 by norm_num [firstUtility, firstB]]
      exact (min_le_right _ _).trans (by linarith)

/-- **Problem 13.3** (Kreps, p. 327): consumer 2's two choices are utility maximizing. -/
theorem secondUtility_rationalizes :
    secondA ∈ walrasianDemand secondUtility priceA 20 ∧
      secondB ∈ walrasianDemand secondUtility priceB 20 := by
  constructor
  · refine ⟨⟨?_, individual_spending.2.2.1.le⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num [secondA]
    · intro x hx
      have h := hx.2
      simp [priceA, dotProduct, Fin.sum_univ_two] at h
      rw [show secondUtility secondA = 0 by norm_num [secondUtility, secondA]]
      exact (min_le_right _ _).trans (by linarith)
  · refine ⟨⟨?_, individual_spending.2.2.2.le⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num [secondB]
    · intro x hx
      have h := hx.2
      simp [priceB, dotProduct, Fin.sum_univ_two] at h
      rw [show secondUtility secondB = 1 by norm_num [secondUtility, secondB]]
      exact (min_le_left _ _).trans (by linarith)

/-- The aggregate choices on p. 313 have no locally nonsatiated representative utility.
Continuity is unnecessary for this impossibility. -/
theorem no_representative_utility {u : (Fin 2 → ℝ) → ℝ}
    (hlns : LocallyNonsatiated (nonnegOrthant 2) (utilityPref u)) :
    ¬ (aggregateA ∈ walrasianDemand u priceA 40 ∧
      aggregateB ∈ walrasianDemand u priceB 40) := by
  rintro ⟨hA, hB⟩
  have hAB : priceA ⬝ᵥ aggregateB < 40 := by rw [aggregate_spending.2.2.1]; norm_num
  have hBA : priceB ⬝ᵥ aggregateA < 40 := by rw [aggregate_spending.2.2.2]; norm_num
  obtain ⟨x, hx, hpx, hux⟩ := exists_better_affordable hlns priceA hB.1.1 hAB
  obtain ⟨y, hy, hpy, huy⟩ := exists_better_affordable hlns priceB hA.1.1 hBA
  have hxA := hA.2 x ⟨hx, hpx.le⟩
  have hyB := hB.2 y ⟨hy, hpy.le⟩
  have hBx : u aggregateB < u x := not_le.mp hux.2
  have hAy : u aggregateA < u y := not_le.mp huy.2
  linarith

end Kreps.Aggregation.FixedShareExample
