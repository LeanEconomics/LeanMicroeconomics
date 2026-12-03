/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.ClassicalDemand.UMPBasic
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Identical homothetic preferences without convexity

Problem 13.1, p. 326. Two consumers maximize the same continuous locally nonsatiated
degree-one homogeneous utility `max x₁ x₂`. At prices `(1,1)` and individual income one,
they may choose opposite endpoints. Their aggregate `(1,1)` does not maximize that
utility at total income two, so the equality in Proposition 13.2 fails without convexity.
-/

namespace Kreps.Aggregation.HomotheticCounterexample

open ClassicalDemand ConsumerChoice Preference
open scoped Pointwise

/-- The common utility in the counterexample to dropping convexity in Proposition 13.2. -/
def utility (x : Fin 2 → ℝ) : ℝ := max (x 0) (x 1)

/-- The common utility is continuous. -/
theorem utility_continuous : Continuous utility := by
  unfold utility
  fun_prop

/-- The common utility is homogeneous of degree one, including scaling by zero. -/
theorem utility_homogeneous (x : Fin 2 → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    utility (a • x) = a * utility x := by
  simpa [utility] using (mul_max_of_nonneg (x 0) (x 1) ha).symm

/-- The represented preferences are homothetic in the chapter's preference vocabulary. -/
theorem preference_homothetic : Homothetic (nonnegOrthant 2) (utilityPref utility) := by
  intro x _ y _ hxy a ha
  constructor
  · change utility (a • y) ≤ utility (a • x)
    rw [utility_homogeneous _ ha, utility_homogeneous _ ha]
    exact mul_le_mul_of_nonneg_left hxy.1 ha
  · change utility (a • x) ≤ utility (a • y)
    rw [utility_homogeneous _ ha, utility_homogeneous _ ha]
    exact mul_le_mul_of_nonneg_left hxy.2 ha

/-- Strict increases of both goods give local nonsatiation, as required in Section 13.2. -/
theorem utility_locallyNonsatiated :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref utility) := by
  apply exercise_3_B_1b_orthant (by norm_num)
  intro x _ y _ hxy
  have h : utility x < utility y := max_lt_max (hxy 0) (hxy 1)
  exact ⟨h.le, not_le.mpr h⟩

/-- Both endpoint choices maximize the common utility at the same prices and income. -/
theorem endpoint_choices :
    ![1, 0] ∈ walrasianDemand utility ![1, 1] 1 ∧
      ![0, 1] ∈ walrasianDemand utility ![1, 1] 1 := by
  have hopt : ∀ x ∈ budgetSetOn (nonnegOrthant 2) ![1, 1] 1, utility x ≤ 1 := by
    intro x hx
    have hsum : x 0 + x 1 ≤ 1 := by
      simpa [dotProduct, Fin.sum_univ_two] using hx.2
    exact max_le (by linarith [hx.1 1]) (by linarith [hx.1 0])
  constructor
  · refine ⟨⟨?_, by norm_num [dotProduct, Fin.sum_univ_two]⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · intro x hx
      simpa [utility] using hopt x hx
  · refine ⟨⟨?_, by norm_num [dotProduct, Fin.sum_univ_two]⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · intro x hx
      simpa [utility] using hopt x hx

/-- Aggregate consumption `(1,1)` is not optimal for the common preferences at income two. -/
theorem aggregate_not_optimal : ![1, 1] ∉ walrasianDemand utility ![1, 1] 2 := by
  intro h
  have h20 : ![(2 : ℝ), 0] ∈ budgetSetOn (nonnegOrthant 2) ![1, 1] 2 := by
    refine ⟨?_, by norm_num [dotProduct, Fin.sum_univ_two]⟩
    intro i
    fin_cases i <;> norm_num
  have hh := h.2 _ h20
  norm_num [utility] at hh

/-- **Problem 13.1** (Kreps, p. 326): the identity in Proposition 13.2 fails for
identical continuous locally nonsatiated homothetic preferences without convexity. -/
theorem exercise_13_1 :
    walrasianDemand utility ![1, 1] 1 + walrasianDemand utility ![1, 1] 1 ≠
      walrasianDemand utility ![1, 1] 2 := by
  intro heq
  have hmem : ![(1 : ℝ), 1] ∈
      walrasianDemand utility ![1, 1] 1 + walrasianDemand utility ![1, 1] 1 := by
    refine ⟨![1, 0], endpoint_choices.1, ![0, 1], endpoint_choices.2, ?_⟩
    ext i
    fin_cases i <;> norm_num
  rw [heq] at hmem
  exact aggregate_not_optimal hmem

end Kreps.Aggregation.HomotheticCounterexample
