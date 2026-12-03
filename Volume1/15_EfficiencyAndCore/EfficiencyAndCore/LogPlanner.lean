/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.LogSupport

/-!
# Boundary-inclusive logarithmic planning

The one-dimensional maximization used twice in Kreps I, Problem 15.11(a), p. 385.
Clipping the unconstrained optimum records all boundary cases exactly.
-/

namespace Kreps.EfficiencyAndCore

/-- Allocate four units between two agents with logarithmic welfare weights `A` and `B`. -/
noncomputable def logPlanner (A B : ℝ) : ℝ := max 0 (min 4 ((5 * A - B) / (A + B)))

/-- Every clipped planner coordinate belongs to the closed resource interval. -/
theorem logPlanner_bounds (A B : ℝ) : logPlanner A B ∈ Set.Icc (0 : ℝ) 4 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The planner's gradient points outside the interval at a boundary and vanishes inside. -/
theorem logPlanner_support {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hs : s ∈ Set.Icc (0 : ℝ) 4) :
    (A / (logPlanner A B + 1) - B / (5 - logPlanner A B)) *
      (s - logPlanner A B) ≤ 0 := by
  let t := (5 * A - B) / (A + B)
  have ht : t * (A + B) = 5 * A - B := div_mul_cancel₀ _ hAB.ne'
  by_cases hlo : t ≤ 0
  · have he : logPlanner A B = 0 := max_eq_left ((min_le_right _ _).trans hlo)
    rw [he]
    have hh : 5 * A ≤ B := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hlo hAB.le]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num; linarith) (by linarith [hs.1])
  by_cases hhi : 4 ≤ t
  · have he : logPlanner A B = 4 := by
      unfold logPlanner
      rw [min_eq_left hhi, max_eq_right (by norm_num)]
    rw [he]
    have hh : 5 * B ≤ A := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num; linarith) (by linarith [hs.2])
  · have ht0 : 0 < t := lt_of_not_ge hlo
    have ht4 : t < 4 := lt_of_not_ge hhi
    have he : logPlanner A B = t := by
      unfold logPlanner
      rw [min_eq_right ht4.le, max_eq_right ht0.le]
    rw [he]
    have hg : A / (t + 1) - B / (5 - t) = 0 := by
      have h1 : t + 1 ≠ 0 := by linarith
      have h2 : 5 - t ≠ 0 := by linarith
      field_simp
      nlinarith
    rw [hg, zero_mul]

/-- Every feasible coordinate has no higher logarithmic weighted welfare. -/
theorem logPlanner_max {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hs : s ∈ Set.Icc (0 : ℝ) 4) :
    A * Real.log (s + 1) + B * Real.log (5 - s) ≤
      A * Real.log (logPlanner A B + 1) + B * Real.log (5 - logPlanner A B) := by
  have ht := logPlanner_bounds A B
  have hh := weighted_log_support (I := Fin 2) ![A, B]
    ![logPlanner A B + 1, 5 - logPlanner A B] ![s + 1, 5 - s]
    (by intro i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> assumption)
    (by intro i; fin_cases i <;> simp <;> linarith [ht.1, ht.2])
    (by intro i; fin_cases i <;> simp <;> linarith [hs.1, hs.2])
    (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [logPlanner_support hA hB hAB hs])
  simpa [Fin.sum_univ_two] using hh

/-- The optimum is unique, including when exactly one welfare weight is zero. -/
theorem logPlanner_strict {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hs : s ∈ Set.Icc (0 : ℝ) 4) (hne : s ≠ logPlanner A B) :
    A * Real.log (s + 1) + B * Real.log (5 - s) <
      A * Real.log (logPlanner A B + 1) + B * Real.log (5 - logPlanner A B) := by
  have ht := logPlanner_bounds A B
  have hh := weighted_log_support_strict (I := Fin 2) ![A, B]
    ![logPlanner A B + 1, 5 - logPlanner A B] ![s + 1, 5 - s]
    (by intro i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> assumption)
    (by intro i; fin_cases i <;> simp <;> linarith [ht.1, ht.2])
    (by intro i; fin_cases i <;> simp <;> linarith [hs.1, hs.2])
    (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [logPlanner_support hA hB hAB hs])
    (by
      by_cases hp : 0 < A
      · exact ⟨0, hp, by simpa using hne⟩
      · refine ⟨1, (show 0 < B by linarith), ?_⟩
        simpa using hne)
  simpa [Fin.sum_univ_two] using hh

end Kreps.EfficiencyAndCore
