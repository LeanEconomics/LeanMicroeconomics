/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.Lindahl
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Supporting inequalities for logarithmic utilities

Elementary analytic prerequisites for the literal externality economy of Kreps I,
Problem 15.11, p. 385. The inequalities include boundary consumption at zero.
-/

namespace Kreps.EfficiencyAndCore

open scoped BigOperators

/-- The tangent-line bound for logarithmic utility, at arbitrary positive arguments. -/
theorem log_tangent_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b - Real.log a ≤ (b - a) / a := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hh
  have he : b / a - 1 = (b - a) / a := by field_simp
  rwa [he] at hh

/-- Logarithmic utility is strictly below its tangent except at the point of tangency. -/
theorem log_tangent_strict {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : b ≠ a) :
    Real.log b - Real.log a < (b - a) / a := by
  have hdiv : b / a ≠ 1 := by intro he; exact hne ((div_eq_one_iff_eq ha.ne').mp he)
  have hh := Real.log_lt_sub_one_of_pos (div_pos hb ha) hdiv
  rw [Real.log_div hb.ne' ha.ne'] at hh
  have he : b / a - 1 = (b - a) / a := by field_simp
  rwa [he] at hh

/-- A nonpositive gradient value is sufficient for maximizing a weighted logarithmic sum. -/
theorem weighted_log_support {I : Type*} [Fintype I] (w a b : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hlin : ∑ i, (w i / a i) * (b i - a i) ≤ 0) :
    (∑ i, w i * Real.log (b i)) ≤ ∑ i, w i * Real.log (a i) := by
  have hbound : ∑ i, w i * (Real.log (b i) - Real.log (a i)) ≤
      ∑ i, (w i / a i) * (b i - a i) := by
    apply Finset.sum_le_sum
    intro i _
    convert mul_le_mul_of_nonneg_left (log_tangent_bound (ha i) (hb i)) (hw i) using 1
    ring
  simp only [mul_sub, Finset.sum_sub_distrib] at hbound hlin
  linarith

/-- If a positive-weight argument changes, the weighted logarithmic support is strict. -/
theorem weighted_log_support_strict {I : Type*} [Fintype I] (w a b : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hlin : ∑ i, (w i / a i) * (b i - a i) ≤ 0)
    (hne : ∃ i, 0 < w i ∧ b i ≠ a i) :
    (∑ i, w i * Real.log (b i)) < ∑ i, w i * Real.log (a i) := by
  obtain ⟨j, hwj, hj⟩ := hne
  have hbound : ∑ i, w i * (Real.log (b i) - Real.log (a i)) <
      ∑ i, (w i / a i) * (b i - a i) := by
    apply Finset.sum_lt_sum
    · intro i _
      convert mul_le_mul_of_nonneg_left (log_tangent_bound (ha i) (hb i)) (hw i) using 1
      ring
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      convert mul_lt_mul_of_pos_left (log_tangent_strict (ha j) (hb j) hj) hwj using 1
      ring
  simp only [mul_sub, Finset.sum_sub_distrib] at hbound hlin
  linarith

end Kreps.EfficiencyAndCore
