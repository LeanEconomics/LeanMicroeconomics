/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic

/-!
# Logarithmic consumption allocation

Kreps I, Problem 7.1, pp. 162–163. Logarithmic utility is extended by negative infinity
at the boundary, so the nonnegative consumption constraint retains its endpoints.
The supporting inequality supplies global rather than merely first-order optimality.
-/

namespace Kreps.DynamicChoice

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Real-valued weighted logarithmic utility on the positive orthant. -/
noncomputable def logAllocationUtility (w x : I → ℝ) : ℝ :=
  ∑ i, w i * Real.log (x i)

/-- Its extended-real version assigns negative infinity to boundary consumption. -/
noncomputable def extendedLogUtility (w x : I → ℝ) : EReal := by
  classical
  exact if ∀ i, 0 < x i then (logAllocationUtility w x : EReal) else ⊥

omit [Fintype I] in
/-- The tangent line globally bounds the logarithm at any positive reference point. -/
theorem log_tangent_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  convert h using 1
  field_simp

/-- Utility weights proportional to consumption characterize a global budget optimum. -/
theorem logAllocation_optimal (w y : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hy : ∀ i, 0 < y i) {k : ℝ} (hk : 0 ≤ k) (hscale : ∀ i, w i = k * y i)
    (x : I → ℝ) (hx : ∀ i, 0 < x i) (hbudget : (∑ i, x i) ≤ ∑ i, y i) :
    logAllocationUtility w x ≤ logAllocationUtility w y := by
  have hsum : (∑ i, w i * (Real.log (x i) - Real.log (y i))) ≤
      ∑ i, k * (x i - y i) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (log_tangent_bound (hx i) (hy i)) (hw i)
    convert h using 1
    rw [hscale i]
    field_simp [(hy i).ne']
  have hb : k * ((∑ i, x i) - ∑ i, y i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hbudget)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  unfold logAllocationUtility
  linarith

/-- The same optimum dominates all boundary allocations as well. -/
theorem extendedLogUtility_optimal (w y : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hy : ∀ i, 0 < y i) {k : ℝ} (hk : 0 ≤ k) (hscale : ∀ i, w i = k * y i)
    (x : I → ℝ) (hbudget : (∑ i, x i) ≤ ∑ i, y i) :
    extendedLogUtility w x ≤ extendedLogUtility w y := by
  classical
  by_cases hx : ∀ i, 0 < x i
  · simpa [extendedLogUtility, hx, hy] using EReal.coe_le_coe
      (logAllocation_optimal w y hw hy hk hscale x hx hbudget)
  · simp [extendedLogUtility, hx]

end Kreps.DynamicChoice
