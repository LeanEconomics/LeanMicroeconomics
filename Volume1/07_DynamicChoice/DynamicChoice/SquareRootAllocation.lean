/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Allocating consumption with square-root utility

Kreps I, Problem 7.2, pp. 163–164. A direct sum-of-squares argument proves global
optimality, including boundary allocations, for the weighted square-root problems
that occur in commitment and later-self optimization.
-/

namespace Kreps.DynamicChoice

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Weighted square-root utility of an intertemporal consumption vector. -/
noncomputable def sqrtAllocationUtility (w x : I → ℝ) : ℝ := ∑ i, w i * Real.sqrt (x i)

/-- The candidate allocation makes consumption proportional to squared utility weights. -/
def sqrtAllocation (w : I → ℝ) (k : ℝ) : I → ℝ := fun i => (k * w i) ^ 2

omit [Fintype I] in
/-- The candidate is feasible on the nonnegative orthant. -/
theorem sqrtAllocation_nonneg (w : I → ℝ) (k : ℝ) (i : I) :
    0 ≤ sqrtAllocation w k i := sq_nonneg _

omit [Fintype I] in
/-- The square-root identity at the candidate. -/
theorem sqrtAllocation_sqrt (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {k : ℝ} (hk : 0 ≤ k)
    (i : I) : Real.sqrt (sqrtAllocation w k i) = k * w i := by
  rw [sqrtAllocation, Real.sqrt_sq (mul_nonneg hk (hw i))]

/-- Total expenditure at the candidate allocation. -/
theorem sqrtAllocation_budget (w : I → ℝ) (k : ℝ) :
    (∑ i, sqrtAllocation w k i) = k ^ 2 * ∑ i, (w i) ^ 2 := by
  simp [sqrtAllocation, mul_pow, Finset.mul_sum]

/-- Utility at the candidate is the scale times the sum of squared weights. -/
theorem sqrtAllocation_utility (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {k : ℝ} (hk : 0 ≤ k) :
    sqrtAllocationUtility w (sqrtAllocation w k) = k * ∑ i, (w i) ^ 2 := by
  simp only [sqrtAllocationUtility, sqrtAllocation_sqrt w hw hk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- A global bound follows from a sum of nonnegative squared deviations. -/
theorem sqrtAllocation_support (w x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (k : ℝ) :
    2 * k * sqrtAllocationUtility w x ≤ (∑ i, x i) + k ^ 2 * ∑ i, (w i) ^ 2 := by
  have hsum : (∑ i, 2 * k * (w i * Real.sqrt (x i))) ≤
      ∑ i, (x i + k ^ 2 * (w i) ^ 2) := by
    apply Finset.sum_le_sum
    intro i hi
    have hs := sq_nonneg (Real.sqrt (x i) - k * w i)
    have hr := Real.sq_sqrt (hx i)
    nlinarith
  simpa [sqrtAllocationUtility, Finset.sum_add_distrib, Finset.mul_sum] using hsum

/-- Global optimality among every nonnegative allocation within the budget. -/
theorem sqrtAllocation_optimal (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {k : ℝ} (hk : 0 < k)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hbudget : (∑ i, x i) ≤ ∑ i, sqrtAllocation w k i) :
    sqrtAllocationUtility w x ≤ sqrtAllocationUtility w (sqrtAllocation w k) := by
  have hs := sqrtAllocation_support w x hx k
  rw [sqrtAllocation_budget] at hbudget
  rw [sqrtAllocation_utility w hw hk.le]
  nlinarith

/-- Strict optimality when the alternative differs from the candidate in any coordinate. -/
theorem sqrtAllocation_strict_optimal (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {k : ℝ} (hk : 0 < k) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hbudget : (∑ i, x i) ≤ ∑ i, sqrtAllocation w k i) (hne : x ≠ sqrtAllocation w k) :
    sqrtAllocationUtility w x < sqrtAllocationUtility w (sqrtAllocation w k) := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hroot : Real.sqrt (x j) - k * w j ≠ 0 := by
    intro he
    have he' : Real.sqrt (x j) = k * w j := sub_eq_zero.mp he
    have hr := Real.sq_sqrt (hx j)
    rw [he'] at hr
    exact hj hr.symm
  have hsum : (∑ i, 2 * k * (w i * Real.sqrt (x i))) <
      ∑ i, (x i + k ^ 2 * (w i) ^ 2) := by
    apply Finset.sum_lt_sum
    · intro i hi
      have hs := sq_nonneg (Real.sqrt (x i) - k * w i)
      have hr := Real.sq_sqrt (hx i)
      nlinarith
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      have hs := sq_pos_of_ne_zero hroot
      have hr := Real.sq_sqrt (hx j)
      nlinarith
  have hs : 2 * k * sqrtAllocationUtility w x <
      (∑ i, x i) + k ^ 2 * ∑ i, (w i) ^ 2 := by
    simpa [sqrtAllocationUtility, Finset.sum_add_distrib, Finset.mul_sum] using hsum
  rw [sqrtAllocation_budget] at hbudget
  rw [sqrtAllocation_utility w hw hk.le]
  nlinarith

end Kreps.DynamicChoice
