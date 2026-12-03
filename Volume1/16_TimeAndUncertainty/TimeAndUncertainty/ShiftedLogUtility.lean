/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ExchangeWelfare
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Shifted logarithmic utility and exact optimality certificates

Kreps I, Alice–Bob example, pp. 427–430. Positive shifts make the logarithmic
utility continuous on the full nonnegative consumption orthant, including zero
consumption. The logarithm tangent inequality proves global budget optimality;
first-order conditions are not assumed to be sufficient without proof.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N : Type*} [Fintype N]

/-- Weighted logarithmic utility, with an explicit positive shift for boundary consumption. -/
noncomputable def shiftedLogUtility (β : N → ℝ) (shift : ℝ) (x : N → ℝ) : ℝ :=
  ∑ n, β n * Real.log (x n + shift)

/-- The supporting price vector of the shifted logarithmic utility at a bundle. -/
noncomputable def shiftedLogGradient (β : N → ℝ) (shift : ℝ) (x : N → ℝ) : N → ℝ :=
  fun n => β n / (x n + shift)

/-- The scalar logarithm lies below its tangent at every positive reference value. -/
theorem log_tangent_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have he : x / y - 1 = (x - y) / y := by field_simp
  rwa [he] at h

/-- The finite weighted sum satisfies the exact supporting-hyperplane inequality. -/
theorem shiftedLogUtility_tangent {β : N → ℝ} (hβ : ∀ n, 0 ≤ β n)
    {shift : ℝ} {x y : N → ℝ} (hx : ∀ n, 0 < x n + shift)
    (hy : ∀ n, 0 < y n + shift) :
    shiftedLogUtility β shift x - shiftedLogUtility β shift y ≤
      shiftedLogGradient β shift y ⬝ᵥ (x - y) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun n _ =>
    mul_le_mul_of_nonneg_left (log_tangent_bound (hx n) (hy n)) (hβ n))
  calc
    shiftedLogUtility β shift x - shiftedLogUtility β shift y =
        ∑ n, β n * (Real.log (x n + shift) - Real.log (y n + shift)) := by
      simp [shiftedLogUtility, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ n, β n * ((x n + shift - (y n + shift)) / (y n + shift)) := h
    _ = shiftedLogGradient β shift y ⬝ᵥ (x - y) := by
      apply Finset.sum_congr rfl
      intro n _
      simp only [shiftedLogGradient, Pi.sub_apply]
      ring

/-- Affordability at the supporting prices implies global utility optimality. -/
theorem shiftedLogUtility_optimal {β : N → ℝ} (hβ : ∀ n, 0 ≤ β n)
    {shift : ℝ} {x y : N → ℝ} (hx : ∀ n, 0 < x n + shift)
    (hy : ∀ n, 0 < y n + shift)
    (hb : shiftedLogGradient β shift y ⬝ᵥ x ≤ shiftedLogGradient β shift y ⬝ᵥ y) :
    shiftedLogUtility β shift x ≤ shiftedLogUtility β shift y := by
  have ht := shiftedLogUtility_tangent hβ hx hy
  rw [dotProduct_sub] at ht
  linarith

/-- Strictly positive shifts make the utility continuous on the whole nonnegative orthant. -/
theorem shiftedLogUtility_continuous {β : N → ℝ} {shift : ℝ} (hs : 0 < shift) :
    ContinuousOn (shiftedLogUtility β shift) (Set.Ici 0) := by
  apply continuousOn_finsetSum
  intro n _
  apply ContinuousOn.const_mul
  apply ContinuousOn.log
  · exact (continuous_apply n).continuousOn.add continuousOn_const
  · intro x hx
    have hx0 : 0 ≤ x n := hx n
    exact (by linarith : 0 < x n + shift).ne'

/-- Nonnegative weights give nondecreasing utility on positive shifted consumption. -/
theorem shiftedLogUtility_monotone {β : N → ℝ} (hβ : ∀ n, 0 ≤ β n)
    {shift : ℝ} (hs : 0 < shift) :
    MonotoneOn (shiftedLogUtility β shift) (Set.Ici 0) := by
  intro x hx y _ hxy
  apply Finset.sum_le_sum
  intro n _
  apply mul_le_mul_of_nonneg_left _ (hβ n)
  apply Real.log_le_log
  · have hx0 : 0 ≤ x n := hx n
    linarith
  · linarith [hxy n]

/-- Positive weights make any coordinatewise increase with one strict coordinate improve utility. -/
theorem shiftedLogUtility_strict {β : N → ℝ} (hβ : ∀ n, 0 < β n)
    {shift : ℝ} (hs : 0 < shift) {x y : N → ℝ}
    (hx : ∀ n, 0 ≤ x n) (hxy : x ≤ y) {j : N} (hj : x j < y j) :
    shiftedLogUtility β shift x < shiftedLogUtility β shift y := by
  apply Finset.sum_lt_sum
  · intro n _
    apply mul_le_mul_of_nonneg_left _ (hβ n).le
    exact Real.log_le_log (by linarith [hx n]) (by linarith [hxy n])
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    apply mul_lt_mul_of_pos_left _ (hβ j)
    exact Real.log_lt_log (by linarith [hx j]) (by linarith)

omit [Fintype N] in
/-- Supporting prices are strictly positive when the utility weights and shifted bundle are. -/
theorem shiftedLogGradient_positive {β : N → ℝ} (hβ : ∀ n, 0 < β n)
    {shift : ℝ} {x : N → ℝ} (hx : ∀ n, 0 < x n + shift) :
    ∀ n, 0 < shiftedLogGradient β shift x n := fun n => div_pos (hβ n) (hx n)

end Kreps.TimeAndUncertainty
