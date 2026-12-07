/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.InnerRadius
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Why the scalar inner radius needs an infimum convention

Definition 13.9, p. 320, calls the radius a smallest scalar for arbitrary subsets.
In the Euclidean plane, the strict exterior of the unit disk has radius one, but
one is not a radius certificate. The complex plane here carries its usual Euclidean norm.
-/

namespace Kreps.Aggregation

open scoped RealInnerProductSpace NNReal ENNReal

/-- The strict exterior of the Euclidean unit disk, used to test attainment in
Definition 13.9. This example is not an additional hypothesis on the book's sets. -/
def unitDiskExterior : Set ℂ := {z | 1 < ‖z‖}

/-- Every planar vector has a perpendicular vector of any prescribed nonnegative length. -/
theorem exists_perpendicular_norm (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ v : ℂ, inner ℝ x v = 0 ∧ ‖v‖ = r := by
  by_cases hx : x = 0
  · subst x
    exact ⟨(r : ℂ), by simp, by simp [abs_of_nonneg hr]⟩
  refine ⟨(r / ‖x‖) • (Complex.I * x), ?_, ?_⟩
  · rw [real_inner_smul_right, Complex.inner]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr (norm_nonneg x)),
      norm_mul, Complex.norm_I, one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

/-- Every planar point is a midpoint of two points outside the unit disk at distance
exactly `r`, for every `r > 1`. -/
theorem mem_convexHull_exterior_closedBall (x : ℂ) {r : ℝ} (hr : 1 < r) :
    x ∈ convexHull ℝ (unitDiskExterior ∩ Metric.closedBall x r) := by
  obtain ⟨v, hinner, hv⟩ := exists_perpendicular_norm x (by linarith : 0 ≤ r)
  have hp : x + v ∈ unitDiskExterior := by
    have h := norm_add_sq_real x v
    rw [hinner, hv] at h
    change 1 < ‖x + v‖
    nlinarith [sq_nonneg ‖x‖, norm_nonneg (x + v)]
  have hm : x - v ∈ unitDiskExterior := by
    have h := norm_sub_sq_real x v
    rw [hinner, hv] at h
    change 1 < ‖x - v‖
    nlinarith [sq_nonneg ‖x‖, norm_nonneg (x - v)]
  have hpc : x + v ∈ Metric.closedBall x r := by
    simp [Metric.mem_closedBall, dist_eq_norm, hv]
  have hmc : x - v ∈ Metric.closedBall x r := by
    simp [Metric.mem_closedBall, hv]
  have heq : (1 / 2 : ℝ) • (x + v) + (1 / 2 : ℝ) • (x - v) = x := by module
  have hpp : x + v ∈ convexHull ℝ (unitDiskExterior ∩ Metric.closedBall x r) :=
    subset_convexHull ℝ _ ⟨hp, hpc⟩
  have hmm : x - v ∈ convexHull ℝ (unitDiskExterior ∩ Metric.closedBall x r) :=
    subset_convexHull ℝ _ ⟨hm, hmc⟩
  have hmid := (convex_convexHull ℝ (unitDiskExterior ∩ Metric.closedBall x r))
    hpp hmm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa only [heq] using hmid

/-- The convex hull of the strict exterior of the unit disk is the whole plane. -/
theorem convexHull_unitDiskExterior : convexHull ℝ unitDiskExterior = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact convexHull_mono Set.inter_subset_left
    (mem_convexHull_exterior_closedBall x (by norm_num : (1 : ℝ) < 2))

/-- Exactly the radii strictly greater than one certify the strict disk exterior.
Consequently the word "smallest" in Definition 13.9 needs qualification. -/
theorem innerRadiusBound_unitDiskExterior_iff (r : ℝ) :
    InnerRadiusBound unitDiskExterior r ↔ 1 < r := by
  constructor
  · intro h
    by_contra hr
    have hr' : r ≤ 1 := le_of_not_gt hr
    have hempty : unitDiskExterior ∩ Metric.closedBall (0 : ℂ) r = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hxr⟩
      have hnorm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hxr
      exact (not_lt_of_ge (hnorm.trans hr')) hx
    have hz := h 0 (by rw [convexHull_unitDiskExterior]; trivial)
    simp [hempty] at hz
  · intro hr x _
    exact mem_convexHull_exterior_closedBall x hr

/-- The strict disk exterior has scalar inner radius one, although that radius is
not attained by any convex-combination certificate. -/
theorem innerRadius_unitDiskExterior : innerRadius unitDiskExterior = 1 := by
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hεr : 0 < (ε : ℝ) := by exact_mod_cast hε
    have h := innerRadius_le_of_bound (by positivity : 0 ≤ (1 : ℝ) + ε)
      ((innerRadiusBound_unitDiskExterior_iff _).mpr (by linarith : 1 < (1 : ℝ) + ε))
    simpa [ENNReal.ofReal_add, ε.coe_nonneg] using h
  · unfold innerRadius
    refine le_iInf fun r => le_iInf fun hr => ?_
    have h := ((innerRadiusBound_unitDiskExterior_iff r).mp hr).le
    exact_mod_cast h

/-- A concrete Euclidean counterexample to unconditional attainment in Definition 13.9. -/
theorem innerRadius_not_always_attained :
    innerRadius unitDiskExterior = 1 ∧ ¬ InnerRadiusBound unitDiskExterior 1 :=
  ⟨innerRadius_unitDiskExterior, by rw [innerRadiusBound_unitDiskExterior_iff]; exact lt_irrefl 1⟩

end Kreps.Aggregation
