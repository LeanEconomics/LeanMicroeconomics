/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Expenditure.JacksonRecovery

/-!
Attributed whole-file copy of
Volume1/10_ExpenditureMinimization/ExpenditureMinimization/ParabolicContours.lean
at repository commit `4a61aad692da2decc5d152311cadac5ecca7b898`.

# Global minimization on parabolic contours

Supporting mathematics for the literal Figure 10.2 construction (Kreps I, pp. 251–252).
Square completion gives the constrained minimizer and its exact expenditure, including
corner solutions. The minimum stays strictly left of a positive horizontal intercept.
-/

namespace Kreps.ClassicDemandTheory.Expenditure
open ClassicalDemand ConsumerChoice Filter Topology

/-- Nonnegative minimizer of a strictly convex quadratic cost. -/
noncomputable def QuadraticInput (a p d : ℝ) : ℝ := max 0 (a - p / (2 * d))

/-- Completing the square gives the global constrained quadratic minimum. -/
theorem quadraticInput_minimizes {a p d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    p * QuadraticInput a p d + d * (a - QuadraticInput a p d) ^ 2 ≤
      p * t + d * (a - t) ^ 2 := by
  let b := a - p / (2 * d)
  have hb : 2 * d * b = 2 * d * a - p := by
    dsimp [b]
    field_simp
  by_cases hb0 : b ≤ 0
  · have hz : QuadraticInput a p d = 0 := max_eq_left hb0
    rw [hz]
    have hlin : 0 ≤ p - 2 * d * a := by nlinarith
    nlinarith [mul_nonneg hd.le (sq_nonneg t), mul_nonneg hlin ht]
  · have hz : QuadraticInput a p d = b := max_eq_right (le_of_not_ge hb0)
    rw [hz]
    have he := congrArg (fun r : ℝ => r * (t - b)) hb
    nlinarith [mul_nonneg hd.le (sq_nonneg (t - b))]

/-- The quadratic minimizer is between zero and the contour's horizontal intercept. -/
theorem quadraticInput_bounds {a p d : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hd : 0 < d) :
    0 ≤ QuadraticInput a p d ∧ QuadraticInput a p d ≤ a := by
  refine ⟨le_max_left _ _, max_le ha ?_⟩
  exact sub_le_self _ (div_pos hp (mul_pos (by norm_num) hd)).le

/-- At a positive intercept every optimum has strictly positive vertical consumption. -/
theorem quadraticInput_lt_intercept {a p d : ℝ} (ha : 0 < a) (hp : 0 < p) (hd : 0 < d) :
    QuadraticInput a p d < a :=
  max_lt_iff.mpr ⟨ha, sub_lt_self _ (div_pos hp (mul_pos (by norm_num) hd))⟩

/-- The parabolic upper contour used to realize Figure 10.2. -/
noncomputable def QuadraticContourUtility (a c : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  x 1 - c * (max (a - x 0) 0) ^ 2

/-- The parabolic contour has an explicitly attained minimizing bundle. -/
noncomputable def QuadraticBundle (a c : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let z := QuadraticInput a (p 0) (c * p 1)
  ![z, c * (a - z) ^ 2]

/-- Global cost minimization on each parabolic contour. -/
theorem quadraticBundle_minimizes {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    QuadraticBundle a c p ∈ HicksianDemand (QuadraticContourUtility a c) p 0 := by
  let z := QuadraticInput a (p 0) (c * p 1)
  have hd : 0 < c * p 1 := mul_pos hc (hp 1)
  obtain ⟨hz0, hza⟩ := quadraticInput_bounds ha (hp 0) hd
  have hfeas : QuadraticBundle a c p ∈ empConstraintSet (QuadraticContourUtility a c) 0 := by
    constructor
    · intro i
      fin_cases i
      · exact hz0
      · exact mul_nonneg hc.le (sq_nonneg _)
    · simp only [QuadraticContourUtility, QuadraticBundle, Matrix.cons_val_zero,
        Matrix.cons_val_one, max_eq_left (sub_nonneg.mpr hza), sub_self, le_refl]
  refine ⟨hfeas, fun x hx => ?_⟩
  let t := min (x 0) a
  have ht0 : 0 ≤ t := le_min (hx.1 0) ha
  have hta : t ≤ a := min_le_right _ _
  have htx : t ≤ x 0 := min_le_left _ _
  have hm : max (a - x 0) 0 = a - t := by
    dsimp [t]
    by_cases h : x 0 ≤ a
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    · rw [min_eq_right (le_of_not_ge h), sub_self,
        max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have hxy : c * (a - t) ^ 2 ≤ x 1 := by
    have h := hx.2
    change 0 ≤ x 1 - c * (max (a - x 0) 0) ^ 2 at h
    rw [hm] at h
    linarith
  have hmin := quadraticInput_minimizes (a := a) (p := p 0) hd ht0
  have hcost : p 0 * t + (c * p 1) * (a - t) ^ 2 ≤ p 0 * x 0 + p 1 * x 1 := by
    have h₀ := mul_le_mul_of_nonneg_left htx (hp 0).le
    have h₁ := mul_le_mul_of_nonneg_left hxy (hp 1).le
    nlinarith
  change p ⬝ᵥ ![z, c * (a - z) ^ 2] ≤ p ⬝ᵥ x
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp [z]
  nlinarith

/-- The explicit continuous value formula for parabolic expenditure. -/
theorem quadratic_expenditure_formula {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    {p : Fin 2 → ℝ} (hp : StrictlyPositive p) :
    expenditure (QuadraticContourUtility a c) p 0 =
      p 0 * QuadraticInput a (p 0) (c * p 1) +
        p 1 * c * (a - QuadraticInput a (p 0) (c * p 1)) ^ 2 := by
  have h := expenditure_eq_of_mem (quadraticBundle_minimizes ha hc hp)
  simpa only [QuadraticBundle, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc] using h

end Kreps.ClassicDemandTheory.Expenditure
