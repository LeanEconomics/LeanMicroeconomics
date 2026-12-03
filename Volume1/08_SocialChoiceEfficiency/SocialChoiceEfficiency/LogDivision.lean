/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.UtilityPossibilities
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The literal logarithmic resource-division problem

Kreps I, Problem 8.11 and Figure 8.4, p. 196. The maximizing allocation gives
person 1 `(20/3, 120/11)` and person 2 `(25/3, 100/11)`. A global logarithm bound
proves optimality over every positive allocation satisfying the two resource
inequalities. No numerical approximation to logarithms is used.
-/

namespace Kreps.SocialChoiceEfficiency

/-- Person 1's utility in the printed example. -/
noncomputable def LogDivisionUtility1 (x₁ x₂ : ℝ) : ℝ :=
  6 + (2 / 5) * Real.log x₁ + (3 / 5) * Real.log x₂

/-- Person 2's utility in the printed example. -/
noncomputable def LogDivisionUtility2 (y₁ y₂ : ℝ) : ℝ :=
  8 + Real.log y₁ + Real.log y₂

/-- The printed welfare functional gives twice the worse utility plus the better one. -/
noncomputable def TwiceMinimumWelfare (u v : ℝ) : ℝ := 2 * min u v + max u v

/-- A global logarithm tangent inequality on strictly positive consumption. -/
theorem log_division_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y - Real.log x ≤ y / x - 1 := by
  rw [← Real.log_div (ne_of_gt hy) (ne_of_gt hx)]
  exact Real.log_le_sub_one_of_pos (div_pos hy hx)

/-- The printed functional never exceeds the weighted utility with weights `(2,1)`. -/
theorem twiceMinimum_le_weighted (u v : ℝ) : TwiceMinimumWelfare u v ≤ 2 * u + v := by
  unfold TwiceMinimumWelfare
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    linarith

/-- Person 1 is the worse-off person at the proposed division, by exact logarithm bounds. -/
theorem log_division_candidate_order :
    LogDivisionUtility1 (20 / 3) (120 / 11) ≤ LogDivisionUtility2 (25 / 3) (100 / 11) := by
  have h₁ : Real.log (20 / 3 : ℝ) ≤ Real.log (120 / 11 : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h₂ : 0 ≤ Real.log (25 / 3 : ℝ) := Real.log_nonneg (by norm_num)
  have h₃ := log_division_tangent (x := (100 / 11 : ℝ)) (y := 120 / 11)
    (by norm_num) (by norm_num)
  norm_num at h₃
  unfold LogDivisionUtility1 LogDivisionUtility2
  linarith

/-- The proposed allocation globally maximizes the supporting weighted utility. -/
theorem log_division_weighted_maximum {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (h₁ : x₁ + y₁ ≤ 15) (h₂ : x₂ + y₂ ≤ 20) :
    2 * LogDivisionUtility1 x₁ x₂ + LogDivisionUtility2 y₁ y₂ ≤
      2 * LogDivisionUtility1 (20 / 3) (120 / 11) +
        LogDivisionUtility2 (25 / 3) (100 / 11) := by
  have ha := log_division_tangent (x := (20 / 3 : ℝ)) (by norm_num) hx₁
  have hb := log_division_tangent (x := (120 / 11 : ℝ)) (by norm_num) hx₂
  have hc := log_division_tangent (x := (25 / 3 : ℝ)) (by norm_num) hy₁
  have hd := log_division_tangent (x := (100 / 11 : ℝ)) (by norm_num) hy₂
  norm_num at ha hb hc hd
  unfold LogDivisionUtility1 LogDivisionUtility2
  linarith

/-- **Problem 8.11**, the explicit feasible division maximizes the printed social functional. -/
theorem problem_8_11 :
    (0 : ℝ) < 20 / 3 ∧ (0 : ℝ) < 120 / 11 ∧
      (0 : ℝ) < 25 / 3 ∧ (0 : ℝ) < 100 / 11 ∧
      (20 / 3 : ℝ) + 25 / 3 = 15 ∧ (120 / 11 : ℝ) + 100 / 11 = 20 ∧
      ∀ x₁ x₂ y₁ y₂ : ℝ, 0 < x₁ → 0 < x₂ → 0 < y₁ → 0 < y₂ →
        x₁ + y₁ ≤ 15 → x₂ + y₂ ≤ 20 →
        TwiceMinimumWelfare (LogDivisionUtility1 x₁ x₂) (LogDivisionUtility2 y₁ y₂) ≤
          TwiceMinimumWelfare (LogDivisionUtility1 (20 / 3) (120 / 11))
            (LogDivisionUtility2 (25 / 3) (100 / 11)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ h₁ h₂
  have he : TwiceMinimumWelfare (LogDivisionUtility1 (20 / 3) (120 / 11))
      (LogDivisionUtility2 (25 / 3) (100 / 11)) =
      2 * LogDivisionUtility1 (20 / 3) (120 / 11) +
        LogDivisionUtility2 (25 / 3) (100 / 11) := by
    rw [TwiceMinimumWelfare, min_eq_left log_division_candidate_order,
      max_eq_right log_division_candidate_order]
  rw [he]
  exact (twiceMinimum_le_weighted _ _).trans
    (log_division_weighted_maximum hx₁ hx₂ hy₁ hy₂ h₁ h₂)

end Kreps.SocialChoiceEfficiency
