/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ExponentialUtility
import GeneralEquilibrium.UnitEdgeworthBox

/-!
# A corner and an interior efficient division in the same economy

Kreps I, Problem 14.1(a), second question, p. 355. The answer is yes. The explicit
negative-exponential preferences below are globally continuous, strictly increasing,
and strictly concave. Both the southeast corner and the interior division located
at `(log 2 / 3, log 2 / 3)` in the unit box are globally Pareto efficient.
-/

namespace Kreps.GeneralEquilibrium

/-- A small positive curvature parameter with an exact exponential value. -/
noncomputable def mixedCurvature : ℝ := Real.log (21 / 20)

/-- The curvature is positive and its exponential is exactly `21/20`. -/
theorem mixedCurvature_properties : 0 < mixedCurvature ∧ Real.exp mixedCurvature = 21 / 20 :=
  ⟨Real.log_pos (by norm_num), Real.exp_log (by norm_num)⟩

/-- Nonhomothetic exponential utilities for the mixed boundary/interior example. -/
noncomputable def mixedBoxUtility (h : Fin 2) : (Fin 2 → ℝ) → ℝ :=
  if h = 0 then twoExpUtility ![1, 0] ![2, 2] 1
  else twoExpUtility ![mixedCurvature, 0] ![0, mixedCurvature] (1 / 2)

/-- The feature rows distinguish bundles, giving both consumers strictly concave utility. -/
theorem mixedBox_strictConcave (h : Fin 2) :
    StrictConcaveOn ℝ Set.univ (mixedBoxUtility h) := by
  have he := mixedCurvature_properties.1
  fin_cases h
  · apply twoExpUtility_strictConcave _ _ (by norm_num : (0 : ℝ) < 1)
    intro x y h0 h1
    norm_num [dotProduct, Fin.sum_univ_two] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · change x 1 = y 1
      linarith
  · apply twoExpUtility_strictConcave _ _ (by norm_num : (0 : ℝ) < 1 / 2)
    intro x y h0 h1
    norm_num [dotProduct, Fin.sum_univ_two] at h0 h1
    funext i
    fin_cases i
    · exact h0.resolve_right he.ne'
    · exact h1.resolve_right he.ne'

/-- The mixed example's utilities are strictly increasing in the bundle order. -/
theorem mixedBox_strictMono (h : Fin 2) : StrictMono (mixedBoxUtility h) := by
  have he := mixedCurvature_properties.1
  fin_cases h <;> apply twoExpUtility_strictMono
  all_goals norm_num
  all_goals first | exact he.le | exact he

/-- The mixed example's utilities are continuous, including the boundary of the orthant. -/
theorem mixedBox_continuous (h : Fin 2) : Continuous (mixedBoxUtility h) := by
  fin_cases h <;> exact twoExpUtility_continuous _ _ _

/-- Alice's two-coordinate supporting gradient. -/
noncomputable def mixedGradientA (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-x 0) + 2 * Real.exp (-(2 * x 0 + 2 * x 1)),
    2 * Real.exp (-(2 * x 0 + 2 * x 1))]

/-- Bob's two-coordinate supporting gradient. -/
noncomputable def mixedGradientB (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![mixedCurvature * Real.exp (-(mixedCurvature * x 0)),
    (mixedCurvature / 2) * Real.exp (-(mixedCurvature * x 1))]

/-- Alice's displayed gradient gives a global supporting inequality. -/
theorem mixed_support_A (x y : Fin 2 → ℝ) :
    mixedBoxUtility 0 y - mixedBoxUtility 0 x ≤ mixedGradientA x ⬝ᵥ (y - x) := by
  have hh := twoExpUtility_support (![1, 0] : Fin 2 → ℝ) ![2, 2] zero_le_one x y
  norm_num [mixedBoxUtility, twoExpUtility, mixedGradientA, dotProduct,
    Fin.sum_univ_two] at hh ⊢
  nlinarith

/-- Bob's displayed gradient gives a global supporting inequality. -/
theorem mixed_support_B (x y : Fin 2 → ℝ) :
    mixedBoxUtility 1 y - mixedBoxUtility 1 x ≤ mixedGradientB x ⬝ᵥ (y - x) := by
  have hh := twoExpUtility_support (![mixedCurvature, 0] : Fin 2 → ℝ)
    ![0, mixedCurvature] (show (0 : ℝ) ≤ 1 / 2 by norm_num) x y
  norm_num [mixedBoxUtility, twoExpUtility, mixedGradientB, dotProduct,
    Fin.sum_univ_two] at hh ⊢
  nlinarith

/-- A simple exact exponential bound used in the corner's supporting-price comparison. -/
theorem exp_one_gt_nine_quarters : (9 / 4 : ℝ) < Real.exp 1 := by
  have hh := Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  have he : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]
    norm_num
  rw [he]
  nlinarith [Real.exp_pos (1 / 2)]

/-- At the southeast corner Alice's gradient ratio is greater than `21/10`. -/
theorem mixed_corner_gradient_A :
    (21 / 10 : ℝ) * mixedGradientA ![1, 0] 1 ≤ mixedGradientA ![1, 0] 0 := by
  have he : Real.exp 1 * Real.exp (-2) = Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  have hh := mul_le_mul_of_nonneg_right exp_one_gt_nine_quarters.le (Real.exp_pos (-2)).le
  norm_num [mixedGradientA]
  nlinarith [Real.exp_pos (-2)]

/-- Bob's gradient ratio at the southeast corner is exactly `21/10`. -/
theorem mixed_corner_gradient_B :
    mixedGradientB ![0, 1] 0 = (21 / 10 : ℝ) * mixedGradientB ![0, 1] 1 := by
  have he := Real.exp_add mixedCurvature (-mixedCurvature)
  rw [add_neg_cancel, Real.exp_zero, mixedCurvature_properties.2] at he
  norm_num [mixedGradientB]
  nlinarith [congrArg (fun r : ℝ => mixedCurvature * r) he]

/-- The southeast corner is efficient even though the same economy also has an interior
efficient division. -/
theorem mixedBox_corner_efficient :
    ExchangeEfficient (unitBoxEconomy mixedBoxUtility) (unitBoxAllocation ![1, 0]) := by
  have he := mixedCurvature_properties.1
  have hb : 0 ≤ mixedGradientB ![0, 1] 1 := by
    dsimp [mixedGradientB]
    positivity
  apply unitBox_corner_of_support (g0 := mixedGradientA ![1, 0])
    (g1 := mixedGradientB ![0, 1]) (by dsimp [mixedGradientA]; positivity)
    (by simpa [mixedGradientB] using he) hb
  · rw [mixed_corner_gradient_B]
    have hh := mul_le_mul_of_nonneg_left mixed_corner_gradient_A hb
    nlinarith
  · intro y _
    simpa [dotProduct, Fin.sum_univ_two] using mixed_support_A ![1, 0] y
  · intro y _
    simpa [dotProduct, Fin.sum_univ_two] using mixed_support_B ![0, 1] y

/-- The first consumer's diagonal coordinate at the explicit interior efficient division. -/
noncomputable def mixedInteriorCoordinate : ℝ := Real.log 2 / 3

/-- The coordinate is strictly inside the box and has the required exponential identity. -/
theorem mixedInterior_properties : 0 < mixedInteriorCoordinate ∧ mixedInteriorCoordinate < 1 ∧
    Real.exp (3 * mixedInteriorCoordinate) = 2 := by
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log 2 < 3 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  refine ⟨by dsimp [mixedInteriorCoordinate]; positivity,
    by dsimp [mixedInteriorCoordinate]; linarith, ?_⟩
  have he : 3 * mixedInteriorCoordinate = Real.log 2 := by dsimp [mixedInteriorCoordinate]; ring
  rw [he, Real.exp_log (by norm_num)]

/-- Alice's gradient ratio at the interior division is exactly two. -/
theorem mixedInterior_gradient_A :
    mixedGradientA (fun _ => mixedInteriorCoordinate) 0 =
      2 * mixedGradientA (fun _ => mixedInteriorCoordinate) 1 := by
  have he : Real.exp (-mixedInteriorCoordinate) =
      2 * Real.exp (-(2 * mixedInteriorCoordinate + 2 * mixedInteriorCoordinate)) := by
    calc
      _ = Real.exp (3 * mixedInteriorCoordinate +
          -(2 * mixedInteriorCoordinate + 2 * mixedInteriorCoordinate)) := by
        congr 1
        ring
      _ = Real.exp (3 * mixedInteriorCoordinate) *
          Real.exp (-(2 * mixedInteriorCoordinate + 2 * mixedInteriorCoordinate)) :=
        Real.exp_add _ _
      _ = _ := by rw [mixedInterior_properties.2.2]
  dsimp [mixedGradientA]
  linarith

/-- Bob's gradient ratio at any equal-coordinate bundle is exactly two. -/
theorem mixedInterior_gradient_B :
    mixedGradientB (fun _ => 1 - mixedInteriorCoordinate) 0 =
      2 * mixedGradientB (fun _ => 1 - mixedInteriorCoordinate) 1 := by
  dsimp [mixedGradientB]
  ring

/-- The explicit diagonal division is globally efficient and gives both consumers both goods. -/
theorem mixedBox_interior_efficient :
    ExchangeEfficient (unitBoxEconomy mixedBoxUtility)
      (unitBoxAllocation (fun _ => mixedInteriorCoordinate)) := by
  let q : Fin 2 → ℝ := fun _ => mixedInteriorCoordinate
  let g0 := mixedGradientA q
  let g1 := mixedGradientB (fun i => 1 - q i)
  have hg0 : 0 < g0 1 := by dsimp [g0, mixedGradientA]; positivity
  have hg1 : ∀ i, 0 < g1 i := by
    have he := mixedCurvature_properties.1
    intro i
    fin_cases i <;> dsimp [g1, mixedGradientB] <;> positivity
  let a := g1 1 / g0 1
  have ha : 0 < a := div_pos (hg1 1) hg0
  have he1 : a * g0 1 = g1 1 := div_mul_cancel₀ _ hg0.ne'
  have he0 : a * g0 0 = g1 0 := by
    have h0 := mixedInterior_gradient_A
    have h1 := mixedInterior_gradient_B
    change g0 0 = 2 * g0 1 at h0
    change g1 0 = 2 * g1 1 at h1
    rw [h0, h1]
    nlinarith
  apply unitBox_efficiency_of_common_support ha
    (q := q) (p := g1)
    ⟨fun _ => mixedInterior_properties.1.le, fun _ => mixedInterior_properties.2.1.le⟩
    (fun i => (hg1 i).le)
  · intro y _
    have hh := mul_le_mul_of_nonneg_left (mixed_support_A q y) ha.le
    have heq : a * (mixedGradientA q ⬝ᵥ (y - q)) = g1 ⬝ᵥ (y - q) := by
      change a * (g0 ⬝ᵥ (y - q)) = _
      simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply]
      linear_combination (y 0 - q 0) * he0 + (y 1 - q 1) * he1
    rwa [heq] at hh
  · intro y _
    exact mixed_support_B (fun i => 1 - q i) y

/-- **Problem 14.1(a), second question:** strictly increasing, strictly convex preferences
can have both the southeast corner and a fully interior Pareto-efficient division. -/
theorem problem_14_1a_mixed :
    (∀ h, Continuous (mixedBoxUtility h) ∧ StrictMono (mixedBoxUtility h) ∧
      StrictConcaveOn ℝ Set.univ (mixedBoxUtility h)) ∧
    ExchangeEfficient (unitBoxEconomy mixedBoxUtility) (unitBoxAllocation ![1, 0]) ∧
    ∃ q : Fin 2 → ℝ, (∀ i, 0 < q i ∧ q i < 1) ∧
      ExchangeEfficient (unitBoxEconomy mixedBoxUtility) (unitBoxAllocation q) :=
  ⟨fun h => ⟨mixedBox_continuous h, mixedBox_strictMono h, mixedBox_strictConcave h⟩,
    mixedBox_corner_efficient, fun _ => mixedInteriorCoordinate,
    (fun _ => ⟨mixedInterior_properties.1, mixedInterior_properties.2.1⟩),
    mixedBox_interior_efficient⟩

end Kreps.GeneralEquilibrium
