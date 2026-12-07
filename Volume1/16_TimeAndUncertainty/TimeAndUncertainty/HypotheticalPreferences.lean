/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ExchangeWelfare
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Preferences depending on a hypothetical consumption plan

Kreps I, pp. 401–402. Coordinates are exactly `(c₀,w₀,c₁₁,w₁₁,c₁₂,w₁₂)`.
The literal utility is continuous and increasing, but the marginal utility of corn
in the realized state depends on planned corn consumption in the unrealized state.
The derivative formulas retain the necessary positive-corn boundary condition.
-/

namespace Kreps.TimeAndUncertainty

/-- The weighted corn aggregate in the literal six-coordinate utility on p. 401. -/
noncomputable def hypotheticalCorn (x : Fin 6 → ℝ) : ℝ := x 0 + x 2 / 2 + x 4 / 2

/-- The weighted wheat aggregate in the literal six-coordinate utility on p. 401. -/
noncomputable def hypotheticalWheat (x : Fin 6 → ℝ) : ℝ := x 1 + x 3 / 2 + x 5 / 2

/-- The book's exact nonseparable preference example. -/
noncomputable def hypotheticalUtility (x : Fin 6 → ℝ) : ℝ :=
  Real.sqrt (hypotheticalCorn x) + hypotheticalWheat x

/-- The literal utility is continuous, including at the zero-corn boundary. -/
theorem hypotheticalUtility_continuous : Continuous hypotheticalUtility := by
  unfold hypotheticalUtility hypotheticalCorn hypotheticalWheat
  fun_prop

/-- Increasing any consumption coordinate cannot reduce the literal utility. -/
theorem hypotheticalUtility_monotone : Monotone hypotheticalUtility := by
  intro x y hxy
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    dsimp [hypotheticalCorn]
    linarith [hxy 0, hxy 2, hxy 4]
  · dsimp [hypotheticalWheat]
    linarith [hxy 1, hxy 3, hxy 5]

/-- The literal utility is strictly increasing on its nonnegative consumption domain. -/
theorem hypotheticalUtility_strictMono : StrictMonoOn hypotheticalUtility (Set.Ici 0) := by
  intro x hx y _ hxy
  have hC : hypotheticalCorn x ≤ hypotheticalCorn y := by
    dsimp [hypotheticalCorn]
    linarith [hxy.le 0, hxy.le 2, hxy.le 4]
  have hW : hypotheticalWheat x ≤ hypotheticalWheat y := by
    dsimp [hypotheticalWheat]
    linarith [hxy.le 1, hxy.le 3, hxy.le 5]
  have hxpos : ∀ i, 0 ≤ x i := hx
  have hxC : 0 ≤ hypotheticalCorn x := by
    dsimp [hypotheticalCorn]
    linarith [hxpos 0, hxpos 2, hxpos 4]
  rcases hC.lt_or_eq with hC | hC
  · exact add_lt_add_of_lt_of_le (Real.sqrt_lt_sqrt hxC hC) hW
  · have hW' : hypotheticalWheat x < hypotheticalWheat y := by
      apply lt_of_le_of_ne hW
      intro he
      have heq : x = y := by
        funext i
        dsimp [hypotheticalCorn] at hC
        dsimp [hypotheticalWheat] at he
        have h0 := hxy.le 0
        have h1 := hxy.le 1
        have h2 := hxy.le 2
        have h3 := hxy.le 3
        have h4 := hxy.le 4
        have h5 := hxy.le 5
        fin_cases i <;> dsimp at * <;> linarith
      exact (ne_of_lt hxy) heq
    unfold hypotheticalUtility
    rw [hC]
    exact add_lt_add_right hW' _

/-- The literal utility is concave on the nonnegative six-good consumption space. -/
theorem hypotheticalUtility_concave : ConcaveOn ℝ (Set.Ici 0) hypotheticalUtility := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxpos : ∀ i, 0 ≤ x i := hx
  have hypos : ∀ i, 0 ≤ y i := hy
  have hxC : 0 ≤ hypotheticalCorn x := by
    dsimp [hypotheticalCorn]
    linarith [hxpos 0, hxpos 2, hxpos 4]
  have hyC : 0 ≤ hypotheticalCorn y := by
    dsimp [hypotheticalCorn]
    linarith [hypos 0, hypos 2, hypos 4]
  have hs := Real.strictConcaveOn_sqrt.concaveOn.2 hxC hyC ha hb hab
  have hC : hypotheticalCorn (a • x + b • y) =
      a * hypotheticalCorn x + b * hypotheticalCorn y := by
    simp only [hypotheticalCorn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hW : hypotheticalWheat (a • x + b • y) =
      a * hypotheticalWheat x + b * hypotheticalWheat y := by
    simp only [hypotheticalWheat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hypotheticalUtility, hC, hW, smul_eq_mul]
  simp only [smul_eq_mul] at hs
  nlinarith

/-- Marginal utility of realized-state corn is the printed inverse-square-root expression. -/
theorem hypothetical_corn_derivative (c₀ w₀ c₁₁ w₁₁ c₁₂ w₁₂ : ℝ)
    (hc : 0 < c₀ + c₁₁ / 2 + c₁₂ / 2) :
    HasDerivAt (fun c => hypotheticalUtility ![c₀, w₀, c, w₁₁, c₁₂, w₁₂])
      (1 / (4 * Real.sqrt (c₀ + c₁₁ / 2 + c₁₂ / 2))) c₁₁ := by
  have hl : HasDerivAt (fun c => c₀ + c / 2 + c₁₂ / 2) (1 / 2) c₁₁ :=
    (((hasDerivAt_id c₁₁).div_const 2).const_add c₀).add_const (c₁₂ / 2)
  have hs := HasDerivAt.sqrt hl hc.ne'
  have hf : HasDerivAt
      (fun c => Real.sqrt (c₀ + c / 2 + c₁₂ / 2) + (w₀ + w₁₁ / 2 + w₁₂ / 2))
      ((1 / 2) / (2 * Real.sqrt (c₀ + c₁₁ / 2 + c₁₂ / 2))) c₁₁ :=
    hs.add_const _
  have he : (1 / (4 * Real.sqrt (c₀ + c₁₁ / 2 + c₁₂ / 2))) =
      ((1 / 2) / (2 * Real.sqrt (c₀ + c₁₁ / 2 + c₁₂ / 2))) := by ring
  rw [he]
  simpa [hypotheticalUtility, hypotheticalCorn, hypotheticalWheat] using hf

/-- Marginal utility of realized-state wheat is the constant one half. -/
theorem hypothetical_wheat_derivative (c₀ w₀ c₁₁ w₁₁ c₁₂ w₁₂ : ℝ) :
    HasDerivAt (fun w => hypotheticalUtility ![c₀, w₀, c₁₁, w, c₁₂, w₁₂])
      (1 / 2) w₁₁ := by
  have hf : HasDerivAt
      (fun w => Real.sqrt (c₀ + c₁₁ / 2 + c₁₂ / 2) + w₀ + w / 2 + w₁₂ / 2)
      (1 / 2) w₁₁ :=
    (((hasDerivAt_id w₁₁).div_const 2).const_add
      (Real.sqrt (c₀ + c₁₁ / 2 + c₁₂ / 2) + w₀)).add_const (w₁₂ / 2)
  have he : (fun w => hypotheticalUtility ![c₀, w₀, c₁₁, w, c₁₂, w₁₂]) =
      (fun w => Real.sqrt (c₀ + c₁₁ / 2 + c₁₂ / 2) + w₀ + w / 2 + w₁₂ / 2) := by
    funext w
    simp [hypotheticalUtility, hypotheticalCorn, hypotheticalWheat, add_assoc]
  rw [he]
  exact hf

/-- Raising unrealized-state corn strictly lowers the realized-state corn marginal utility. -/
theorem hypothetical_corn_marginal_decreases (c₀ c₁₁ a b : ℝ) (hab : a < b)
    (ha : 0 < c₀ + c₁₁ / 2 + a / 2) :
    1 / (4 * Real.sqrt (c₀ + c₁₁ / 2 + b / 2)) <
      1 / (4 * Real.sqrt (c₀ + c₁₁ / 2 + a / 2)) := by
  apply one_div_lt_one_div_of_lt
  · positivity
  · apply mul_lt_mul_of_pos_left _ (by norm_num)
    exact Real.sqrt_lt_sqrt ha.le (by linarith)

/-- A concrete conditional preference reversal caused only by the unrealized corn plan.
Both alternatives cost two at realized-state prices `(1,2)`; the comparison is exact. -/
theorem hypothetical_preference_reversal :
    hypotheticalUtility ![0, 0, 0, 1, 0, 0] < hypotheticalUtility ![0, 0, 2, 0, 0, 0] ∧
    hypotheticalUtility ![0, 0, 2, 0, 8, 0] < hypotheticalUtility ![0, 0, 0, 1, 8, 0] := by
  constructor
  · norm_num [hypotheticalUtility, hypotheticalCorn, hypotheticalWheat]
  · norm_num [hypotheticalUtility, hypotheticalCorn, hypotheticalWheat]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end Kreps.TimeAndUncertainty
