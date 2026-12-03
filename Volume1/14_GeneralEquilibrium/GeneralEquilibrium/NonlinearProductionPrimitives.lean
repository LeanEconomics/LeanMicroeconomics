/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.TwoFirmEconomy

/-!
# The literal cube-root and square-root technologies

Kreps I, Problem 14.5, p. 356. Visual inspection is essential: the first exponent
is `1/3`, whereas the second is `1/2`. The technologies below preserve those
distinct powers. Root identities and explicit productive-input improvements are
proved from their nonnegative domains.
-/

namespace Kreps.GeneralEquilibrium

/-- The two nonlinear technologies in Problem 14.5, with negative input netputs. -/
noncomputable def nonlinearExampleTechnology (f : Fin 2) : Set (Fin 3 → ℝ) :=
  if f = 0 then {z | z 1 = 0 ∧ z 2 ≤ 0 ∧ z 0 ≤ 3 * (-z 2) ^ (1 / 3 : ℝ)}
  else {z | z 0 = 0 ∧ z 2 ≤ 0 ∧ z 1 ≤ 2 * Real.sqrt (-z 2)}

/-- The square-root notation in the second technology is exactly the printed real exponent. -/
theorem nonlinear_second_power (s : ℝ) : Real.sqrt s = s ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow s

/-- The nonnegative cube root has the original input as its third power. -/
theorem nonnegative_cube_root_cubed {s : ℝ} (hs : 0 ≤ s) : (s ^ (1 / 3 : ℝ)) ^ 3 = s := by
  simpa only [one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (n := 3) hs (by norm_num)

/-- Cubing a nonnegative quantity and taking the literal cube root recovers it. -/
theorem nonnegative_cube_root_cube {s : ℝ} (hs : 0 ≤ s) : (s ^ 3) ^ (1 / 3 : ℝ) = s := by
  simpa only [one_div, Nat.cast_ofNat] using Real.pow_rpow_inv_natCast (n := 3) hs (by norm_num)

/-- Both nonlinear firms can do nothing. -/
theorem nonlinearExample_zero (f : Fin 2) : 0 ∈ nonlinearExampleTechnology f := by
  fin_cases f <;> norm_num [nonlinearExampleTechnology]

/-- Both literal production sets are closed. -/
theorem nonlinearExample_closed (f : Fin 2) : IsClosed (nonlinearExampleTechnology f) := by
  fin_cases f
  · exact (isClosed_eq (continuous_apply 1) continuous_const).inter
      ((isClosed_le (continuous_apply 2) continuous_const).inter
        (isClosed_le (continuous_apply 0) (continuous_const.mul
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp
            (continuous_apply 2).neg))))
  · exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_le (continuous_apply 2) continuous_const).inter
        (isClosed_le (continuous_apply 1) (by fun_prop)))

/-- Every first-firm plan is improved in output by increasing its nonnegative cube-root input. -/
theorem nonlinearExample_productive_first :
    ProductiveInputFor (nonlinearExampleTechnology 0) 0 := by
  intro y hy
  change y 1 = 0 ∧ y 2 ≤ 0 ∧ y 0 ≤ 3 * (-y 2) ^ (1 / 3 : ℝ) at hy
  let r := (-y 2) ^ (1 / 3 : ℝ)
  have hr : 0 ≤ r := Real.rpow_nonneg (neg_nonneg.mpr hy.2.1) _
  have hr3 : r ^ 3 = -y 2 := nonnegative_cube_root_cubed (neg_nonneg.mpr hy.2.1)
  refine ⟨![3 * (r + 1), 0, -(r + 1) ^ 3], ?_, ?_, ?_, ?_⟩
  · change 0 = 0 ∧ -(r + 1) ^ 3 ≤ 0 ∧
      3 * (r + 1) ≤ 3 * (-(-(r + 1) ^ 3)) ^ (1 / 3 : ℝ)
    rw [neg_neg, nonnegative_cube_root_cube (by linarith : 0 ≤ r + 1)]
    exact ⟨rfl, neg_nonpos.mpr (pow_nonneg (by linarith) 3), le_rfl⟩
  · change 0 < 3 * (r + 1) - y 0
    have hh : y 0 ≤ 3 * r := hy.2.2
    linarith
  · change -(r + 1) ^ 3 - y 2 < 0
    nlinarith [sq_nonneg r]
  · intro l hl0 hl2
    fin_cases l <;> simp_all

/-- Every second-firm plan is improved in output by increasing its square-root input. -/
theorem nonlinearExample_productive_second :
    ProductiveInputFor (nonlinearExampleTechnology 1) 1 := by
  intro y hy
  change y 0 = 0 ∧ y 2 ≤ 0 ∧ y 1 ≤ 2 * Real.sqrt (-y 2) at hy
  let r := Real.sqrt (-y 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = -y 2 := Real.sq_sqrt (neg_nonneg.mpr hy.2.1)
  refine ⟨![0, 2 * (r + 1), -(r + 1) ^ 2], ?_, ?_, ?_, ?_⟩
  · change 0 = 0 ∧ -(r + 1) ^ 2 ≤ 0 ∧
      2 * (r + 1) ≤ 2 * Real.sqrt (-(-(r + 1) ^ 2))
    rw [neg_neg, Real.sqrt_sq (by linarith : 0 ≤ r + 1)]
    exact ⟨rfl, neg_nonpos.mpr (sq_nonneg _), le_rfl⟩
  · change 0 < 2 * (r + 1) - y 1
    have hh : y 1 ≤ 2 * r := hy.2.2
    linarith
  · change -(r + 1) ^ 2 - y 2 < 0
    nlinarith
  · intro l hl1 hl2
    fin_cases l <;> simp_all

end Kreps.GeneralEquilibrium
