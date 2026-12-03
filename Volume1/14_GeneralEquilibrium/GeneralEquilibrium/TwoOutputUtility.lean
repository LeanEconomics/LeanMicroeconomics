/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.LogExchangeDemand
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The logarithmic production examples on their full consumption domain

Kreps I, Problems 14.3--14.5, pp. 355--356. Good three gives no utility and initial
endowments can contain zero of both consumption goods. As in Chapter 3's
`CobbDouglasDemand` and `PositiveLogDemand`, the ordinary logarithmic preferences
are represented by the equivalent Cobb-Douglas product on the positive region,
with continuous zero utility at the boundary. The log transformation is used only
after positivity has been proved; Lean's arbitrary value of `log 0` is never used.
-/

namespace Kreps.GeneralEquilibrium

/-- Cobb-Douglas utility from two outputs, with an irrelevant third input commodity. -/
noncomputable def twoOutputUtility (a : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (x 0) ^ a * (x 1) ^ (1 - a)

/-- Positive exponent weights give a continuous full-domain utility representation. -/
theorem twoOutputUtility_continuous {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Continuous (twoOutputUtility a) := by
  exact ((Real.continuous_rpow_const ha.le).comp (continuous_apply 0)).mul
    ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 - a)).comp (continuous_apply 1))

/-- Utility is nonnegative on the nonnegative consumption orthant. -/
theorem twoOutputUtility_nonneg (a : ℝ) {x : Fin 3 → ℝ} (hx : 0 ≤ x) :
    0 ≤ twoOutputUtility a x :=
  mul_nonneg (Real.rpow_nonneg (hx 0) a) (Real.rpow_nonneg (hx 1) (1 - a))

/-- Strictly positive quantities of both outputs give strictly positive utility. -/
theorem twoOutputUtility_pos (a : ℝ) {x : Fin 3 → ℝ} (h0 : 0 < x 0) (h1 : 0 < x 1) :
    0 < twoOutputUtility a x :=
  mul_pos (Real.rpow_pos_of_pos h0 a) (Real.rpow_pos_of_pos h1 (1 - a))

/-- A zero quantity of the first output gives zero utility. -/
theorem twoOutputUtility_zero_first {a : ℝ} (ha : 0 < a) {x : Fin 3 → ℝ} (hx : x 0 = 0) :
    twoOutputUtility a x = 0 := by
  simp [twoOutputUtility, hx, Real.zero_rpow ha.ne']

/-- A zero quantity of the second output gives zero utility. -/
theorem twoOutputUtility_zero_second {a : ℝ} (ha1 : a < 1) {x : Fin 3 → ℝ} (hx : x 1 = 0) :
    twoOutputUtility a x = 0 := by
  simp [twoOutputUtility, hx, Real.zero_rpow (show 1 - a ≠ 0 by linarith)]

/-- Positive utility excludes both output-coordinate boundaries. -/
theorem twoOutputUtility_positive_iff {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {x : Fin 3 → ℝ} (hx : 0 ≤ x) :
    0 < twoOutputUtility a x ↔ 0 < x 0 ∧ 0 < x 1 := by
  constructor
  · intro hu
    constructor
    · by_contra hn
      have he : x 0 = 0 := le_antisymm (le_of_not_gt hn) (hx 0)
      rw [twoOutputUtility_zero_first ha he] at hu
      exact lt_irrefl 0 hu
    · by_contra hn
      have he : x 1 = 0 := le_antisymm (le_of_not_gt hn) (hx 1)
      rw [twoOutputUtility_zero_second ha1 he] at hu
      exact lt_irrefl 0 hu
  · exact fun h => twoOutputUtility_pos a h.1 h.2

/-- On the positive output region, this is exactly the source's logarithmic preference. -/
theorem twoOutputUtility_log (a : ℝ) {x : Fin 3 → ℝ} (h0 : 0 < x 0) (h1 : 0 < x 1) :
    Real.log (twoOutputUtility a x) = a * Real.log (x 0) + (1 - a) * Real.log (x 1) := by
  rw [twoOutputUtility, Real.log_mul (Real.rpow_pos_of_pos h0 a).ne'
    (Real.rpow_pos_of_pos h1 (1 - a)).ne', Real.log_rpow h0, Real.log_rpow h1]

/-- The positive-domain logarithm preserves every utility comparison in both directions. -/
theorem twoOutputUtility_log_order (a : ℝ) {x y : Fin 3 → ℝ}
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hy0 : 0 < y 0) (hy1 : 0 < y 1) :
    twoOutputUtility a x ≤ twoOutputUtility a y ↔
      a * Real.log (x 0) + (1 - a) * Real.log (x 1) ≤
        a * Real.log (y 0) + (1 - a) * Real.log (y 1) := by
  rw [← Real.log_le_log_iff (twoOutputUtility_pos a hx0 hx1) (twoOutputUtility_pos a hy0 hy1),
    twoOutputUtility_log a hx0 hx1, twoOutputUtility_log a hy0 hy1]

/-- Both output preferences are nondecreasing; the third good is irrelevant. -/
theorem twoOutputUtility_monotone {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    MonotoneOn (twoOutputUtility a) (Set.Ici 0) := by
  intro x hx y hy hxy
  exact mul_le_mul (Real.rpow_le_rpow (hx 0) (hxy 0) ha.le)
    (Real.rpow_le_rpow (hx 1) (hxy 1) (by linarith))
    (Real.rpow_nonneg (hx 1) (1 - a)) (Real.rpow_nonneg (hy 0) a)

/-- At a positive output bundle, increasing the first output strictly raises utility. -/
theorem twoOutputUtility_raise_first {a : ℝ} (ha : 0 < a) {x : Fin 3 → ℝ}
    (hx0 : 0 ≤ x 0) (hx1 : 0 < x 1) {t : ℝ} (ht : 0 < t) :
    twoOutputUtility a x < twoOutputUtility a (x + Pi.single 0 t) := by
  have hh := mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow hx0 (lt_add_of_pos_right _ ht) ha)
    (Real.rpow_pos_of_pos hx1 (1 - a))
  simpa [twoOutputUtility] using hh

/-- At a positive output bundle, increasing the second output strictly raises utility. -/
theorem twoOutputUtility_raise_second {a : ℝ} (ha1 : a < 1) {x : Fin 3 → ℝ}
    (hx0 : 0 < x 0) (hx1 : 0 ≤ x 1) {t : ℝ} (ht : 0 < t) :
    twoOutputUtility a x < twoOutputUtility a (x + Pi.single 1 t) := by
  have hh := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hx1 (lt_add_of_pos_right _ ht) (show 0 < 1 - a by linarith))
    (Real.rpow_pos_of_pos hx0 a)
  simpa [twoOutputUtility] using hh

/-- Every bundle admits a strictly better bundle on the full orthant, including zero boundaries. -/
theorem twoOutputUtility_insatiable {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    GloballyInsatiableOn (Set.Ici 0) (twoOutputUtility a) := by
  intro x hx
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  let y : Fin 3 → ℝ := ![x 0 + 1, x 1 + 1, x 2]
  have hy : 0 ≤ y := by
    intro i
    fin_cases i
    · exact add_nonneg (hx 0) zero_le_one
    · exact add_nonneg (hx 1) zero_le_one
    · exact hx 2
  refine ⟨y, hy, ?_⟩
  have hypos : 0 < twoOutputUtility a y :=
    twoOutputUtility_pos a (by dsimp [y]; linarith) (by dsimp [y]; linarith)
  by_cases h0 : x 0 = 0
  · rwa [twoOutputUtility_zero_first ha h0]
  by_cases h1 : x 1 = 0
  · rwa [twoOutputUtility_zero_second ha1 h1]
  have hfirst := twoOutputUtility_raise_first ha (hx 0)
    (lt_of_le_of_ne hx1 (Ne.symm h1)) zero_lt_one
  apply hfirst.trans_le
  apply twoOutputUtility_monotone ha ha1
  · intro i
    change 0 ≤ x i + (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) i
    exact add_nonneg (hx i) (by by_cases hi : i = 0 <;> simp [hi])
  · exact hy
  · intro i
    fin_cases i <;> dsimp [y] <;> simp

end Kreps.GeneralEquilibrium
