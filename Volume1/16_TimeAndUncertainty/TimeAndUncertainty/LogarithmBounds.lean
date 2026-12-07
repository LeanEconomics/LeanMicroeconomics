/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rational certificates for logarithmic numerical values

Kreps I, Table 16.2, p. 429. Mathlib's rigorous logarithm series bounds reduce each
numerical enclosure to finite rational arithmetic checked by Lean. No floating-point
computation or unchecked numerical decision procedure is used in the certificates.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

/-- Lower and upper rational series certificates enclose the corresponding logarithm. -/
theorem logarithm_series_bounds (x y lo hi : ℝ) (n : ℕ) (hx : 0 ≤ x) (hx' : x < 1)
    (hy : y = (1 + x) / (1 - x))
    (hl : lo ≤ 2 * ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1))
    (hu : 2 * ((∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)) +
      x ^ (2 * n + 1) / (1 - x ^ 2)) ≤ hi) : lo ≤ Real.log y ∧ Real.log y ≤ hi := by
  have hlow := Real.sum_range_le_log_div hx hx' n
  have hupp := Real.log_div_le_sum_range_add hx hx' n
  rw [← hy] at hlow hupp
  constructor <;> linarith

/-- A twelve-decimal enclosure of log two, proved from fourteen rational series terms. -/
theorem log_two_rational_bounds :
    (693147180559 : ℝ) / 10 ^ 12 ≤ Real.log 2 ∧
      Real.log 2 ≤ (693147180560 : ℝ) / 10 ^ 12 := by
  apply logarithm_series_bounds (1 / 3) 2 _ _ 14 <;>
    norm_num [Finset.sum_range_succ]

/-- Range reduction by a power of two preserves exact logarithmic values. -/
theorem log_binary_reduction (y : ℝ) (hy : 0 < y) (k : ℕ) :
    Real.log (y * 2 ^ k) = Real.log y + k * Real.log 2 := by
  rw [Real.log_mul hy.ne' (by positivity), Real.log_pow]

end Kreps.TimeAndUncertainty
