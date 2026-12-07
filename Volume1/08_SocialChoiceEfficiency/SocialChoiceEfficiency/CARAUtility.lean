/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SharingOptimality
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# CARA utility prerequisites

The exponential utility definition and its three analytic properties are selected
local copies of Chapter 6, `ConstantAbsoluteRisk.lean`, at commit
`1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`. They support Kreps I, p. 191.
-/

namespace Kreps.SocialChoiceEfficiency

/-- Negative exponential utility with absolute risk-aversion coefficient `k`. -/
noncomputable def ExponentialUtility (k x : ℝ) : ℝ := -Real.exp (-k * x)

/-- Derivative of exponential utility at any wealth. -/
theorem exponentialUtility_hasDerivAt (k x : ℝ) :
    HasDerivAt (ExponentialUtility k) (k * Real.exp (-k * x)) x := by
  have h := (((hasDerivAt_id' x).const_mul (-k)).exp).neg
  convert h using 1
  · rfl
  · ring

/-- With positive coefficient, exponential utility is strictly increasing. -/
theorem exponentialUtility_strictMono {k : ℝ} (hk : 0 < k) : StrictMono (ExponentialUtility k) := by
  intro x y hxy
  apply neg_lt_neg
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_neg_of_pos hk))

/-- Exponential utility is strictly concave at every wealth when the coefficient is positive. -/
theorem exponentialUtility_strictConcave {k : ℝ} (hk : 0 < k) :
    StrictConcaveOn ℝ Set.univ (ExponentialUtility k) := by
  have hd := funext fun x => (exponentialUtility_hasDerivAt k x).deriv
  apply StrictAnti.strictConcaveOn_univ_of_deriv
  · exact continuous_iff_continuousAt.mpr fun x => (exponentialUtility_hasDerivAt k x).continuousAt
  · rw [hd]
    intro x y hxy
    exact mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_neg_of_pos hk))) hk

end Kreps.SocialChoiceEfficiency
