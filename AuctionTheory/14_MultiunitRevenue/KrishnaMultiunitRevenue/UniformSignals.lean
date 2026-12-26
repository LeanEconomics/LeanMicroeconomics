/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.DistributionExamples
import KrishnaFoundations.OrderStatisticsDensities

/-!
# Signals that are uniform on `[0, 1]`

Tools for the examples on Krishna, *Auction Theory*, p. 206.

* `unitLaw`: the uniform distribution on `[0, 1]`, with its probabilities and expectations.
* `unitClamp`: the number `u`, moved into `[0, 1]`. Signals are real numbers in the examples, and
  values are functions of `unitClamp u`; so every real number is a type.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def unitLaw : Measure ℝ := (ValueDist.uniformDist 1 one_pos).law

theorem unitLaw_prob : IsProbabilityMeasure unitLaw := ValueDist.isProbabilityMeasure_law _

theorem unitLaw_ae (z : ℝ) : ∀ᵐ u ∂unitLaw, (0 < u ∧ u < 1) ∧ u ≠ z := by
  have := (ValueDist.uniformDist 1 one_pos).noAtoms_law
  filter_upwards [(ValueDist.uniformDist 1 one_pos).ae_mem_openSupport,
    (ValueDist.uniformDist 1 one_pos).law_absolutelyContinuous.ae_le
      (Measure.ae_ne volume z)] with u hu hu1
  rw [ValueDist.uniformDist_ω, openSupport_coe] at hu
  exact ⟨hu, hu1⟩

theorem unitLaw_integral (g : ℝ → ℝ) : ∫ u, g u ∂unitLaw = ∫ u in (0 : ℝ)..1, g u := by
  rw [unitLaw, ValueDist.integral_law_openSupport, ValueDist.uniformDist_ω, openSupport_coe,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  rw [ValueDist.uniformDist_f one_pos hu]
  norm_num

/-- `P(U ≤ a) = a` for `a ∈ [0, 1]`. -/
theorem unitLaw_Iic {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : unitLaw.real (Set.Iic a) = a := by
  rw [unitLaw, orderStat_law_real_Iic, ValueDist.uniformDist_F one_pos ha, div_one]

/-- The number `u`, moved into `[0, 1]`. -/
noncomputable def unitClamp (u : ℝ) : ℝ := max 0 (min u 1)

theorem unitClamp_mem (u : ℝ) : 0 ≤ unitClamp u ∧ unitClamp u ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem unitClamp_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : unitClamp u = u := by
  rw [unitClamp, min_eq_left h1, max_eq_right h0]

theorem measurable_unitClamp : Measurable unitClamp :=
  measurable_const.max (measurable_id.min measurable_const)

/-- If `a < 1`, then `clamp u ≤ a` implies `u ≤ a`. -/
theorem le_of_unitClamp_le {u a : ℝ} (ha : a < 1) (h : unitClamp u ≤ a) : u ≤ a := by
  have h1 : min u 1 ≤ a := (le_max_right _ _).trans h
  rcases min_le_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.2 ha)

end Krishna.MultiunitRevenue
