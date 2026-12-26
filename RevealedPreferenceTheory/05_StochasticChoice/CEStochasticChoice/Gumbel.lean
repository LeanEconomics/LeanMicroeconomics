/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.Definitions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Exponential

/-!
# The Gumbel distribution

Chambers and Echenique, *Revealed Preference Theory*, §7.2.2, pp. 106-108: the distribution function
`G(x) = exp(-α exp(-x))`, `α > 0` (`α = 1` in Proposition 7.7), is a distribution function; the
Gumbel distribution is the law of `-log δ` for an exponentially distributed `δ` with rate `α`.
-/

namespace CE.StochasticChoice

open MeasureTheory ProbabilityTheory Filter Topology

/-- The **Gumbel distribution** with parameter `α`: the law of `-log δ` where `δ` has the
exponential distribution with rate `α`. -/
noncomputable def gumbelMeasure (α : ℝ) : Measure ℝ := (expMeasure α).map fun d => -Real.log d

/-- The Gumbel distribution is a probability measure. -/
theorem isProbabilityMeasure_gumbel {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (gumbelMeasure α) := by
  have := isProbabilityMeasure_expMeasure hα
  exact inferInstanceAs (IsProbabilityMeasure ((expMeasure α).map _))

/-- Integrals with respect to the exponential distribution. -/
theorem integral_expMeasure {α : ℝ} (hα : 0 < α) (g : ℝ → ℝ) :
    ∫ d, g d ∂expMeasure α = ∫ d in Set.Ioi 0, α * Real.exp (-(α * d)) * g d := by
  have h1 : expMeasure α = volume.withDensity (exponentialPDF α) := rfl
  have h2 : Measurable (exponentialPDF α) := (measurable_exponentialPDFReal α).ennreal_ofReal
  rw [h1, integral_withDensity_eq_integral_toReal_smul h2
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun d => ?_)
  dsimp only
  by_cases hd : 0 ≤ d
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 hd), exponentialPDF_of_nonneg hd,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  · rw [Set.indicator_of_notMem (by simpa using hd), exponentialPDF_of_neg (not_le.1 hd)]
    simp

/-- Integrals with respect to the Gumbel distribution, in the variable `δ = e^{-x}` (p. 107). -/
theorem integral_gumbel {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ x, g x ∂gumbelMeasure α =
      ∫ d in Set.Ioi 0, α * Real.exp (-(α * d)) * g (-Real.log d) := by
  rw [gumbelMeasure, integral_map (φ := fun d => -Real.log d)
    Real.measurable_log.neg.aemeasurable hg.aestronglyMeasurable,
    integral_expMeasure hα]

/-- **The distribution function of the Gumbel distribution** is `G(x) = exp(-α exp(-x))`. -/
theorem gumbel_real_Iic {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (gumbelMeasure α).real (Set.Iic x) = Real.exp (-α * Real.exp (-x)) := by
  rw [← integral_indicator_one measurableSet_Iic, integral_gumbel hα
    (measurable_one.indicator measurableSet_Iic)]
  have h1 : ∀ d ∈ Set.Ioi (0 : ℝ), α * Real.exp (-(α * d)) *
      (Set.Iic x).indicator (1 : ℝ → ℝ) (-Real.log d) =
        (Set.Ici (Real.exp (-x))).indicator (fun d => α * Real.exp (-α * d)) d := by
    intro d hd
    have h : -Real.log d ∈ Set.Iic x ↔ d ∈ Set.Ici (Real.exp (-x)) := by
      rw [Set.mem_Iic, Set.mem_Ici, neg_le, Real.le_log_iff_exp_le hd]
    by_cases hm : d ∈ Set.Ici (Real.exp (-x))
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (h.2 hm), Pi.one_apply, mul_one, neg_mul]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem fun h' => hm (h.1 h'), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_right.2 (show Set.Ici (Real.exp (-x)) ⊆ Set.Ioi 0 from
      fun d hd => lt_of_lt_of_le (Real.exp_pos _) hd),
    integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hα)]
  field_simp

/-- The distribution function in Mathlib's sense. -/
theorem cdf_gumbel {α : ℝ} (hα : 0 < α) (x : ℝ) :
    cdf (gumbelMeasure α) x = Real.exp (-α * Real.exp (-x)) := by
  have := isProbabilityMeasure_gumbel hα
  rw [cdf_eq_real, gumbel_real_Iic hα]

/-- A probability measure with distribution function `exp(-α exp(-x))` is the Gumbel
distribution. -/
theorem eq_gumbel_of_cdf {α : ℝ} (hα : 0 < α) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ x, cdf μ x = Real.exp (-α * Real.exp (-x))) : μ = gumbelMeasure α := by
  have := isProbabilityMeasure_gumbel hα
  refine Measure.eq_of_cdf μ _ ?_
  ext x
  rw [h, cdf_gumbel hα]

/-- **`G(x) = exp(-α exp(-x))` is a distribution function** (pp. 107-108): it is strictly increasing
and continuous, with limits zero at `-∞` and one at `+∞`. -/
theorem claim_7_2_gumbel_is_cdf {α : ℝ} (hα : 0 < α) :
    StrictMono (fun x : ℝ => Real.exp (-α * Real.exp (-x))) ∧
      Continuous (fun x : ℝ => Real.exp (-α * Real.exp (-x))) ∧
      Tendsto (fun x : ℝ => Real.exp (-α * Real.exp (-x))) atBot (𝓝 0) ∧
      Tendsto (fun x : ℝ => Real.exp (-α * Real.exp (-x))) atTop (𝓝 1) := by
  refine ⟨fun x y hxy => ?_, by fun_prop, ?_, ?_⟩
  · have := Real.exp_lt_exp.2 (neg_lt_neg hxy)
    exact Real.exp_lt_exp.2 (by nlinarith)
  · refine Real.tendsto_exp_atBot.comp ?_
    exact (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).const_mul_atTop_of_neg
      (neg_lt_zero.2 hα)
  · have h : Tendsto (fun x : ℝ => -α * Real.exp (-x)) atTop (𝓝 (-α * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (-α)
    rw [mul_zero] at h
    have h2 := (Real.continuous_exp.tendsto 0).comp h
    rw [Real.exp_zero] at h2
    exact h2

/-- The Gumbel distribution has no atoms. -/
theorem gumbel_noAtoms {α : ℝ} (hα : 0 < α) : NullSingletonClass (gumbelMeasure α) := by
  have := isProbabilityMeasure_gumbel hα
  refine ⟨fun x => ?_⟩
  have hc : ⇑(cdf (gumbelMeasure α)) = fun x : ℝ => Real.exp (-α * Real.exp (-x)) :=
    funext (cdf_gumbel hα)
  rw [← measure_cdf (gumbelMeasure α), StieltjesFunction.measure_singleton, hc,
    ((claim_7_2_gumbel_is_cdf hα).2.1.continuousAt.continuousWithinAt).leftLim_eq, sub_self,
    ENNReal.ofReal_zero]

/-- **Exponentials of Gumbel shocks** (proof of Proposition 7.7, p. 107): `δ = e^{-ε}` satisfies
`Pr(δ ≤ a) = 1 - e^{-a}` for `a ≥ 0` if `ε` has the distribution function `exp(-exp(-x))`. -/
theorem claim_7_2_exp_neg_gumbel {a : ℝ} (ha : 0 ≤ a) :
    (gumbelMeasure 1).real {e | Real.exp (-e) ≤ a} = 1 - Real.exp (-a) := by
  have h1 := isProbabilityMeasure_gumbel one_pos
  have := gumbel_noAtoms one_pos
  rcases ha.eq_or_lt with rfl | ha
  · have : {e : ℝ | Real.exp (-e) ≤ 0} = ∅ := by
      ext e
      simp [Real.exp_pos]
    rw [this]
    simp
  · have h2 : {e : ℝ | Real.exp (-e) ≤ a} = (Set.Iio (-Real.log a))ᶜ := by
      ext e
      rw [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iio, not_lt, neg_le,
        Real.le_log_iff_exp_le ha]
    rw [h2, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_congr Iio_ae_eq_Iic,
      gumbel_real_Iic one_pos, neg_neg, Real.exp_log ha, neg_one_mul]

end CE.StochasticChoice
