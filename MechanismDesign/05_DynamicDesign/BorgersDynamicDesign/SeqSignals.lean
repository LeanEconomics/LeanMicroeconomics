/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.CDF

/-!
# A payoff-relevant first signal

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 205-206): "in this
formulation the initial information `τ` is not directly payoff relevant ... this assumption is
without loss of generality". Let the buyer observe `τ` and later `γ`, with an arbitrary joint law
`H`, and let her valuation be `θ(τ, γ)`. The model with the types `τ` and `θ`, where
`F(θ|τ) = Prob[γ : θ(τ, γ) ≤ θ | τ]`, is the same decision problem.

* `reducedKernel`: the conditional law of the valuation given `τ`.
* `claim_11_2_payoff_relevant_cdf`: the two displayed formulas for `G` and `F`.
* `claim_11_2_payoff_relevant_law`: the joint law of `τ` and the valuation is given by `G` and `F`.
* `claim_11_2_payoff_relevant_choice`: a buyer who knows `γ` gains nothing over one who knows only
  the valuation: a choice that is optimal for each valuation is optimal for each `γ`, and every
  expectation of a function of `(τ, θ)` can be computed in the reduced model.
-/

namespace Borgers.DynamicDesign

open MeasureTheory ProbabilityTheory

variable (H : Measure (ℝ × ℝ)) [IsProbabilityMeasure H] (v : ℝ × ℝ → ℝ)

/-- The conditional law of the valuation `v(τ, γ)` given `τ`. -/
noncomputable def reducedKernel (hv : Measurable v) : Kernel ℝ ℝ where
  toFun τ := (H.condKernel τ).map fun γ => v (τ, γ)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have e : ∀ τ, (H.condKernel τ).map (fun γ => v (τ, γ)) s =
        H.condKernel τ (Prod.mk τ ⁻¹' (v ⁻¹' s)) := fun τ =>
      Measure.map_apply (hv.comp measurable_prodMk_left) hs
    simp only [e]
    exact Kernel.measurable_kernel_prodMk_left (hv hs)

/-- **The reinterpretation of p. 206**: with `G(τ) = H(τ, γ̄)`, the distribution function of the
first signal, and `F(θ|τ) = Prob[γ : v(τ, γ) ≤ θ | τ]`. -/
theorem claim_11_2_payoff_relevant_cdf (hv : Measurable v) :
    (∀ τ, cdf H.fst τ = H.real (Set.Iic τ ×ˢ Set.univ)) ∧
    ∀ τ θ, (reducedKernel H v hv τ).real (Set.Iic θ) =
      (H.condKernel τ).real {γ | v (τ, γ) ≤ θ} := by
  have : IsProbabilityMeasure H.fst := inferInstance
  refine ⟨fun τ => ?_, fun τ θ => ?_⟩
  · rw [cdf_eq_real, measureReal_def, measureReal_def, Measure.fst_apply measurableSet_Iic]
    congr 2
    ext z
    simp
  · rw [measureReal_def, measureReal_def]
    congr 1
    exact Measure.map_apply (hv.comp measurable_prodMk_left) measurableSet_Iic

theorem reducedKernel_isMarkov (hv : Measurable v) : IsMarkovKernel (reducedKernel H v hv) :=
  ⟨fun _ => (Measure.isProbabilityMeasure_map_iff
    (hv.comp measurable_prodMk_left).aemeasurable).2 inferInstance⟩

/-- The joint law of `τ` and the valuation is the one of the model in which `τ` has the law `G` and
the valuation has the conditional law `F(·|τ)`. -/
theorem claim_11_2_payoff_relevant_law (hv : Measurable v) :
    H.map (fun z => (z.1, v z)) = H.fst ⊗ₘ reducedKernel H v hv := by
  have := reducedKernel_isMarkov H v hv
  have hm : Measurable fun z : ℝ × ℝ => (z.1, v z) := measurable_fst.prodMk hv
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply hs]
  conv_lhs => rw [← H.disintegrate H.condKernel, Measure.compProd_apply (hm hs)]
  refine lintegral_congr fun τ => ?_
  exact (Measure.map_apply (hv.comp measurable_prodMk_left) (measurable_prodMk_left hs)).symm

/-- **The first signal need not be payoff relevant** (Börgers, pp. 205-206). Offer the buyer, after
the first report, any set of options `b` with the winning probability `q b` and the payment `t b`.
If `β θ` is a best option for every valuation `θ`, then it is a best option at every pair of
signals, so knowing `γ` in addition to the valuation is worthless. The expectation of every function
`h` of `τ` and the valuation, such as the payoffs of the buyer and the seller, is the one computed
with `G` and `F`. -/
theorem claim_11_2_payoff_relevant_choice (hv : Measurable v) :
    (∀ {B : Type*} (q t : B → ℝ) (β : ℝ → B), (∀ θ b, θ * q b - t b ≤ θ * q (β θ) - t (β θ)) →
      ∀ z b, v z * q b - t b ≤ v z * q (β (v z)) - t (β (v z))) ∧
    ∀ h : ℝ × ℝ → ℝ, Measurable h → Integrable (fun z => h (z.1, v z)) H →
      ∫ z, h (z.1, v z) ∂H = ∫ τ, ∫ θ, h (τ, θ) ∂reducedKernel H v hv τ ∂H.fst := by
  have := reducedKernel_isMarkov H v hv
  refine ⟨fun q t β h z b => h (v z) b, fun h hh hi => ?_⟩
  have hm : Measurable fun z : ℝ × ℝ => (z.1, v z) := measurable_fst.prodMk hv
  have h1 := integral_map (μ := H) hm.aemeasurable hh.aestronglyMeasurable
  rw [← h1, claim_11_2_payoff_relevant_law]
  refine Measure.integral_compProd ?_
  rw [← claim_11_2_payoff_relevant_law]
  exact (integrable_map_measure hh.aestronglyMeasurable hm.aemeasurable).2 hi

end Borgers.DynamicDesign
