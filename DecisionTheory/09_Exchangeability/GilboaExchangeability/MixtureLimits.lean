/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaExchangeability.BernoulliMixtures
import Mathlib.Probability.StrongLaw

/-!
# The law of large numbers for mixtures of i.i.d. sequences

Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (p. 66): the sample average of a
mixture of i.i.d. sequences converges with probability one to the conditional expectation given the
parameter, not to a constant.

* `sampleMean x n`: the average of the first `n` terms of the sequence `x`;
* the law of large numbers for a mixture with an arbitrary parameter space, for real variables with
  a finite conditional mean;
* `limitFrequency x`: the limit of the sample averages of a 0-1 sequence, as a point of `[0, 1]`;
* under a mixture of Bernoulli sequences the limit frequency is the parameter, so the parameter is
  a function of the sequence, and the mixing measure is the law of the limit frequency.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]

/-- The average of the first `n` terms of a sequence (Gilboa, p. 66). -/
noncomputable def sampleMean (x : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ Finset.range n, x i) / n

/-- The sample average is a measurable function of the sequence. -/
theorem measurable_sampleMean (n : ℕ) : Measurable (fun x : ℕ → ℝ => sampleMean x n) := by
  unfold sampleMean
  fun_prop

/-- For a known parameter the strong law of large numbers holds: the sample average converges to
the mean with probability one. -/
theorem iid_sampleMean_tendsto (κ : Kernel Θ ℝ) [IsMarkovKernel κ] {θ : Θ}
    (hint : Integrable (fun y => y) (κ θ)) :
    ∀ᵐ x ∂(iidKernel κ θ), Tendsto (sampleMean x) atTop (𝓝 (∫ y, y ∂(κ θ))) := by
  rw [iidKernel_apply]
  have hmap : ∀ i : ℕ, (Measure.infinitePi (fun _ : ℕ => κ θ)).map (fun x => x i) = κ θ :=
    fun i => Measure.infinitePi_map_eval _ i
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) => x i)
      (Measure.infinitePi (fun _ : ℕ => κ θ)) :=
    iIndepFun_infinitePi (X := fun _ y => y) (fun _ => measurable_id)
  have h0 : Integrable (fun x : ℕ → ℝ => x 0) (Measure.infinitePi (fun _ : ℕ => κ θ)) := by
    have h1 : Integrable (fun y : ℝ => y)
        ((Measure.infinitePi (fun _ : ℕ => κ θ)).map (fun x => x 0)) := by rwa [hmap 0]
    exact h1.comp_measurable (by fun_prop)
  have h2 := strong_law_ae_real (fun (i : ℕ) (x : ℕ → ℝ) => x i) h0
    (fun i j hij => hind.indepFun hij)
    (fun i => ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [hmap i, hmap 0]⟩)
  have h3 : ∫ x : ℕ → ℝ, x 0 ∂(Measure.infinitePi (fun _ : ℕ => κ θ)) = ∫ y, y ∂(κ θ) := by
    have h4 : IdentDistrib (fun x : ℕ → ℝ => x 0) (fun y : ℝ => y)
        (Measure.infinitePi (fun _ : ℕ => κ θ)) (κ θ) :=
      ⟨(measurable_pi_apply 0).aemeasurable, measurable_id.aemeasurable,
        (hmap 0).trans Measure.map_id.symm⟩
    exact h4.integral_eq
  rw [h3] at h2
  exact h2

/-- **Law of large numbers for mixtures** (Gilboa, p. 66): when the variables are i.i.d. given a
parameter `θ` in an arbitrary space, with a finite mean for almost every `θ`, the sample average
converges with probability one to the conditional mean `∫ y ∂(κ θ)` given the parameter. The
statement is about the joint law of the parameter and the sequence. -/
theorem claim_6_3_3_lln_mixture (μ : Measure Θ) [IsProbabilityMeasure μ] (κ : Kernel Θ ℝ)
    [IsMarkovKernel κ] (hint : ∀ᵐ θ ∂μ, Integrable (fun y => y) (κ θ)) :
    ∀ᵐ q ∂(μ ⊗ₘ iidKernel κ), Tendsto (sampleMean q.2) atTop (𝓝 (∫ y, y ∂(κ q.1))) := by
  have hg : Measurable (fun θ => ∫ y, y ∂(κ θ)) :=
    (StronglyMeasurable.integral_kernel (κ := κ) stronglyMeasurable_id).measurable
  have hm : MeasurableSet {q : Θ × (ℕ → ℝ) |
      Tendsto (sampleMean q.2) atTop (𝓝 (∫ y, y ∂(κ q.1)))} :=
    measurableSet_tendsto_fun (fun n => (measurable_sampleMean n).comp measurable_snd)
      (hg.comp measurable_fst)
  rw [Measure.ae_compProd_iff hm]
  filter_upwards [hint] with θ hθ using iid_sampleMean_tendsto κ hθ

/-- The limit of the sample averages of a sequence, as a point of `[0, 1]`. The upper limit is used
so that it is defined for every sequence. -/
noncomputable def limitFrequency (x : ℕ → ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (limsup (sampleMean x) atTop)

/-- The limit frequency is a measurable function of the sequence. -/
theorem measurable_limitFrequency : Measurable limitFrequency :=
  continuous_projIcc.measurable.comp (Measurable.limsup measurable_sampleMean)

/-- When the sample averages converge to a point of `[0, 1]`, this point is the limit frequency. -/
theorem limitFrequency_eq {x : ℕ → ℝ} {p : unitInterval}
    (h : Tendsto (sampleMean x) atTop (𝓝 (p : ℝ))) : limitFrequency x = p := by
  rw [limitFrequency, h.limsup_eq, Set.projIcc_val]

/-- Given the parameter `p`, the sample average of the 0-1 variables converges to `p` with
probability one. -/
theorem coin_sampleMean_tendsto (p : unitInterval) :
    ∀ᵐ x ∂(iidKernel bernoulliKernel p), Tendsto (sampleMean x) atTop (𝓝 (p : ℝ)) := by
  have h := iid_sampleMean_tendsto bernoulliKernel (θ := p)
    (by rw [bernoulliKernel_apply]; exact integrable_bernoulliMeasure 1 0 p _)
  rwa [bernoulliKernel_mean] at h

/-- In the joint law of the parameter and the 0-1 variables, the sample average converges to the
parameter with probability one. -/
theorem claim_6_3_3_lln_coin_mixture (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    ∀ᵐ q ∂(μ ⊗ₘ iidKernel bernoulliKernel), Tendsto (sampleMean q.2) atTop (𝓝 (q.1 : ℝ)) := by
  have h := claim_6_3_3_lln_mixture μ bernoulliKernel (Eventually.of_forall fun p => by
    rw [bernoulliKernel_apply]; exact integrable_bernoulliMeasure 1 0 p _)
  simpa only [bernoulliKernel_mean] using h

/-- The joint law of the limit frequency and the sequence, under a mixture of Bernoulli sequences,
is the joint law of the parameter and the sequence. -/
theorem coinMixture_map_limitFrequency (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    (coinMixture μ).map (fun x => (limitFrequency x, x)) = μ ⊗ₘ iidKernel bernoulliKernel := by
  have hL := measurable_limitFrequency
  rw [coinMixture, mixture_eq_snd, Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← Measure.map_id (μ := μ ⊗ₘ iidKernel bernoulliKernel)]
  refine Measure.map_congr ?_
  filter_upwards [claim_6_3_3_lln_coin_mixture μ] with q hq
  simp [limitFrequency_eq hq]

/-- The mixing measure is the law of the limit frequency. -/
theorem coinMixture_limitFrequency_law (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    (coinMixture μ).map limitFrequency = μ := by
  have hL := measurable_limitFrequency
  have h := congrArg (Measure.map Prod.fst) (coinMixture_map_limitFrequency μ)
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h.trans (Measure.fst_compProd μ _)

/-- **The mixing measure is unique**: different measures on `[0, 1]` give different laws of the
sequence of 0-1 variables. -/
theorem coinMixture_injective {μ ν : Measure unitInterval} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : coinMixture μ = coinMixture ν) : μ = ν := by
  rw [← coinMixture_limitFrequency_law μ, h, coinMixture_limitFrequency_law ν]

end Gilboa.Exchangeability
