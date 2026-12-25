/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.ParallelComp
import StrzaleckiBayesianChoice.BayesModel
import StrzaleckiRandomUtility.ComparativeJudgment

/-!
# Normal updating

Strzalecki, *Stochastic Choice Theory*, Section 5.2.3 (pp. 72-73): Bayes' rule for a normal prior
`N(m₀, v₀)` and a message equal to the state plus independent noise `N(0, v)`.

* `claim_5_2_normal_posterior`: the posterior is `N(μ₁(m), σ₁²)`; `claim_5_2_normal_message_law` and
  `claim_5_2_normal_mean_law`: the message has the law `N(m₀, v₀ + v)` and the posterior mean the
  law `N(m₀, v₀ - σ₁²)`.
* `claim_5_2_noise_to_zero`, `claim_5_2_noise_to_infinity`: the two limits.
* `isPosterior_normalPair`: the same for two independent components.

All variances are positive numbers `v₀`, `v` in `ℝ≥0`; in the book `v₀ = σ₀²` and `v = σ_ε²`.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility
open scoped NNReal

/-- The posterior variance `σ₁² = (1 / σ₀² + 1 / σ_ε²)⁻¹` (Strzalecki, p. 73). -/
noncomputable def posteriorVar (v₀ v : ℝ≥0) : ℝ≥0 := (v₀⁻¹ + v⁻¹)⁻¹

/-- The posterior mean `μ₁(m) = σ₁² (μ₀ / σ₀² + m / σ_ε²)` (Strzalecki, p. 73). -/
noncomputable def posteriorMean (m₀ : ℝ) (v₀ v : ℝ≥0) (m : ℝ) : ℝ :=
  posteriorVar v₀ v * (m₀ / v₀ + m / v)

theorem posteriorVar_eq {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) :
    posteriorVar v₀ v = v₀ * v / (v₀ + v) := by
  rw [posteriorVar, inv_add_inv h₀ h, inv_div]

theorem posteriorVar_ne_zero {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) : posteriorVar v₀ v ≠ 0 := by
  rw [posteriorVar]
  exact inv_ne_zero fun h => inv_ne_zero h₀ (add_eq_zero.1 h).1

/-- **The posterior mean is a weighted average** of the prior mean and the message (Strzalecki,
p. 73): the weight on the message is `σ₀² / (σ₀² + σ_ε²)`. -/
theorem claim_5_2_weighted_average {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (m₀ m : ℝ) :
    posteriorMean m₀ v₀ v m = (v / (v₀ + v) : ℝ) * m₀ + (v₀ / (v₀ + v) : ℝ) * m := by
  have h1 : (0 : ℝ) < v₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  have h2 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)
  rw [posteriorMean, posteriorVar_eq h₀ h]
  push_cast
  field_simp

/-- **A noisy message gets no weight** (Strzalecki, p. 73): the posterior mean converges to the
prior mean if the variance of the noise goes to infinity. -/
theorem claim_5_2_noise_to_infinity {v₀ : ℝ≥0} (h₀ : v₀ ≠ 0) (m₀ m : ℝ) :
    Filter.Tendsto (fun v => posteriorMean m₀ v₀ v m) Filter.atTop (nhds m₀) := by
  have h1 : (0 : ℝ) < v₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  have h2 : Filter.Tendsto (fun v : ℝ≥0 => (v : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 Filter.tendsto_id)
  have h3 : Filter.Tendsto (fun v : ℝ≥0 => ((v₀ : ℝ)⁻¹ + (v : ℝ)⁻¹)⁻¹ * (m₀ / v₀ + m * (v : ℝ)⁻¹))
      Filter.atTop (nhds (((v₀ : ℝ)⁻¹ + 0)⁻¹ * (m₀ / v₀ + m * 0))) :=
    ((h2.const_add _).inv₀ (by simpa using h1.ne')).mul ((h2.const_mul m).const_add _)
  have h4 : ((v₀ : ℝ)⁻¹ + 0)⁻¹ * (m₀ / v₀ + m * 0) = m₀ := by
    field_simp
    ring
  rw [h4] at h3
  refine h3.congr fun v => ?_
  rw [posteriorMean, posteriorVar, div_eq_mul_inv m]
  push_cast
  rfl

/-- **A precise message gets all the weight** (Strzalecki, p. 73): the posterior mean converges to
the message if the variance of the noise goes to zero. -/
theorem claim_5_2_noise_to_zero {v₀ : ℝ≥0} (h₀ : v₀ ≠ 0) (m₀ m : ℝ) :
    Filter.Tendsto (fun v => posteriorMean m₀ v₀ v m) (nhdsWithin 0 {0}ᶜ) (nhds m) := by
  have h1 : (0 : ℝ) < v₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  have h2 : Filter.Tendsto (fun v : ℝ≥0 => (v : ℝ)) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
  have h5 : (v₀ : ℝ) + 0 ≠ 0 := by simpa using h1.ne'
  have h3 := ((h2.div (h2.const_add (v₀ : ℝ)) h5).mul_const m₀).add
    (((tendsto_const_nhds (x := (v₀ : ℝ))).div (h2.const_add (v₀ : ℝ)) h5).mul_const m)
  have h4 : (0 : ℝ) / (v₀ + 0) * m₀ + v₀ / (v₀ + 0) * m = m := by
    field_simp
    ring
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (claim_5_2_weighted_average h₀ hv m₀ m).symm

/-! ### The posterior is normal -/

/-- The experiment that adds independent noise with law `N(0, v)` to the state. -/
noncomputable def noiseKernel (v : ℝ≥0) : Kernel ℝ ℝ :=
  ⟨fun θ => gaussianReal θ v, measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)⟩

theorem noiseKernel_apply (v : ℝ≥0) (θ : ℝ) : noiseKernel v θ = gaussianReal θ v := rfl

/-- The message is the state plus noise: `N(θ, v)` is the law of `θ + ε` with `ε ∼ N(0, v)`. -/
theorem noiseKernel_eq_map (v : ℝ≥0) (θ : ℝ) :
    noiseKernel v θ = (gaussianReal 0 v).map fun e => θ + e := by
  rw [gaussianReal_map_const_add, zero_add, noiseKernel_apply]

theorem isMarkovKernel_noiseKernel (v : ℝ≥0) : IsMarkovKernel (noiseKernel v) :=
  ⟨fun θ => by
    rw [noiseKernel_apply]
    infer_instance⟩

theorem measurable_posteriorMean (m₀ : ℝ) (v₀ v : ℝ≥0) : Measurable (posteriorMean m₀ v₀ v) := by
  unfold posteriorMean
  fun_prop

/-- The kernel `m ↦ N(μ₁(m), σ₁²)`. -/
noncomputable def normalPosterior (m₀ : ℝ) (v₀ v : ℝ≥0) : Kernel ℝ ℝ :=
  ⟨fun m => gaussianReal (posteriorMean m₀ v₀ v m) (posteriorVar v₀ v),
    measurable_gaussianReal.comp ((measurable_posteriorMean m₀ v₀ v).prodMk measurable_const)⟩

theorem normalPosterior_apply (m₀ : ℝ) (v₀ v : ℝ≥0) (m : ℝ) : normalPosterior m₀ v₀ v m =
    gaussianReal (posteriorMean m₀ v₀ v m) (posteriorVar v₀ v) := rfl

theorem isMarkovKernel_normalPosterior (m₀ : ℝ) (v₀ v : ℝ≥0) :
    IsMarkovKernel (normalPosterior m₀ v₀ v) :=
  ⟨fun m => by
    rw [normalPosterior_apply]
    infer_instance⟩

/-- **The joint density of state and message factors in two ways**: prior times likelihood is the
density of the message times the posterior density. -/
theorem gaussianPDF_mul {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (m₀ θ m : ℝ) :
    gaussianPDF m₀ v₀ θ * gaussianPDF θ v m = gaussianPDF m₀ (v₀ + v) m *
      gaussianPDF (posteriorMean m₀ v₀ v m) (posteriorVar v₀ v) θ := by
  have h1 : (0 : ℝ) < v₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  have h2 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)
  have h3 : (0 : ℝ) < v₀ + v := by linarith
  have hpi := Real.pi_pos
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (√(2 * Real.pi * (v₀ + v : ℝ≥0)))⁻¹,
    ← Real.exp_add, ← Real.exp_add, ← mul_inv, ← mul_inv,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    claim_5_2_weighted_average h₀ h, posteriorVar_eq h₀ h]
  push_cast
  congr 1
  · congr 2
    field_simp
  · congr 1
    field_simp
    ring

/-- **The law of the message** is `N(m₀, v₀ + v)`. -/
theorem claim_5_2_normal_message_law {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (m₀ : ℝ) :
    noiseKernel v ∘ₘ gaussianReal m₀ v₀ = gaussianReal m₀ (v₀ + v) := by
  have h2 : v₀ + v ≠ 0 := fun hn => h₀ (add_eq_zero.1 hn).1
  have hm : Measurable (Function.uncurry fun θ m : ℝ =>
      gaussianPDF m₀ v₀ θ * gaussianPDF θ v m) :=
    ((measurable_gaussianPDF m₀ v₀).comp measurable_fst).mul
      (measurable_uncurry_gaussianPDF.comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  ext F hF
  rw [Measure.bind_apply hF (noiseKernel v).aemeasurable, gaussianReal_of_var_ne_zero _ h₀,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      ((noiseKernel v).measurable_coe hF), gaussianReal_apply _ h2]
  have h3 : ∀ θ, (gaussianPDF m₀ v₀ * fun θ => noiseKernel v θ F) θ =
      ∫⁻ m in F, gaussianPDF m₀ v₀ θ * gaussianPDF θ v m := by
    intro θ
    rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), ← gaussianReal_apply _ h]
    rfl
  simp only [h3]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun m => ?_
  rw [lintegral_congr fun θ => gaussianPDF_mul h₀ h m₀ θ m,
    lintegral_const_mul _ (measurable_gaussianPDF _ _),
    lintegral_gaussianPDF_eq_one _ (posteriorVar_ne_zero h₀), mul_one]

/-- **Bayes' rule for normal distributions** (Strzalecki, p. 73): with prior `N(m₀, v₀)` and a
message with law `N(θ, v)` in state `θ`, the posterior is normal with mean `μ₁(m)` and with the
variance `σ₁²`, which does not depend on the message. -/
theorem claim_5_2_normal_posterior {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (m₀ : ℝ) :
    IsPosterior (gaussianReal m₀ v₀) (noiseKernel v) (normalPosterior m₀ v₀ v) := by
  have i1 := isMarkovKernel_noiseKernel v
  have i2 := isMarkovKernel_normalPosterior m₀ v₀ v
  have hb : Measurable (Function.uncurry fun θ m : ℝ => gaussianPDF θ v m) :=
    measurable_uncurry_gaussianPDF.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hbm : ∀ m, Measurable fun θ => gaussianPDF θ v m := fun m =>
    hb.of_uncurry_right
  have h1 : ∀ m, ∫⁻ θ, gaussianPDF θ v m ∂gaussianReal m₀ v₀ = gaussianPDF m₀ (v₀ + v) m := by
    intro m
    rw [gaussianReal_of_var_ne_zero _ h₀,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (hbm m),
      lintegral_congr fun θ => (Pi.mul_apply _ _ θ).trans (gaussianPDF_mul h₀ h m₀ θ m),
      lintegral_const_mul _ (measurable_gaussianPDF _ _),
      lintegral_gaussianPDF_eq_one _ (posteriorVar_ne_zero h₀), mul_one]
  refine isPosterior_of_density (ν := volume) hb (fun θ => ?_) fun m hm hm' => ?_
  · rw [noiseKernel_apply, gaussianReal_of_var_ne_zero _ h]
  · rw [h1] at hm hm' ⊢
    rw [normalPosterior_apply, gaussianReal_of_var_ne_zero _ (posteriorVar_ne_zero h₀),
      gaussianReal_of_var_ne_zero _ h₀, ← withDensity_mul _ (measurable_gaussianPDF _ _) (hbm m)]
    have h2 : (gaussianPDF m₀ v₀ * fun θ => gaussianPDF θ v m) = gaussianPDF m₀ (v₀ + v) m •
        gaussianPDF (posteriorMean m₀ v₀ v m) (posteriorVar v₀ v) :=
      funext fun θ => by rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF_mul h₀ h]
    rw [h2, withDensity_smul _ (measurable_gaussianPDF _ _), smul_smul,
      ENNReal.inv_mul_cancel hm hm', one_smul]

/-- **Every distribution over posteriors in this model is concentrated on normal distributions with
the variance `σ₁²`** (Strzalecki, p. 73): this holds for every version of the posterior. -/
theorem claim_5_2_normal_ae {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (m₀ : ℝ) {q : Kernel ℝ ℝ}
    [IsMarkovKernel q] (hq : IsPosterior (gaussianReal m₀ v₀) (noiseKernel v) q) :
    ∀ᵐ m ∂(noiseKernel v ∘ₘ gaussianReal m₀ v₀),
      q m = gaussianReal (posteriorMean m₀ v₀ v m) (posteriorVar v₀ v) := by
  have i1 := isMarkovKernel_noiseKernel v
  have i2 := isMarkovKernel_normalPosterior m₀ v₀ v
  filter_upwards [hq.ae_eq (claim_5_2_normal_posterior h₀ h m₀)] with m hm
  rw [hm, normalPosterior_apply]

/-- **The distribution of the posterior mean** is `N(m₀, v₀ - σ₁²)` (Strzalecki, p. 73). -/
theorem claim_5_2_normal_mean_law {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (m₀ : ℝ) :
    (noiseKernel v ∘ₘ gaussianReal m₀ v₀).map (posteriorMean m₀ v₀ v) =
      gaussianReal m₀ (v₀ - posteriorVar v₀ v) ∧ posteriorVar v₀ v < v₀ := by
  have h1 : (0 : ℝ) < v₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  have h2 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)
  have hlt : posteriorVar v₀ v < v₀ := by
    rw [← NNReal.coe_lt_coe, posteriorVar_eq h₀ h]
    push_cast
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  refine ⟨?_, hlt⟩
  have h3 : posteriorMean m₀ v₀ v = (fun x => (v / (v₀ + v) : ℝ) * m₀ + x) ∘
      fun m => (v₀ / (v₀ + v) : ℝ) * m := funext fun m => claim_5_2_weighted_average h₀ h m₀ m
  rw [claim_5_2_normal_message_law h₀ h, h3, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · field_simp
  · rw [← NNReal.coe_inj, NNReal.coe_sub hlt.le, posteriorVar_eq h₀ h]
    push_cast
    field_simp
    ring

/-! ### Two independent components -/

/-- The law of the difference of two independent normal variables, as a probability:
`P(y < x) = Φ((a - b) / √(v + w))` for `x ∼ N(a, v)` and `y ∼ N(b, w)`. -/
theorem normal_compare {v w : ℝ≥0} (hv : v ≠ 0) (a b : ℝ) :
    ((gaussianReal a v).prod (gaussianReal b w)).real {z | z.2 < z.1} =
      normalCDF ((a - b) / √(v + w)) := by
  have hvw : v + w ≠ 0 := fun hn => hv (add_eq_zero.1 hn).1
  have hs : (0 : ℝ) < v + w := by
    exact_mod_cast pos_iff_ne_zero.2 hvw
  have hs' : 0 < √(v + w : ℝ) := Real.sqrt_pos.2 hs
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  -- the law of `y - x`
  have h1 : ((gaussianReal a v).prod (gaussianReal b w)).map (fun z : ℝ × ℝ => -z.1 + z.2) =
      gaussianReal (-a + b) (v + w) := by
    rw [← gaussianReal_conv_gaussianReal, Measure.conv, ← gaussianReal_map_neg]
    have h2 : ((gaussianReal a v).map fun x => -x).prod (gaussianReal b w) =
        ((gaussianReal a v).prod (gaussianReal b w)).map (Prod.map (fun x => -x) id) := by
      rw [← Measure.map_prod_map _ _ measurable_neg measurable_id, Measure.map_id]
    rw [h2, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have h3 : gaussianReal (-a + b) (v + w) =
      (gaussianReal 0 1).map fun x => (-a + b) + √(v + w : ℝ) * x := by
    have h4 : (fun x => (-a + b) + √(v + w : ℝ) * x) =
      (fun x => (-a + b) + x) ∘ fun x => √(v + w : ℝ) * x := rfl
    rw [h4, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · ring
    · rw [← NNReal.coe_inj]
      push_cast
      rw [mul_one]
      exact (Real.sq_sqrt hs.le).symm
  have h5 : {z : ℝ × ℝ | z.2 < z.1} = (fun z : ℝ × ℝ => -z.1 + z.2) ⁻¹' Set.Iio 0 := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  rw [h5, ← map_measureReal_apply (by fun_prop) measurableSet_Iio, h1, h3,
    map_measureReal_apply (by fun_prop) measurableSet_Iio, normalCDF]
  have h6 : (fun x => (-a + b) + √(v + w : ℝ) * x) ⁻¹' Set.Iio 0 =
      Set.Iio ((a - b) / √(v + w : ℝ)) := by
    ext x
    rw [Set.mem_preimage, Set.mem_Iio, Set.mem_Iio, lt_div_iff₀ hs']
    constructor <;> intro h <;> linarith
  rw [h6]
  exact measureReal_congr Iio_ae_eq_Iic

/-- The experiment with two independent noisy messages. -/
noncomputable def noisePair (v : ℝ≥0) : Kernel (ℝ × ℝ) (ℝ × ℝ) := noiseKernel v ∥ₖ noiseKernel v

/-- The product of the two normal posteriors. -/
noncomputable def normalPairPosterior (ml mr : ℝ) (v₀ v : ℝ≥0) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  normalPosterior ml v₀ v ∥ₖ normalPosterior mr v₀ v

theorem noisePair_apply (v : ℝ≥0) (θ : ℝ × ℝ) :
    noisePair v θ = (gaussianReal θ.1 v).prod (gaussianReal θ.2 v) := by
  have := isMarkovKernel_noiseKernel v
  exact Kernel.parallelComp_apply _ _ _

theorem normalPairPosterior_apply (ml mr : ℝ) (v₀ v : ℝ≥0) (m : ℝ × ℝ) :
    normalPairPosterior ml mr v₀ v m =
      (gaussianReal (posteriorMean ml v₀ v m.1) (posteriorVar v₀ v)).prod
        (gaussianReal (posteriorMean mr v₀ v m.2) (posteriorVar v₀ v)) := by
  have := isMarkovKernel_normalPosterior ml v₀ v
  have := isMarkovKernel_normalPosterior mr v₀ v
  exact Kernel.parallelComp_apply _ _ _

theorem isMarkovKernel_noisePair (v : ℝ≥0) : IsMarkovKernel (noisePair v) :=
  ⟨fun θ => by
    rw [noisePair_apply]
    infer_instance⟩

theorem isMarkovKernel_normalPairPosterior (ml mr : ℝ) (v₀ v : ℝ≥0) :
    IsMarkovKernel (normalPairPosterior ml mr v₀ v) :=
  ⟨fun θ => by
    rw [normalPairPosterior_apply]
    infer_instance⟩

/-- **Bayes' rule for two independent normal components** (Strzalecki, pp. 72-73): the posterior is
the product of the two normal posteriors. The prior means may be different. -/
theorem isPosterior_normalPair {v₀ v : ℝ≥0} (h₀ : v₀ ≠ 0) (h : v ≠ 0) (ml mr : ℝ) :
    IsPosterior ((gaussianReal ml v₀).prod (gaussianReal mr v₀)) (noisePair v)
      (normalPairPosterior ml mr v₀ v) := by
  have i1 := isMarkovKernel_noisePair v
  have i2 := isMarkovKernel_normalPairPosterior ml mr v₀ v
  have hb1 : Measurable (Function.uncurry fun θ m : ℝ => gaussianPDF θ v m) :=
    measurable_uncurry_gaussianPDF.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hb : Measurable (Function.uncurry fun (θ m : ℝ × ℝ) =>
      gaussianPDF θ.1 v m.1 * gaussianPDF θ.2 v m.2) := by
    have c1 : Measurable fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.1, z.2.1) := by fun_prop
    have c2 : Measurable fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.2, z.2.2) := by fun_prop
    have d1 : Measurable fun z : (ℝ × ℝ) × ℝ × ℝ => gaussianPDF z.1.1 v z.2.1 := by
      simpa only [Function.comp_def, Function.uncurry] using hb1.comp c1
    have d2 : Measurable fun z : (ℝ × ℝ) × ℝ × ℝ => gaussianPDF z.1.2 v z.2.2 := by
      simpa only [Function.comp_def, Function.uncurry] using hb1.comp c2
    simpa only [Function.uncurry_def, Pi.mul_def] using d1.mul d2
  have hp : (gaussianReal ml v₀).prod (gaussianReal mr v₀) = (volume.prod volume).withDensity
      fun θ : ℝ × ℝ => gaussianPDF ml v₀ θ.1 * gaussianPDF mr v₀ θ.2 := by
    rw [gaussianReal_of_var_ne_zero _ h₀, gaussianReal_of_var_ne_zero _ h₀,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  have hmp : ∀ (a b : ℝ) (w : ℝ≥0), Measurable fun θ : ℝ × ℝ =>
      gaussianPDF a w θ.1 * gaussianPDF b w θ.2 := fun a b w =>
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul
      ((measurable_gaussianPDF _ _).comp measurable_snd)
  have hbm : ∀ m : ℝ × ℝ, Measurable fun θ : ℝ × ℝ =>
      gaussianPDF θ.1 v m.1 * gaussianPDF θ.2 v m.2 := fun m =>
    hb.of_uncurry_right
  -- the joint density factors
  have key : ∀ m θ : ℝ × ℝ, (gaussianPDF ml v₀ θ.1 * gaussianPDF mr v₀ θ.2) *
      (gaussianPDF θ.1 v m.1 * gaussianPDF θ.2 v m.2) =
        (gaussianPDF ml (v₀ + v) m.1 * gaussianPDF mr (v₀ + v) m.2) *
          (gaussianPDF (posteriorMean ml v₀ v m.1) (posteriorVar v₀ v) θ.1 *
            gaussianPDF (posteriorMean mr v₀ v m.2) (posteriorVar v₀ v) θ.2) := by
    intro m θ
    rw [mul_mul_mul_comm, gaussianPDF_mul h₀ h, gaussianPDF_mul h₀ h, mul_mul_mul_comm]
  have hv := posteriorVar_ne_zero (v := v) h₀
  have h1 : ∀ m : ℝ × ℝ, ∫⁻ θ, gaussianPDF θ.1 v m.1 * gaussianPDF θ.2 v m.2
      ∂(gaussianReal ml v₀).prod (gaussianReal mr v₀) =
        gaussianPDF ml (v₀ + v) m.1 * gaussianPDF mr (v₀ + v) m.2 := by
    intro m
    rw [hp, lintegral_withDensity_eq_lintegral_mul _ (hmp _ _ _) (hbm m),
      lintegral_congr fun θ => (Pi.mul_apply _ _ θ).trans (key m θ),
      lintegral_const_mul _ (hmp _ _ _), lintegral_prod_mul
      (measurable_gaussianPDF _ _).aemeasurable (measurable_gaussianPDF _ _).aemeasurable,
      lintegral_gaussianPDF_eq_one _ hv, lintegral_gaussianPDF_eq_one _ hv, mul_one, mul_one]
  refine isPosterior_of_density (ν := volume.prod volume) hb (fun θ => ?_) fun m hm hm' => ?_
  · rw [noisePair_apply, gaussianReal_of_var_ne_zero _ h, gaussianReal_of_var_ne_zero _ h,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  · rw [h1] at hm hm' ⊢
    rw [normalPairPosterior_apply, gaussianReal_of_var_ne_zero _ hv,
      gaussianReal_of_var_ne_zero _ hv,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), hp,
      ← withDensity_mul _ (hmp _ _ _) (hbm m)]
    have h2 : ((fun θ : ℝ × ℝ => gaussianPDF ml v₀ θ.1 * gaussianPDF mr v₀ θ.2) *
        fun θ : ℝ × ℝ => gaussianPDF θ.1 v m.1 * gaussianPDF θ.2 v m.2) =
          (gaussianPDF ml (v₀ + v) m.1 * gaussianPDF mr (v₀ + v) m.2) • fun θ : ℝ × ℝ =>
            gaussianPDF (posteriorMean ml v₀ v m.1) (posteriorVar v₀ v) θ.1 *
              gaussianPDF (posteriorMean mr v₀ v m.2) (posteriorVar v₀ v) θ.2 :=
      funext fun θ => by rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, key]
    rw [h2, withDensity_smul _ (hmp _ _ _), smul_smul, ENNReal.inv_mul_cancel hm hm', one_smul]

end Strzalecki.BayesianChoice
