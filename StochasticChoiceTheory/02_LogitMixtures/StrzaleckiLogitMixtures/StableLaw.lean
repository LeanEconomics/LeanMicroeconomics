/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Positive stable distributions

A tool for nested logit (Strzalecki, *Stochastic Choice Theory*, Section 3.4 and Appendix A.3.1):
for `0 < θ ≤ 1` there is a probability distribution on the positive numbers with Laplace transform
`E e^{-sW} = e^{-s^θ}`. It is not in Mathlib.

Construction: `∫₀^∞ (1 - exp(-s w^{-1/θ})) dw = s^θ J` for a finite constant `J > 0`. Hence the sum
of `n` independent variables `k U^{-1/θ}`, with `U` uniform on `(0, n)` and a suitable constant `k`,
has a Laplace transform that converges to `e^{-s^θ}`. The distributions of `e^{-sum}` on the compact
interval `[0, 1]` have a cluster point, and minus the logarithm of the limit is the required
variable.
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory Filter Topology

/-- The integrand `1 - exp(-s w^{-1/θ})`. -/
noncomputable def stableIntegrand (θ s w : ℝ) : ℝ := 1 - Real.exp (-(s * w ^ (-(1 / θ))))

theorem measurable_stableIntegrand (θ s : ℝ) : Measurable (stableIntegrand θ s) := by
  unfold stableIntegrand
  fun_prop

theorem stableIntegrand_mem {θ s w : ℝ} (hs : 0 ≤ s) (hw : 0 < w) :
    0 ≤ stableIntegrand θ s w ∧ stableIntegrand θ s w ≤ 1 ∧
      stableIntegrand θ s w ≤ s * w ^ (-(1 / θ)) := by
  have h1 : 0 ≤ s * w ^ (-(1 / θ)) := mul_nonneg hs (Real.rpow_nonneg hw.le _)
  have h2 : Real.exp (-(s * w ^ (-(1 / θ)))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 := Real.exp_pos (-(s * w ^ (-(1 / θ))))
  have h4 := Real.add_one_le_exp (-(s * w ^ (-(1 / θ))))
  unfold stableIntegrand
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem integrableOn_stableIntegrand {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hs : 0 ≤ s) :
    IntegrableOn (stableIntegrand θ s) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := 1) (by simp)
      (measurable_stableIntegrand θ s).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    obtain ⟨h2, h3, -⟩ := stableIntegrand_mem (θ := θ) hs hw.1
    rwa [Real.norm_eq_abs, abs_of_nonneg h2]
  · have h2 : -(1 / θ) < -1 := neg_lt_neg ((one_lt_div h0).2 h1)
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt h2 one_pos).const_mul s)
      (measurable_stableIntegrand θ s).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    obtain ⟨h2, -, h3⟩ := stableIntegrand_mem (θ := θ) hs (one_pos.trans hw)
    rwa [Real.norm_eq_abs, abs_of_nonneg h2]

/-- The constant `J = ∫₀^∞ (1 - exp(-w^{-1/θ})) dw`. -/
noncomputable def stableConst (θ : ℝ) : ℝ := ∫ w in Set.Ioi 0, stableIntegrand θ 1 w

theorem stableConst_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : 0 < stableConst θ := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] stableIntegrand θ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact (stableIntegrand_mem zero_le_one hw).1
  rw [stableConst, integral_pos_iff_support_of_nonneg_ae hnn
    (integrableOn_stableIntegrand h0 h1 zero_le_one)]
  have h2 : Set.Ioi (0 : ℝ) ⊆ Function.support (stableIntegrand θ 1) := fun w hw => by
    have h3 : 0 < (w : ℝ) ^ (-(1 / θ)) := Real.rpow_pos_of_pos hw _
    have h4 : Real.exp (-(1 * w ^ (-(1 / θ)))) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact (sub_pos.2 h4).ne'
  refine lt_of_lt_of_le ?_ (measure_mono h2)
  rw [Measure.restrict_apply_self]
  simp

/-- **The scaling property**: `∫₀^∞ (1 - exp(-s w^{-1/θ})) dw = s^θ J`. -/
theorem integral_stableIntegrand {θ s : ℝ} (h0 : 0 < θ) (hs : 0 < s) :
    ∫ w in Set.Ioi 0, stableIntegrand θ s w = s ^ θ * stableConst θ := by
  have hb : 0 < s ^ θ := Real.rpow_pos_of_pos hs θ
  have h1 := integral_comp_mul_left_Ioi (stableIntegrand θ s) 0 hb
  rw [mul_zero, smul_eq_mul] at h1
  have h2 : ∫ w in Set.Ioi 0, stableIntegrand θ s (s ^ θ * w) = stableConst θ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have h3 : s * (s ^ θ * w) ^ (-(1 / θ)) = 1 * w ^ (-(1 / θ)) := by
      rw [Real.mul_rpow hb.le (le_of_lt hw), ← Real.rpow_mul hs.le, ← mul_assoc]
      have : θ * -(1 / θ) = -1 := by field_simp
      rw [this, Real.rpow_neg_one, mul_inv_cancel₀ hs.ne']
    simp only [stableIntegrand, h3]
  rw [h2] at h1
  rw [h1]
  field_simp

/-- The normalising constant `k` with `k^θ J = 1`. -/
noncomputable def stableScale (θ : ℝ) : ℝ := stableConst θ ^ (-(1 / θ))

theorem stableScale_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : 0 < stableScale θ :=
  Real.rpow_pos_of_pos (stableConst_pos h0 h1) _

theorem integral_stableIntegrand_scale {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hs : 0 < s) :
    ∫ w in Set.Ioi 0, stableIntegrand θ (s * stableScale θ) w = s ^ θ := by
  have hJ := stableConst_pos h0 h1
  rw [integral_stableIntegrand h0 (mul_pos hs (stableScale_pos h0 h1)),
    Real.mul_rpow hs.le (stableScale_pos h0 h1).le, stableScale, ← Real.rpow_mul hJ.le]
  have : -(1 / θ) * θ = -1 := by field_simp
  rw [this, Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hJ.ne', mul_one]

/-! ### The approximating distributions -/

/-- The uniform distribution on `(0, n + 1]`. -/
noncomputable def longUniform (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal ((n : ℝ) + 1)⁻¹ • volume.restrict (Set.Ioc 0 ((n : ℝ) + 1))

theorem isProbabilityMeasure_longUniform (n : ℕ) : IsProbabilityMeasure (longUniform n) := by
  have h : (0 : ℝ) < n + 1 := by positivity
  refine ⟨?_⟩
  rw [longUniform, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 h.le), inv_mul_cancel₀ h.ne',
    ENNReal.ofReal_one]

/-- The factor `exp(-k |w|^{-1/θ})` in `[0, 1]`. -/
noncomputable def stableFactor (θ w : ℝ) : ℝ := Real.exp (-(|stableScale θ| * |w| ^ (-(1 / θ))))

theorem measurable_stableFactor (θ : ℝ) : Measurable (stableFactor θ) := by
  unfold stableFactor
  fun_prop

theorem stableFactor_mem (θ w : ℝ) : 0 < stableFactor θ w ∧ stableFactor θ w ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))⟩

/-- The product of the factors, a point of `[0, 1]`. -/
noncomputable def stableProd (θ : ℝ) (n : ℕ) (w : Fin (n + 1) → ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨∏ i, stableFactor θ (w i), Finset.prod_nonneg fun _ _ => (stableFactor_mem θ _).1.le,
    Finset.prod_le_one₀ (fun _ _ => (stableFactor_mem θ _).1.le)
      fun _ _ => (stableFactor_mem θ _).2⟩

theorem measurable_stableProd (θ : ℝ) (n : ℕ) : Measurable (stableProd θ n) :=
  Measurable.subtype_mk (Finset.measurable_fun_prod _ fun i _ =>
    (measurable_stableFactor θ).comp (measurable_pi_apply i))

/-- The distribution of the product of the factors. -/
noncomputable def stableApprox (θ : ℝ) (n : ℕ) : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨(Measure.pi fun _ : Fin (n + 1) => longUniform n).map (stableProd θ n), by
    have := isProbabilityMeasure_longUniform n
    infer_instance⟩

/-- The moments of the approximating distributions. -/
theorem integral_stableApprox {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hs : 0 < s) (n : ℕ) :
    ∫ z, (z : ℝ) ^ s ∂(stableApprox θ n : Measure (Set.Icc (0 : ℝ) 1)) =
      (1 + -(((n : ℝ) + 1)⁻¹ * ∫ w in Set.Ioc 0 ((n : ℝ) + 1),
        stableIntegrand θ (s * stableScale θ) w)) ^ (n + 1) := by
  have := isProbabilityMeasure_longUniform n
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hk := stableScale_pos h0 h1
  have h2 : ∫ z, (z : ℝ) ^ s ∂(stableApprox θ n : Measure (Set.Icc (0 : ℝ) 1)) =
      ∫ w, ∏ i, stableFactor θ (w i) ^ s ∂Measure.pi fun _ : Fin (n + 1) => longUniform n := by
    refine (integral_map (measurable_stableProd θ n).aemeasurable
      (by fun_prop : Measurable fun z : Set.Icc (0 : ℝ) 1 =>
        (z : ℝ) ^ s).aestronglyMeasurable).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    exact (Real.finsetProd_rpow Finset.univ (fun i => stableFactor θ (w i))
      (fun i _ => (stableFactor_mem θ (w i)).1.le) s).symm
  rw [h2, integral_fintype_prod_eq_prod (fun _ w => stableFactor θ w ^ s), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  have hint : IntegrableOn (stableIntegrand θ (s * stableScale θ)) (Set.Ioc 0 ((n : ℝ) + 1)) :=
    (integrableOn_stableIntegrand h0 h1 (mul_pos hs hk).le).mono_set Set.Ioc_subset_Ioi_self
  rw [longUniform, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hn.le), smul_eq_mul]
  have h3 : ∫ w in Set.Ioc 0 ((n : ℝ) + 1), stableFactor θ w ^ s =
      ∫ w in Set.Ioc 0 ((n : ℝ) + 1), (1 - stableIntegrand θ (s * stableScale θ) w) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
    simp only [stableFactor, stableIntegrand, abs_of_pos hk, abs_of_pos hw.1, ← Real.exp_mul,
      sub_sub_cancel]
    congr 1
    ring
  rw [h3, integral_sub (integrable_const _) hint, setIntegral_const, Measure.real, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hn.le, smul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hn.ne',
    sub_eq_add_neg]

/-- The moments of the approximating distributions converge to `e^{-s^θ}`. -/
theorem tendsto_stableApprox {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hs : 0 < s) :
    Tendsto (fun n => ∫ z, (z : ℝ) ^ s ∂(stableApprox θ n : Measure (Set.Icc (0 : ℝ) 1))) atTop
      (𝓝 (Real.exp (-(s ^ θ)))) := by
  simp only [integral_stableApprox h0 h1 hs]
  have hk := stableScale_pos h0 h1
  have h2 : Tendsto (fun n : ℕ => ∫ w in (0 : ℝ)..n, stableIntegrand θ (s * stableScale θ) w) atTop
      (𝓝 (s ^ θ)) := by
    rw [← integral_stableIntegrand_scale h0 h1 hs]
    exact intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_stableIntegrand h0 h1 (mul_pos hs hk).le) tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) * -((n : ℝ)⁻¹ *
      ∫ w in (0 : ℝ)..n, stableIntegrand θ (s * stableScale θ) w)) atTop (𝓝 (-(s ^ θ))) := by
    refine h2.neg.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  have h4 := (Real.tendsto_one_add_pow_exp_of_tendsto h3).comp (tendsto_add_atTop_nat 1)
  refine h4.congr fun n => ?_
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, intervalIntegral.integral_of_le hn]

/-- The limit distribution on `[0, 1]`. -/
theorem exists_stable_unit {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1), ∀ s : ℝ, 0 < s →
      ∫ z, (z : ℝ) ^ s ∂(μ : Measure (Set.Icc (0 : ℝ) 1)) = Real.exp (-(s ^ θ)) := by
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  have hF : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlim : Tendsto (stableApprox θ) F (𝓝 (F.map (stableApprox θ)).lim) :=
    (F.map (stableApprox θ)).le_nhds_lim
  refine ⟨(F.map (stableApprox θ)).lim, fun s hs => ?_⟩
  let g : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => (z : ℝ) ^ s, continuous_subtype_val.rpow_const fun _ => Or.inr hs.le⟩
  have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) g
  exact tendsto_nhds_unique h2 ((tendsto_stableApprox h0 h1 hs).mono_left hF)

/-- **Positive stable distributions exist**: for `0 < θ ≤ 1` there is a probability measure on `ℝ`,
concentrated on the positive numbers, with Laplace transform `E e^{-sW} = e^{-s^θ}`, `s ≥ 0`. -/
theorem exists_stable {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ w ∂μ, 0 < w) ∧
      ∀ s : ℝ, 0 ≤ s → ∫ w, Real.exp (-(s * w)) ∂μ = Real.exp (-(s ^ θ)) := by
  rcases h1.eq_or_lt with rfl | h1
  · refine ⟨Measure.dirac 1, inferInstance, ?_, fun s _ => ?_⟩
    · rw [ae_dirac_eq]
      exact zero_lt_one (α := ℝ)
    · rw [integral_dirac, mul_one, Real.rpow_one]
  obtain ⟨μ, hμ⟩ := exists_stable_unit h0 h1
  have hzero : ∀ᵐ z : Set.Icc (0 : ℝ) 1 ∂(μ : Measure (Set.Icc (0 : ℝ) 1)), 0 < (z : ℝ) := by
    have h2 : Tendsto (fun n : ℕ => ∫ z, (z : ℝ) ^ (1 / ((n : ℝ) + 1))
        ∂(μ : Measure (Set.Icc (0 : ℝ) 1))) atTop
          (𝓝 (∫ z, {z : Set.Icc (0 : ℝ) 1 | 0 < (z : ℝ)}.indicator 1 z
            ∂(μ : Measure (Set.Icc (0 : ℝ) 1)))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (by fun_prop : Measurable fun z : Set.Icc (0 : ℝ) 1 =>
          (z : ℝ) ^ (1 / ((n : ℝ) + 1))).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg z.2.1 _)]
        exact Real.rpow_le_one z.2.1 z.2.2 (by positivity)
      · by_cases hz : 0 < (z : ℝ)
        · rw [Set.indicator_of_mem (show z ∈ {z : Set.Icc (0 : ℝ) 1 | 0 < (z : ℝ)} from hz)]
          have h3 := (Real.continuousAt_const_rpow (b := 0) hz.ne').tendsto.comp
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          rwa [Real.rpow_zero] at h3
        · rw [Set.indicator_of_notMem (show z ∉ {z : Set.Icc (0 : ℝ) 1 | 0 < (z : ℝ)} from hz)]
          have h3 : (z : ℝ) = 0 := le_antisymm (not_lt.1 hz) z.2.1
          refine tendsto_const_nhds.congr fun n => ?_
          rw [h3, Real.zero_rpow (by positivity)]
    have h3 : Tendsto (fun n : ℕ => Real.exp (-((1 / ((n : ℝ) + 1)) ^ θ))) atTop (𝓝 1) := by
      have h4 := (Real.continuousAt_rpow_const 0 θ (Or.inr h0.le)).tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Real.zero_rpow h0.ne'] at h4
      have h5 := (Real.continuous_exp.tendsto _).comp h4.neg
      rwa [neg_zero, Real.exp_zero] at h5
    have hm : MeasurableSet {z : Set.Icc (0 : ℝ) 1 | 0 < (z : ℝ)} :=
      measurableSet_lt measurable_const measurable_subtype_coe
    have h4 := tendsto_nhds_unique h2 (h3.congr fun n => (hμ _ (by positivity)).symm)
    rw [integral_indicator_one hm, measureReal_def, ENNReal.toReal_eq_one_iff] at h4
    exact (prob_compl_eq_zero_iff hm).2 h4
  let T : Set (Set.Icc (0 : ℝ) 1) := {z | (z : ℝ) < 1}
  have hone : ∀ᵐ z : Set.Icc (0 : ℝ) 1 ∂(μ : Measure (Set.Icc (0 : ℝ) 1)), (z : ℝ) < 1 := by
    have h2 : Tendsto (fun n : ℕ => ∫ z, (z : ℝ) ^ ((n : ℝ) + 1)
        ∂(μ : Measure (Set.Icc (0 : ℝ) 1))) atTop
          (𝓝 (∫ z, Tᶜ.indicator 1 z
            ∂(μ : Measure (Set.Icc (0 : ℝ) 1)))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (by fun_prop : Measurable fun z : Set.Icc (0 : ℝ) 1 =>
          (z : ℝ) ^ ((n : ℝ) + 1)).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg z.2.1 _)]
        exact Real.rpow_le_one z.2.1 z.2.2 (by positivity)
      · by_cases hz : (z : ℝ) < 1
        · rw [Set.indicator_of_notMem (show z ∉ Tᶜ from fun h => h hz)]
          have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one z.2.1 hz).comp (tendsto_add_atTop_nat 1)
          refine h3.congr fun n => ?_
          rw [Function.comp_apply, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
        · rw [Set.indicator_of_mem (show z ∈ Tᶜ from hz)]
          have h3 : (z : ℝ) = 1 := le_antisymm z.2.2 (not_lt.1 hz)
          refine tendsto_const_nhds.congr fun n => ?_
          rw [h3, Real.one_rpow, Pi.one_apply]
    have h3 : Tendsto (fun n : ℕ => Real.exp (-(((n : ℝ) + 1) ^ θ))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
      exact (tendsto_rpow_atTop h0).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hm : MeasurableSet T :=
      measurableSet_lt measurable_subtype_coe measurable_const
    have h4 := tendsto_nhds_unique h2 (h3.congr fun n => (hμ _ (by positivity)).symm)
    rw [integral_indicator_one hm.compl, measureReal_eq_zero_iff] at h4
    exact h4
  have hm : Measurable fun z : Set.Icc (0 : ℝ) 1 => -Real.log z :=
    (Real.measurable_log.comp measurable_subtype_coe).neg
  refine ⟨(μ : Measure (Set.Icc (0 : ℝ) 1)).map fun z : Set.Icc (0 : ℝ) 1 => -Real.log z,
    inferInstance, ?_, fun s hs => ?_⟩
  · rw [ae_map_iff hm.aemeasurable measurableSet_Ioi]
    filter_upwards [hzero, hone] with z h2 h3
    exact neg_pos.2 (Real.log_neg h2 h3)
  · rw [integral_map hm.aemeasurable (by fun_prop : Measurable fun w : ℝ =>
      Real.exp (-(s * w))).aestronglyMeasurable]
    rcases hs.eq_or_lt with rfl | hs
    · simp [Real.zero_rpow h0.ne']
    · rw [← hμ s hs]
      refine integral_congr_ae ?_
      filter_upwards [hzero] with z hz
      rw [Real.rpow_def_of_pos hz]
      congr 1
      ring

end Strzalecki.LogitMixtures
