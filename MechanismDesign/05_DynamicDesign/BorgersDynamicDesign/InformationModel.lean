/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.InformationQuantile
import BorgersDynamicDesign.SeqOptimal
import BorgersDynamicDesign.InformationSignal

/-!
# The sequential screening model in terms of the additional signal

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.2 (pp. 219-221).

* `SeqModel.signal`: the model of Section 11.2.1 with the signal `γ = F(θ|τ)` in place of `θ`,
  as a `SignalModel`; `SeqModel.signal_isSmooth`: it has the smoothness needed there. The difference
  quotients of `F⁻¹(γ|τ)` in `τ` converge in mean (`tendsto_integral_abs_sub`), so no
  bound for the derivative `∂F⁻¹(γ|τ)/∂τ` is needed. The book differentiates under the integral
  without comment.
* `SeqMechanism.toSignal`, `SeqMechanism.ofSignal`: direct mechanisms `(q̃, t̃)` in terms of
  `(τ, γ)` and direct mechanisms `(q, t)` in terms of `(τ, θ)`.
* `claim_11_2_isomorphic`: the two formulations have the same incentive compatible mechanisms, if
  the signal is private.
* `claim_11_2_equation_11_16`: (11.13)-(11.16), the seller's objective after the change of
  variables; `claim_11_2_equation_11_17`: the formula for `ψ̃`.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Filter Topology

/-- Convergence in mean of nonnegative functions that converge almost everywhere and whose
integrals converge (Scheffé). -/
theorem tendsto_integral_abs_sub {l : Filter ℝ} [l.IsCountablyGenerated] {μ : Measure ℝ}
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ᶠ s in l, Integrable (f s) μ)
    (h0 : ∀ᶠ s in l, ∀ᵐ x ∂μ, 0 ≤ f s x) (hg : Integrable g μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun s => f s x) l (𝓝 (g x)))
    (hint : Tendsto (fun s => ∫ x, f s x ∂μ) l (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun s => ∫ x, |f s x - g x| ∂μ) l (𝓝 0) := by
  have h1 : Tendsto (fun s => ∫ x, max (g x - f s x) 0 ∂μ) l (𝓝 (∫ x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |g x|) ?_ ?_ hg.abs ?_
    · filter_upwards [hf] with s hs
      exact (hg.sub hs).pos_part.aestronglyMeasurable
    · filter_upwards [h0] with s hs
      filter_upwards [hs] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self (g x)]) (abs_nonneg _)
    · filter_upwards [hlim] with x hx
      have := (hx.const_sub (g x)).max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using this
  have h2 := (h1.const_mul 2).add (hint.sub_const (∫ x, g x ∂μ))
  rw [integral_zero, mul_zero, sub_self, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hf] with s hs
  have i1 : Integrable (fun x => 2 * max (g x - f s x) 0) μ :=
    (hg.sub hs).pos_part.const_mul 2
  have i2 : Integrable (fun x => f s x - g x) μ := hs.sub hg
  rw [← integral_const_mul, ← integral_sub hs hg, ← integral_add i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change 2 * max (g x - f s x) 0 + (f s x - g x) = |f s x - g x|
  rcases le_total (g x) (f s x) with h | h
  · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring

namespace SeqModel

/-- **The model in terms of `(τ, γ)`** (Börgers, pp. 219-221): the additional signal `γ` is uniform
on `[0, 1]` and the valuation is `F⁻¹(γ|τ)`. -/
noncomputable def signal (M : SeqModel) : SignalModel where
  ante := M.ante
  noise := unitLaw
  prob := isProbabilityMeasure_unitLaw
  supp := Set.Icc 0 1
  supp_ae := ae_unitLaw_mem
  val := M.quant
  slope := M.qslope

variable {M : SeqModel} {C C' : ℝ}

theorem isRule_one : M.IsRule fun _ => 1 := ⟨monotoneOn_const, fun _ _ => by simp⟩

theorem post_absolutelyContinuous (M : SeqModel) (τ : ℝ) :
    (M.post τ).measure ≪ volume.restrict M.postSet := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.restrict_apply hs] at h0
  refine measure_mono_null (fun x hx => ?_) (measure_union_null
    ((withDensity_absolutelyContinuous volume _ :
      (M.post τ).measure ≪ volume) h0) (M.post τ).measure_compl_Icc)
  by_cases h : x ∈ M.postSet
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr h

/-- By first-order stochastic dominance the quantiles are increasing in `τ`. -/
theorem IsSmooth.quant_mono (hM : M.IsSmooth C) (γ : ℝ) :
    MonotoneOn (fun τ => M.quant τ γ) M.anteSet := by
  intro τ hτ τ' hτ' h
  have h1 := M.quant_mem τ' γ
  exact (M.quant_le_iff τ γ h1).2 ((M.quant_isLeast τ' γ).1.2.trans
    (hM.antitoneOn_F h1 hτ hτ' h))

theorem integrable_quant (M : SeqModel) (τ : ℝ) : Integrable (M.quant τ) unitLaw := by
  have := isProbabilityMeasure_unitLaw
  refine Integrable.of_bound (M.measurable_quant_right τ).aestronglyMeasurable
    (|M.lo| + |M.hi|) (Eventually.of_forall fun γ => ?_)
  have h := M.quant_mem τ γ
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le M.lo, abs_nonneg M.hi, h.1]
  · linarith [le_abs_self M.hi, abs_nonneg M.lo, h.2]

/-- The expected valuation of the ex ante type `τ`. -/
theorem integral_quant_eq (M : SeqModel) (τ : ℝ) :
    ∫ γ, M.quant τ γ ∂unitLaw = M.lo + M.surplus (fun _ => 1) τ := by
  rw [M.integral_quant τ (h := fun θ => θ) measurable_id.aestronglyMeasurable,
    surplus_eq isRule_one]
  have e : ∀ θ, (∫ _x in M.lo..θ, (1 : ℝ)) * M.dens τ θ = θ * M.dens τ θ - M.lo * M.dens τ θ :=
    fun θ => by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  simp only [e]
  have i1 : IntervalIntegrable (fun θ => θ * M.dens τ θ) volume M.lo M.hi :=
    (M.intervalIntegrable_dens τ _ _).continuousOn_mul continuousOn_id
  rw [intervalIntegral.integral_sub i1
    ((M.intervalIntegrable_dens τ _ _).const_mul _), intervalIntegral.integral_const_mul,
    M.integral_dens]
  ring

theorem qslope_nonneg (hM : M.IsSmooth C) {τ : ℝ} (hτ : τ ∈ M.anteSet) (γ : ℝ) :
    0 ≤ M.qslope τ γ :=
  div_nonneg (neg_nonneg.2 (hM.dF_nonpos hτ (M.quant_mem τ γ))) (M.dens_nonneg _ _)

theorem IsSmooth.aestronglyMeasurable_ratio (hM : M.IsSmooth C) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    AEStronglyMeasurable (fun θ => -M.dF τ θ / M.dens τ θ) (M.post τ).measure := by
  have h1 := ((hM.aestronglyMeasurable_dF_right hτ).neg.aemeasurable.div
    ((M.post τ).measurable_dens.aemeasurable)).aestronglyMeasurable
  exact h1.mono_ac (M.post_absolutelyContinuous τ)

/-- The slope of `θ = F⁻¹(γ|τ)` in `τ` is integrable in `γ`, and its average is the right side of
the envelope formula of Proposition 11.4 for the allocation `1`. -/
theorem IsSmooth.integral_qslope (hM : M.IsSmooth C) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    Integrable (M.qslope τ) unitLaw ∧
      ∫ γ, M.qslope τ γ ∂unitLaw = M.marg (fun _ => 1) τ := by
  have hm := hM.aestronglyMeasurable_ratio hτ
  have hne : ∀ θ ∈ Set.uIcc M.lo M.hi, -M.dF τ θ / M.dens τ θ * M.dens τ θ = -M.dF τ θ :=
    fun θ hθ => by
      rw [Set.uIcc_of_le M.lo_lt_hi.le] at hθ
      exact div_mul_cancel₀ _ (M.dens_pos τ θ hθ).ne'
  constructor
  · have h1 : Integrable (fun θ => -M.dF τ θ / M.dens τ θ) (M.post τ).measure := by
      rw [SignalModel.integrable_ante_iff]
      exact (hM.intervalIntegrable_dF hτ).neg.congr fun θ hθ =>
        (hne θ (Set.uIoc_subset_uIcc hθ)).symm
    rw [← M.map_quant τ] at h1
    exact h1.comp_measurable (M.measurable_quant_right τ)
  · refine (M.integral_quant τ hm).trans ?_
    rw [intervalIntegral.integral_congr hne, marg, ← intervalIntegral.integral_neg]
    simp only [one_mul]

/-- **The model in terms of `(τ, γ)` is smooth in the ex ante type.** -/
theorem signal_isSmooth (hM : M.IsSmooth C) (hl : M.IsLipDens C') :
    M.signal.IsSmooth (C * (M.hi - M.lo)) where
  int_val := fun τ _ => M.integrable_quant τ
  lip := by
    have key : ∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet, τ' ≤ τ →
        ∫ γ, |M.quant τ γ - M.quant τ' γ| ∂unitLaw ≤ C * (M.hi - M.lo) * |τ - τ'| := by
      intro τ hτ τ' hτ' h
      have e : ∀ γ, |M.quant τ γ - M.quant τ' γ| = M.quant τ γ - M.quant τ' γ := fun γ =>
        abs_of_nonneg (sub_nonneg.2 (hM.quant_mono γ hτ' hτ h))
      simp only [e]
      rw [integral_sub (M.integrable_quant τ) (M.integrable_quant τ'), M.integral_quant_eq,
        M.integral_quant_eq]
      have := (le_abs_self _).trans (hM.abs_surplus_sub_le isRule_one hτ hτ')
      linarith
    intro τ hτ τ' hτ'
    rcases le_total τ' τ with h | h
    · exact key τ hτ τ' hτ' h
    · have := key τ' hτ' τ hτ h
      change ∫ γ, |M.quant τ γ - M.quant τ' γ| ∂unitLaw ≤ _
      simpa only [abs_sub_comm] using this
  int_slope := fun τ hτ => (hM.integral_qslope hτ).1
  bound_slope := fun τ hτ => by
    have e : ∀ γ, |M.qslope τ γ| = M.qslope τ γ := fun γ => abs_of_nonneg (qslope_nonneg hM hτ γ)
    change ∫ γ, |M.qslope τ γ| ∂unitLaw ≤ _
    simp only [e]
    rw [(hM.integral_qslope hτ).2]
    exact (le_abs_self _).trans (hM.abs_marg_le isRule_one hτ)
  deriv := by
    intro τ hτ p hp hp1
    have hτ' := Set.Ioo_subset_Icc_self hτ
    change HasDerivAt (fun s => ∫ γ, M.quant s γ * p γ ∂unitLaw)
      (∫ γ, M.qslope τ γ * p γ ∂unitLaw) τ
    have hsub : ∀ᶠ s in 𝓝[≠] τ, s ∈ M.anteSet :=
      eventually_nhdsWithin_of_eventually_nhds (Icc_mem_nhds hτ.1 hτ.2)
    have hint : ∀ s, Integrable (fun γ => (s - τ)⁻¹ * (M.quant s γ - M.quant τ γ)) unitLaw :=
      fun s => ((M.integrable_quant s).sub (M.integrable_quant τ)).const_mul _
    have hL1 : Tendsto (fun s => ∫ γ, |(s - τ)⁻¹ * (M.quant s γ - M.quant τ γ) - M.qslope τ γ|
        ∂unitLaw) (𝓝[≠] τ) (𝓝 0) := by
      refine tendsto_integral_abs_sub (Eventually.of_forall hint) ?_
        (hM.integral_qslope hτ').1 ?_ ?_
      · filter_upwards [hsub] with s hs
        refine Eventually.of_forall fun γ => ?_
        rcases le_total τ s with h | h
        · exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 h))
            (sub_nonneg.2 (hM.quant_mono γ hτ' hs h))
        · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (sub_nonpos.2 h))
            (sub_nonpos.2 (hM.quant_mono γ hs hτ' h))
      · filter_upwards [hM.ae_hasDerivWithinAt_quant hl hτ'] with γ hγ
        have := hasDerivAt_iff_tendsto_slope.1 (hγ.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
        exact this
      · have h1 := hasDerivAt_iff_tendsto_slope.1 (hM.hasDerivAt_surplus isRule_one hτ)
        rw [(hM.integral_qslope hτ').2]
        refine h1.congr fun s => ?_
        rw [integral_const_mul, integral_sub (M.integrable_quant s) (M.integrable_quant τ),
          M.integral_quant_eq, M.integral_quant_eq, slope_def_field]
        ring
    rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hL1
    have j : ∀ f : ℝ → ℝ, Integrable f unitLaw → Integrable (fun γ => f γ * p γ) unitLaw :=
      fun f hf => hf.mul_bdd (c := 1) hp hp1
    have e : slope (fun s => ∫ γ, M.quant s γ * p γ ∂unitLaw) τ s -
        ∫ γ, M.qslope τ γ * p γ ∂unitLaw =
          ∫ γ, ((s - τ)⁻¹ * (M.quant s γ - M.quant τ γ) - M.qslope τ γ) * p γ ∂unitLaw := by
      have e1 : ∀ γ, ((s - τ)⁻¹ * (M.quant s γ - M.quant τ γ) - M.qslope τ γ) * p γ =
          (s - τ)⁻¹ * (M.quant s γ * p γ - M.quant τ γ * p γ) - M.qslope τ γ * p γ :=
        fun γ => by ring
      simp only [e1]
      have i1 : Integrable (fun γ => (s - τ)⁻¹ * (M.quant s γ * p γ - M.quant τ γ * p γ))
          unitLaw := ((j _ (M.integrable_quant s)).sub (j _ (M.integrable_quant τ))).const_mul _
      rw [integral_sub i1 (j _ (hM.integral_qslope hτ').1),
        integral_const_mul, integral_sub (j _ (M.integrable_quant s))
          (j _ (M.integrable_quant τ)), slope_def_field]
      ring
    rw [e]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae ((j _ ((hint s).sub (hM.integral_qslope hτ').1)).norm)
      ((hint s).sub (hM.integral_qslope hτ').1).abs ?_
    filter_upwards [hp1] with γ hγ
    change ‖((s - τ)⁻¹ * (M.quant s γ - M.quant τ γ) - M.qslope τ γ) * p γ‖ ≤
      |(s - τ)⁻¹ * (M.quant s γ - M.quant τ γ) - M.qslope τ γ|
    rw [norm_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hγ
  meas_val := M.measurable_quant.aestronglyMeasurable
  meas_slope := M.aestronglyMeasurable_toTypes (f := fun z => -M.dF z.1 z.2 / M.dens z.1 z.2)
    ((hM.aestronglyMeasurable_dF.neg.aemeasurable.div
      M.measurable_dens.aemeasurable).aestronglyMeasurable)

/-- **Equation (11.15)** (Börgers, p. 220): `ψ̃(τ, γ) = ψ(τ, F⁻¹(γ|τ))`. -/
theorem signal_virt (M : SeqModel) (τ γ : ℝ) :
    M.signal.virt τ γ = M.virt τ (M.quant τ γ) := by
  change M.quant τ γ - (1 - M.ante.cdf τ) / M.ante.dens τ * M.qslope τ γ = _
  rw [qslope, virt]
  ring

/-- Expectations for the joint distribution as integrals with the density. -/
theorem integral_law_rect (M : SeqModel) (h : ℝ × ℝ → ℝ) :
    ∫ z, h z ∂M.law = ∫ z, h z * (M.dens z.1 z.2 * M.ante.dens z.1) ∂M.rect := by
  rw [law, integral_withDensity_eq_integral_smul M.measurable_density.real_toNNReal]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (M.dens z.1 z.2 * M.ante.dens z.1).toNNReal • h z = _
  rw [NNReal.smul_def, Real.coe_toNNReal _ (mul_nonneg (M.dens_nonneg _ _)
    (M.ante.dens_nonneg _)), smul_eq_mul, mul_comm]

theorem rect_absolutelyContinuous (M : SeqModel) : M.rect ≪ M.law :=
  Measure.AbsolutelyContinuous.mk fun s _ h0 => by
    have h1 : ∀ᵐ z ∂M.law, z ∉ s := measure_eq_zero_iff_ae_notMem.1 h0
    exact measure_eq_zero_iff_ae_notMem.2 (M.ae_law_iff.1 h1)

/-- The change of variables `γ = F(θ|τ)` for the joint distribution. -/
theorem integral_toTypes (M : SeqModel) {h : ℝ × ℝ → ℝ} (hh : AEStronglyMeasurable h M.rect) :
    ∫ z, h (M.toTypes z) ∂M.signal.law = ∫ z, h z ∂M.law := by
  rw [← M.map_toTypes, integral_map M.measurable_toTypes.aemeasurable
    (by rw [M.map_toTypes]; exact hh.mono_ac M.law_absolutelyContinuous)]
  rfl

theorem IsSmooth.aestronglyMeasurable_virt (hM : M.IsSmooth C) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => M.virt z.1 z.2) M.rect := by
  have h1 : Measurable fun z : ℝ × ℝ => (1 - M.ante.cdf z.1) / M.ante.dens z.1 :=
    ((M.continuous_ante_cdf.measurable.const_sub 1).div M.ante.measurable_dens).comp
      measurable_fst
  exact (measurable_snd.aemeasurable.add (h1.aemeasurable.mul
    (hM.aestronglyMeasurable_dF.aemeasurable.div
      M.measurable_dens.aemeasurable))).aestronglyMeasurable

/-- The upper bounds for the profit with a private and with a public signal are the same. -/
theorem IsSmooth.signal_maxProfit (hM : M.IsSmooth C) (c : ℝ) :
    M.signal.maxProfit c = M.maxProfit c := by
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => max (M.virt z.1 z.2 - c) 0) M.rect :=
    ((hM.aestronglyMeasurable_virt.aemeasurable.sub_const c).max
      aemeasurable_const).aestronglyMeasurable
  rw [maxProfit, ← M.integral_law_rect (h := fun z => max (M.virt z.1 z.2 - c) 0),
    ← M.integral_toTypes hm, SignalModel.maxProfit]
  simp only [M.signal_virt]
  rfl

end SeqModel

/-! ### Mechanisms in terms of the signal -/

/-- The mechanism `q̃(τ, γ) = q(τ, F⁻¹(γ|τ))`, `t̃(τ, γ) = t(τ, F⁻¹(γ|τ))` (Börgers, p. 220). -/
noncomputable def SeqMechanism.toSignal (K : SeqMechanism) (M : SeqModel) : SeqMechanism where
  q τ γ := K.q τ (M.quant τ γ)
  t τ γ := K.t τ (M.quant τ γ)

/-- The mechanism `q(τ, θ) = q̃(τ, F(θ|τ))`, `t(τ, θ) = t̃(τ, F(θ|τ))` (Börgers, p. 223). -/
noncomputable def SeqMechanism.ofSignal (L : SeqMechanism) (M : SeqModel) : SeqMechanism where
  q τ θ := L.q τ (M.F τ θ)
  t τ θ := L.t τ (M.F τ θ)

/-- **Incentive compatibility if the buyer reports `τ` and the private signal `γ`** (Börgers,
p. 219): Definition 11.2 for the types `(τ, γ)` with the valuation `F⁻¹(γ|τ)`. After a report `τ'`
the buyer can use any reporting function `r` for the signal. -/
def SeqMechanism.IsICSignal (L : SeqMechanism) (M : SeqModel) : Prop :=
  (∀ τ ∈ M.anteSet, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
    M.quant τ γ * L.q τ γ' - L.t τ γ' ≤ M.quant τ γ * L.q τ γ - L.t τ γ) ∧
  ∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet, ∀ r : ℝ → ℝ,
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, r γ ∈ Set.Icc (0 : ℝ) 1) →
    Integrable (fun γ => M.quant τ γ * L.q τ' (r γ) - L.t τ' (r γ)) unitLaw →
    ∫ γ, (M.quant τ γ * L.q τ' (r γ) - L.t τ' (r γ)) ∂unitLaw ≤ M.signal.U L τ

variable {K L : SeqMechanism} {M : SeqModel} {C C' : ℝ}

theorem SeqMechanism.IsICPost.integrable_u_quant (h : K.IsICPost M) {τ' : ℝ}
    (hτ' : τ' ∈ M.anteSet) (τ : ℝ) :
    Integrable (fun γ => K.u τ' (M.quant τ γ)) unitLaw ∧
      ∫ γ, K.u τ' (M.quant τ γ) ∂unitLaw = K.Uhat M τ' τ := by
  have h1 : Integrable (K.u τ') (M.post τ).measure := by
    rw [SignalModel.integrable_ante_iff]
    exact h.intervalIntegrable_u hτ' τ
  refine ⟨?_, M.integral_quant τ h1.aestronglyMeasurable⟩
  rw [← M.map_quant τ] at h1
  exact h1.comp_measurable (M.measurable_quant_right τ)

/-- **The formulations with `(τ, θ)` and with `(τ, γ)` are isomorphic** (Börgers, p. 219): a direct
mechanism is incentive compatible with a private signal `γ` iff the corresponding mechanism for
`(τ, θ)` is incentive compatible, and then the expected utilities are the same. -/
theorem claim_11_2_isomorphic : (L.IsICSignal M ↔ (L.ofSignal M).IsIC M) ∧
    ((L.ofSignal M).IsICPost M → ∀ τ ∈ M.anteSet, (L.ofSignal M).U M τ = M.signal.U L τ) ∧
    (∀ τ, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ((L.ofSignal M).toSignal M).q τ γ = L.q τ γ ∧
      ((L.ofSignal M).toSignal M).t τ γ = L.t τ γ) ∧
    ((K.toSignal M).ofSignal M).Agree K M := by
  have hu : ∀ τ, ∀ γ ∈ Set.Icc (0 : ℝ) 1, (L.ofSignal M).u τ (M.quant τ γ) =
      M.quant τ γ * L.q τ γ - L.t τ γ := fun τ γ hγ => by
    simp only [SeqMechanism.u, SeqMechanism.ofSignal, M.F_quant τ hγ]
  have hpost : (∀ τ ∈ M.anteSet, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
      M.quant τ γ * L.q τ γ' - L.t τ γ' ≤ M.quant τ γ * L.q τ γ - L.t τ γ) ↔
      (L.ofSignal M).IsICPost M := by
    constructor
    · intro h τ hτ θ hθ θ' hθ'
      have := h τ hτ _ (M.F_mem τ hθ) _ (M.F_mem τ hθ')
      rwa [M.quant_F τ hθ] at this
    · intro h τ hτ γ hγ γ' hγ'
      have := h τ hτ _ (M.quant_mem τ γ) _ (M.quant_mem τ γ')
      rw [hu τ γ hγ] at this
      simpa only [SeqMechanism.ofSignal, M.F_quant τ hγ'] using this
  have hU : (L.ofSignal M).IsICPost M → ∀ τ ∈ M.anteSet,
      (L.ofSignal M).U M τ = M.signal.U L τ := fun h τ hτ => by
    rw [SeqMechanism.U, ← (h.integrable_u_quant hτ τ).2]
    refine integral_congr_ae ?_
    filter_upwards [ae_unitLaw_mem] with γ hγ
    exact hu τ γ hγ
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hU, fun τ γ hγ => ?_, fun τ _ θ hθ => ?_⟩
  · have hp := hpost.1 h.1
    refine proposition_11_2.2 ⟨hp, fun τ hτ τ' hτ' => ?_⟩
    obtain ⟨i1, e1⟩ := hp.integrable_u_quant hτ' τ
    have := h.2 τ hτ τ' hτ' (fun γ => M.F τ' (M.quant τ γ))
      (fun γ _ => M.F_mem τ' (M.quant_mem τ γ)) i1
    rw [hU hp τ hτ, ← e1]
    exact this
  · refine ⟨hpost.2 h.1, fun τ hτ τ' hτ' r hr hi => ?_⟩
    obtain ⟨i1, e1⟩ := h.1.integrable_u_quant hτ' τ
    refine le_trans ?_ ((e1.trans_le ((proposition_11_2.1 h).2 τ hτ τ' hτ')).trans
      (hU h.1 τ hτ).le)
    refine integral_mono_ae hi i1 ?_
    filter_upwards [ae_unitLaw_mem] with γ hγ
    have := h.1 τ' hτ' _ (M.quant_mem τ γ) _ (M.quant_mem τ' (r γ))
    simpa only [SeqMechanism.ofSignal, M.F_quant τ' (hr γ hγ)] using this
  · simp only [SeqMechanism.toSignal, SeqMechanism.ofSignal, M.F_quant τ hγ, and_self]
  · simp only [SeqMechanism.toSignal, SeqMechanism.ofSignal, M.quant_F τ hθ, and_self]

/-- Allocation rules for the types `(τ, θ)`: measurable, with probabilities as values. -/
def IsAllocRule (M : SeqModel) (q : ℝ → ℝ → ℝ) : Prop :=
  (∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, q τ θ ∈ Set.Icc (0 : ℝ) 1) ∧
    AEStronglyMeasurable (fun z : ℝ × ℝ => q z.1 z.2) M.rect

/-- Allocation rules for the types `(τ, γ)`: measurable, with probabilities as values. -/
def IsSignalRule (M : SeqModel) (q : ℝ → ℝ → ℝ) : Prop :=
  (∀ τ ∈ M.anteSet, ∀ γ ∈ Set.Icc (0 : ℝ) 1, q τ γ ∈ Set.Icc (0 : ℝ) 1) ∧
    AEStronglyMeasurable (fun z : ℝ × ℝ => q z.1 z.2) M.signal.law

/-- The objective (11.13) (Börgers, p. 220): `∫∫ ψ(τ, θ) q(τ, θ) f(θ|τ) g(τ) dθ dτ`. -/
noncomputable def objective (M : SeqModel) (q : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z, M.virt z.1 z.2 * q z.1 z.2 ∂M.law

/-- The objective (11.16) (Börgers, p. 220): `∫∫ ψ̃(τ, γ) q̃(τ, γ) g(τ) dγ dτ`. -/
noncomputable def signalObjective (M : SeqModel) (q : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z, M.signal.virt z.1 z.2 * q z.1 z.2 ∂M.signal.law

/-- **Equations (11.13)-(11.16)** (Börgers, p. 220). The change of variables turns (11.13) for `q`
into (11.16) for `q̃(τ, γ) = q(τ, F⁻¹(γ|τ))`, and `q` maximises (11.13) among all allocation rules
iff `q̃` maximises (11.16). -/
theorem claim_11_2_equation_11_16 (hM : M.IsSmooth C) {q : ℝ → ℝ → ℝ} (hq : IsAllocRule M q) :
    signalObjective M (fun τ γ => q τ (M.quant τ γ)) = objective M q ∧
    ((∀ q', IsAllocRule M q' → objective M q' ≤ objective M q) ↔
      ∀ q', IsSignalRule M q' →
        signalObjective M q' ≤ signalObjective M fun τ γ => q τ (M.quant τ γ)) := by
  have key : ∀ q', IsAllocRule M q' →
      signalObjective M (fun τ γ => q' τ (M.quant τ γ)) = objective M q' := fun q' h => by
    have := M.integral_toTypes (h := fun z => M.virt z.1 z.2 * q' z.1 z.2)
      (hM.aestronglyMeasurable_virt.mul h.2)
    rw [objective, ← this, signalObjective]
    simp only [M.signal_virt]
    rfl
  have hto : ∀ q', IsAllocRule M q' → IsSignalRule M fun τ γ => q' τ (M.quant τ γ) :=
    fun q' h => ⟨fun τ hτ γ _ => h.1 τ hτ _ (M.quant_mem τ γ),
      M.aestronglyMeasurable_toTypes h.2⟩
  have hof : ∀ q', IsSignalRule M q' → IsAllocRule M fun τ θ => q' τ (M.F τ θ) :=
    fun q' h => by
      refine ⟨fun τ hτ θ hθ => h.1 τ hτ _ (M.F_mem τ hθ), ?_⟩
      refine AEStronglyMeasurable.mono_ac M.rect_absolutelyContinuous ?_
      have h2 := h.2
      change AEStronglyMeasurable _ (M.ante.measure.prod unitLaw) at h2
      rw [← (claim_11_2_signal_independent M).1] at h2
      exact h2.comp_measurable (measurable_fst.prodMk M.measurable_F)
  have hround : ∀ q', IsSignalRule M q' → signalObjective M q' =
      objective M fun τ θ => q' τ (M.F τ θ) := fun q' h => by
    rw [← key _ (hof q' h)]
    refine integral_congr_ae ?_
    filter_upwards [M.signal.law_ae] with z hz
    simp only [M.F_quant z.1 hz.2]
  refine ⟨key q hq, fun h q' hq' => ?_, fun h q' hq' => ?_⟩
  · rw [hround q' hq', key q hq]
    exact h _ (hof q' hq')
  · rw [← key q hq, ← key q' hq']
    exact h _ (hto q' hq')

/-- **Equation (11.17)** (Börgers, p. 221):
`ψ̃(τ, γ) = F⁻¹(γ|τ) - (1 - G(τ))/g(τ) · ∂F⁻¹(γ|τ)/∂τ`, for every `τ` and almost every `γ`. -/
theorem claim_11_2_equation_11_17 (hM : M.IsSmooth C) (hl : M.IsLipDens C') {τ : ℝ}
    (hτ : τ ∈ M.anteSet) : ∀ᵐ γ ∂unitLaw, M.virt τ (M.quant τ γ) =
      M.quant τ γ - (1 - M.ante.cdf τ) / M.ante.dens τ * M.dquant τ γ := by
  filter_upwards [(claim_11_2_quantile_deriv hM hl hτ).1] with γ h
  rw [SeqModel.virt, h.2]
  ring

end Borgers.DynamicDesign
