/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SeqVirtual
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Probability.Independence.Basic

/-!
# The additional information of the buyer

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.2 (pp. 219-221).

The ex post type is a function `θ = F⁻¹(γ|τ)` of the ex ante type and of the signal `γ = F(θ|τ)`,
which is uniform on `[0, 1]` and independent of `τ`.

* `SeqModel.quant τ γ = F⁻¹(γ|τ)`, with `SeqModel.F_quant`, `SeqModel.quant_F`.
* `claim_11_2_signal_uniform`, `claim_11_2_signal_independent`, `claim_11_2_type_from_signal`.
* `SeqModel.IsLipDens`: the density `f(θ|τ)` is Lipschitz in `τ`. This follows from the assumptions
  of p. 205 (`SeqModel.IsPrinted.isLipDens`) and is what the differentiation of the quantile needs.
* `claim_11_2_quantile_deriv`: the formula of p. 221 for the derivative of `F⁻¹(γ|τ)` in `τ`. It
  holds at every `θ` where `F(·|τ)` has the derivative `f(θ|τ)`, so for almost every `γ`, and for
  every `γ` in the open interval if `f(·|τ)` is continuous. The book does not mention the condition.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Filter Topology

/-- The uniform distribution on `[0, 1]`. -/
noncomputable abbrev unitLaw : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

theorem isProbabilityMeasure_unitLaw : IsProbabilityMeasure unitLaw :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

theorem integral_unitLaw (h : ℝ → ℝ) : ∫ γ, h γ ∂unitLaw = ∫ γ in (0 : ℝ)..1, h γ := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

theorem ae_unitLaw_mem : ∀ᵐ γ ∂unitLaw, γ ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc

theorem ae_unitLaw_mem_Ioo : ∀ᵐ γ ∂unitLaw, γ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [unitLaw, ← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

namespace SeqModel

variable (M : SeqModel)

/-- **The quantile function** `F⁻¹(γ|τ)` (Börgers, p. 219): the least ex post type `θ` with
`F(θ|τ) ≥ γ`. For `γ` outside `[0, 1]` the nearest point of `[0, 1]` is used. -/
noncomputable def quant (τ γ : ℝ) : ℝ := sInf {θ ∈ M.postSet | max 0 (min γ 1) ≤ M.F τ θ}

theorem quant_isLeast (τ γ : ℝ) :
    IsLeast {θ ∈ M.postSet | max 0 (min γ 1) ≤ M.F τ θ} (M.quant τ γ) := by
  have hc : IsClosed {θ ∈ M.postSet | max 0 (min γ 1) ≤ M.F τ θ} :=
    isClosed_Icc.inter (isClosed_le continuous_const (M.continuous_F τ))
  refine hc.isLeast_csInf ⟨M.hi, M.hi_mem, ?_⟩ ⟨M.lo, fun θ hθ => hθ.1.1⟩
  rw [M.F_hi]
  exact max_le zero_le_one (min_le_right _ _)

theorem quant_mem (τ γ : ℝ) : M.quant τ γ ∈ M.postSet := (M.quant_isLeast τ γ).1.1

theorem clamp_of_mem {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : max 0 (min γ 1) = γ := by
  rw [min_eq_left hγ.2, max_eq_right hγ.1]

/-- `F(F⁻¹(γ|τ)|τ) = γ` (Börgers, p. 221). -/
theorem F_quant (τ : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : M.F τ (M.quant τ γ) = γ := by
  have h := M.quant_isLeast τ γ
  rw [clamp_of_mem hγ] at h
  refine le_antisymm ?_ h.1.2
  obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc M.lo_lt_hi.le (M.continuous_F τ).continuousOn
    (show γ ∈ Set.Icc (M.F τ M.lo) (M.F τ M.hi) by rwa [M.F_lo, M.F_hi])
  exact (M.monotone_F τ (h.2 ⟨hθ, he.ge⟩)).trans he.le

/-- `F⁻¹(F(θ|τ)|τ) = θ` (Börgers, p. 219). -/
theorem quant_F (τ : ℝ) {θ : ℝ} (hθ : θ ∈ M.postSet) : M.quant τ (M.F τ θ) = θ :=
  (M.strictMonoOn_F τ).injOn (M.quant_mem τ _) hθ (M.F_quant τ (M.F_mem τ hθ))

theorem quant_le_iff (τ γ : ℝ) {θ : ℝ} (hθ : θ ∈ M.postSet) :
    M.quant τ γ ≤ θ ↔ max 0 (min γ 1) ≤ M.F τ θ :=
  ⟨fun h => (M.quant_isLeast τ γ).1.2.trans (M.monotone_F τ h),
    fun h => (M.quant_isLeast τ γ).2 ⟨hθ, h⟩⟩

theorem quant_lt_iff (τ : ℝ) {γ θ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ M.postSet) :
    M.quant τ γ < θ ↔ γ < M.F τ θ := by
  rw [← (M.strictMonoOn_F τ).lt_iff_lt (M.quant_mem τ γ) hθ, M.F_quant τ hγ]

theorem lt_quant_iff (τ : ℝ) {γ θ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ M.postSet) :
    θ < M.quant τ γ ↔ M.F τ θ < γ := by
  rw [← (M.strictMonoOn_F τ).lt_iff_lt hθ (M.quant_mem τ γ), M.F_quant τ hγ]

theorem strictMonoOn_quant (τ : ℝ) : StrictMonoOn (M.quant τ) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rwa [← (M.strictMonoOn_F τ).lt_iff_lt (M.quant_mem τ x) (M.quant_mem τ y), M.F_quant τ hx,
    M.F_quant τ hy]

/-- `F⁻¹(γ|τ)` is jointly measurable. -/
theorem measurable_quant : Measurable fun z : ℝ × ℝ => M.quant z.1 z.2 := by
  refine measurable_of_Iic fun θ => ?_
  by_cases h1 : θ < M.lo
  · convert MeasurableSet.empty
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact h1.trans_le (M.quant_mem _ _).1
  by_cases h2 : M.hi < θ
  · convert MeasurableSet.univ
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
    exact (M.quant_mem _ _).2.trans h2.le
  · have hθ : θ ∈ M.postSet := ⟨not_lt.1 h1, not_lt.1 h2⟩
    have e : (fun z : ℝ × ℝ => M.quant z.1 z.2) ⁻¹' Set.Iic θ =
        {z | max 0 (min z.2 1) ≤ M.F z.1 θ} := by
      ext z
      exact M.quant_le_iff z.1 z.2 hθ
    rw [e]
    exact measurableSet_le (by fun_prop)
      (M.measurable_F.comp (measurable_fst.prodMk measurable_const))

theorem measurable_quant_right (τ : ℝ) : Measurable (M.quant τ) :=
  M.measurable_quant.comp measurable_prodMk_left

/-- The map `(τ, γ) ↦ (τ, F⁻¹(γ|τ))` from the ex ante type and the signal to the two types. -/
noncomputable def toTypes (z : ℝ × ℝ) : ℝ × ℝ := (z.1, M.quant z.1 z.2)

theorem measurable_toTypes : Measurable M.toTypes := measurable_fst.prodMk M.measurable_quant

/-- **The signal `γ = F(θ|τ)` is uniformly distributed on `[0, 1]`, whatever `τ` is**
(Börgers, p. 219). -/
theorem map_F (τ : ℝ) : (M.post τ).measure.map (M.F τ) = unitLaw := by
  have := (M.post τ).isProbabilityMeasure
  have hm := (M.continuous_F τ).measurable
  have : IsProbabilityMeasure ((M.post τ).measure.map (M.F τ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have := isProbabilityMeasure_unitLaw
  have hs : ∀ᵐ θ ∂(M.post τ).measure, θ ∈ M.postSet := mem_ae_iff.2 (M.post τ).measure_compl_Icc
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge a 0 with h0 | h0
  · have e1 : (M.post τ).measure (M.F τ ⁻¹' Set.Iic a) = 0 := by
      refine measure_mono_null (fun θ hθ => ?_) (M.post τ).measure_compl_Icc
      intro h
      exact absurd ((M.F_mem τ h).1.trans hθ) (not_le.2 h0)
    have e2 : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩
      linarith
    rw [e1, e2, measure_empty]
  rcases le_or_gt a 1 with h1 | h1
  · have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, h1⟩
    have e1 : (M.post τ).measure (M.F τ ⁻¹' Set.Iic a) =
        (M.post τ).measure (Set.Iic (M.quant τ a)) := by
      refine measure_congr ?_
      filter_upwards [hs] with θ hθ
      refine propext ?_
      change M.F τ θ ≤ a ↔ θ ≤ M.quant τ a
      rw [← not_lt, ← not_lt, not_iff_not]
      exact (M.quant_lt_iff τ ha hθ).symm
    have e2 : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 a := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h2, h3, -⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h2, h3⟩
        exact ⟨h3, h2, h3.trans h1⟩
    have e3 := (M.post τ).measureReal_Iic (M.quant_mem τ a)
    rw [M.post_cdf, M.F_quant τ ha] at e3
    rw [e1, e2, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact congrArg ENNReal.ofReal e3
  · have e1 : (M.post τ).measure (M.F τ ⁻¹' Set.Iic a) = 1 := by
      rw [← (M.post τ).isProbabilityMeasure.measure_univ]
      refine measure_congr ?_
      filter_upwards [hs] with θ hθ
      exact propext ⟨fun _ => trivial, fun _ => (M.F_mem τ hθ).2.trans h1.le⟩
    have e2 : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 :=
      Set.inter_eq_right.2 fun x hx => hx.2.trans h1.le
    rw [e1, e2, Real.volume_Icc]
    norm_num

/-- The ex post type `F⁻¹(γ|τ)` has the conditional distribution `F(·|τ)`. -/
theorem map_quant (τ : ℝ) : unitLaw.map (M.quant τ) = (M.post τ).measure := by
  rw [← M.map_F τ, Measure.map_map (M.measurable_quant_right τ) (M.continuous_F τ).measurable]
  have e : (M.quant τ ∘ M.F τ) =ᵐ[(M.post τ).measure] id := by
    filter_upwards [mem_ae_iff.2 (M.post τ).measure_compl_Icc] with θ hθ
    exact M.quant_F τ hθ
  rw [Measure.map_congr e, Measure.map_id]

/-- **Change of variables** `γ = F(θ|τ)` (Börgers, p. 220). -/
theorem integral_quant (τ : ℝ) {h : ℝ → ℝ} (hh : AEStronglyMeasurable h (M.post τ).measure) :
    ∫ γ, h (M.quant τ γ) ∂unitLaw = ∫ θ in M.lo..M.hi, h θ * M.dens τ θ := by
  have e := (M.post τ).integral_eq h
  rw [← M.map_quant τ, integral_map (M.measurable_quant_right τ).aemeasurable
    (by rwa [M.map_quant])] at e
  exact e

theorem ae_quant {τ : ℝ} {p : ℝ → Prop} (h : ∀ᵐ θ ∂(M.post τ).measure, p θ) :
    ∀ᵐ γ ∂unitLaw, p (M.quant τ γ) := by
  rw [← M.map_quant τ] at h
  exact ae_of_ae_map (M.measurable_quant_right τ).aemeasurable h

/-- A property that holds almost everywhere on `[lo, hi]` holds with probability one given `τ`. -/
theorem ae_post {τ : ℝ} {p : ℝ → Prop} (h : ∀ᵐ θ, θ ∈ Set.Ioo M.lo M.hi → p θ) :
    ∀ᵐ θ ∂(M.post τ).measure, θ ∈ Set.Ioo M.lo M.hi ∧ p θ := by
  have hac : (M.post τ).measure ≪ volume := withDensity_absolutelyContinuous _ _
  have h1 : ∀ x : ℝ, ∀ᵐ θ : ℝ, θ ≠ x := fun x => by simp [ae_iff]
  filter_upwards [hac.ae_le h, hac.ae_le (h1 M.lo), hac.ae_le (h1 M.hi),
    mem_ae_iff.2 (M.post τ).measure_compl_Icc] with θ h2 h3 h4 h5
  have : θ ∈ Set.Ioo M.lo M.hi := ⟨lt_of_le_of_ne h5.1 (Ne.symm h3), lt_of_le_of_ne h5.2 h4⟩
  exact ⟨this, h2 this⟩

/-- The pair `(τ, F⁻¹(γ|τ))` has the joint distribution of the two types. -/
theorem map_toTypes : (M.ante.measure.prod unitLaw).map M.toTypes = M.law := by
  have := isProbabilityMeasure_unitLaw
  have := M.ante.isProbabilityMeasure
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply M.measurable_toTypes hA, Measure.prod_apply (M.measurable_toTypes hA)]
  have e1 : ∀ τ, unitLaw (Prod.mk τ ⁻¹' (M.toTypes ⁻¹' A)) =
      (M.post τ).measure (Prod.mk τ ⁻¹' A) := fun τ => by
    rw [← M.map_quant τ, Measure.map_apply (M.measurable_quant_right τ)
      (measurable_prodMk_left hA)]
    rfl
  have hd := M.measurable_density.real_toNNReal.coe_nnreal_ennreal
  have hda := M.ante.measurable_dens.real_toNNReal.coe_nnreal_ennreal
  have hpm : Measurable fun τ => (M.post τ).measure (Prod.mk τ ⁻¹' A) := by
    simp only [← e1]
    exact measurable_measure_prodMk_left (M.measurable_toTypes hA)
  simp only [e1]
  rw [law, withDensity_apply _ hA, ← lintegral_indicator hA, rect,
    lintegral_prod _ (hd.indicator hA).aemeasurable, MWG.MechanismDesign.TypeDensity.measure,
    lintegral_withDensity_eq_lintegral_mul _ hda hpm]
  have e2 : ∀ τ, ∫⁻ θ in M.postSet, A.indicator (fun z : ℝ × ℝ =>
      ((M.dens z.1 z.2 * M.ante.dens z.1).toNNReal : ENNReal)) (τ, θ) =
        ((M.ante.dens τ).toNNReal : ENNReal) * (M.post τ).measure (Prod.mk τ ⁻¹' A) := fun τ => by
    have hs := measurable_prodMk_left (x := τ) hA
    have hdt := (M.post τ).measurable_dens.real_toNNReal.coe_nnreal_ennreal
    rw [MWG.MechanismDesign.TypeDensity.measure, withDensity_apply _ hs,
      ← lintegral_const_mul _ hdt, ← lintegral_indicator hs, ← lintegral_indicator
        measurableSet_Icc]
    refine lintegral_congr fun θ => ?_
    by_cases h1 : θ ∈ M.postSet
    · rw [Set.indicator_of_mem h1]
      by_cases h2 : (τ, θ) ∈ A
      · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (show θ ∈ Prod.mk τ ⁻¹' A from h2)]
        change ((M.dens τ θ * M.ante.dens τ).toNNReal : ENNReal) =
          ((M.ante.dens τ).toNNReal : ENNReal) * ((M.dens τ θ).toNNReal : ENNReal)
        rw [mul_comm, Real.toNNReal_mul (M.ante.dens_nonneg τ), ENNReal.coe_mul]
      · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem (show θ ∉ Prod.mk τ ⁻¹' A from h2)]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : θ ∈ Prod.mk τ ⁻¹' A
      · rw [Set.indicator_of_mem h2]
        change 0 = ((M.ante.dens τ).toNNReal : ENNReal) * ((M.dens τ θ).toNNReal : ENNReal)
        rw [M.dens_eq_zero τ θ h1]
        simp
      · rw [Set.indicator_of_notMem h2]
  simp only [e2]
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun τ => ?_
  by_cases h1 : τ ∈ M.anteSet
  · rw [Set.indicator_of_mem h1]
    rfl
  · rw [Set.indicator_of_notMem h1]
    change ((M.ante.dens τ).toNNReal : ENNReal) * _ = 0
    rw [M.ante.dens_eq_zero τ h1]
    simp

theorem ae_toTypes {p : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂M.law, p z) :
    ∀ᵐ z ∂M.ante.measure.prod unitLaw, p (M.toTypes z) := by
  rw [← M.map_toTypes] at h
  exact ae_of_ae_map M.measurable_toTypes.aemeasurable h

theorem law_absolutelyContinuous : M.law ≪ M.rect := withDensity_absolutelyContinuous _ _

theorem aestronglyMeasurable_toTypes {f : ℝ × ℝ → ℝ} (h : AEStronglyMeasurable f M.rect) :
    AEStronglyMeasurable (fun z => f (M.toTypes z)) (M.ante.measure.prod unitLaw) := by
  refine AEStronglyMeasurable.comp_measurable ?_ M.measurable_toTypes
  rw [M.map_toTypes]
  exact h.mono_ac M.law_absolutelyContinuous

end SeqModel

variable (M : SeqModel) {C C' : ℝ}

/-- **The buyer's payoff type is a compound of `τ` and the signal `γ = F(θ|τ)`** (Börgers, p. 219):
`θ = F⁻¹(γ|τ)`, and the formulation with `(τ, γ)` is isomorphic to that with `(τ, θ)`: for every
`τ`, `θ ↦ F(θ|τ)` is a bijection from the ex post types to `[0, 1]` with the inverse `F⁻¹(·|τ)`. -/
theorem claim_11_2_type_from_signal (τ : ℝ) :
    Set.BijOn (M.F τ) M.postSet (Set.Icc 0 1) ∧
      Set.InvOn (M.quant τ) (M.F τ) M.postSet (Set.Icc 0 1) :=
  ⟨⟨fun _ hθ => M.F_mem τ hθ, (M.strictMonoOn_F τ).injOn,
    fun γ hγ => ⟨M.quant τ γ, M.quant_mem τ γ, M.F_quant τ hγ⟩⟩,
    fun _ hθ => M.quant_F τ hθ, fun _ hγ => M.F_quant τ hγ⟩

/-- **The signal is uniform on the unit interval for every `τ`** (Börgers, p. 219):
`Pr(γ < γ₀ | τ) = γ₀`. -/
theorem claim_11_2_signal_uniform (τ : ℝ) :
    (M.post τ).measure.map (M.F τ) = unitLaw ∧ ∀ γ₀ ∈ Set.Icc (0 : ℝ) 1,
      (M.post τ).measure.real {θ | M.F τ θ < γ₀} = γ₀ := by
  refine ⟨M.map_F τ, fun γ₀ h => ?_⟩
  have e : (M.post τ).measure {θ | M.F τ θ < γ₀} = unitLaw (Set.Iio γ₀) := by
    rw [← M.map_F τ, Measure.map_apply (M.continuous_F τ).measurable measurableSet_Iio]
    rfl
  have e2 : Set.Iio γ₀ ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 γ₀ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, hx.2.le.trans h.2⟩⟩
  rw [measureReal_def, e, Measure.restrict_apply measurableSet_Iio, e2, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal h.1]

/-- **The signal `γ = F(θ|τ)` is stochastically independent of `τ`** (Börgers, p. 219). -/
theorem claim_11_2_signal_independent :
    M.law.map (fun z => (z.1, M.F z.1 z.2)) = M.ante.measure.prod unitLaw ∧
      ProbabilityTheory.IndepFun Prod.fst (fun z => M.F z.1 z.2) M.law := by
  have := isProbabilityMeasure_unitLaw
  have := M.ante.isProbabilityMeasure
  have := M.isProbabilityMeasure_law
  have hm : Measurable fun z : ℝ × ℝ => (z.1, M.F z.1 z.2) :=
    measurable_fst.prodMk M.measurable_F
  have e : M.law.map (fun z => (z.1, M.F z.1 z.2)) = M.ante.measure.prod unitLaw := by
    rw [← M.map_toTypes, Measure.map_map hm M.measurable_toTypes]
    have h : ((fun z : ℝ × ℝ => (z.1, M.F z.1 z.2)) ∘ M.toTypes) =ᵐ[M.ante.measure.prod unitLaw]
        id := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_unitLaw_mem] with z hz
      exact Prod.ext rfl (M.F_quant z.1 hz)
    rw [Measure.map_congr h, Measure.map_id]
  refine ⟨e, ?_⟩
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    M.measurable_F.aemeasurable, e]
  have e1 : M.law.map Prod.fst = M.ante.measure := by
    have := congrArg (Measure.map Prod.fst) e
    rw [Measure.map_map measurable_fst hm, Measure.map_fst_prod, measure_univ, one_smul] at this
    exact this
  have e2 : M.law.map (fun z => M.F z.1 z.2) = unitLaw := by
    have := congrArg (Measure.map Prod.snd) e
    rw [Measure.map_map measurable_snd hm, Measure.map_snd_prod, measure_univ, one_smul] at this
    exact this
  rw [e1, e2]

/-! ### The derivative of the quantile function in the ex ante type -/

namespace SeqModel

/-- The density `f(θ|τ)` is Lipschitz in `τ` with the constant `C`, uniformly in the interior ex
post types. -/
def IsLipDens (M : SeqModel) (C : ℝ) : Prop := ∀ θ ∈ Set.Ioo M.lo M.hi, ∀ τ ∈ M.anteSet,
  ∀ τ' ∈ M.anteSet, |M.dens τ θ - M.dens τ' θ| ≤ C * |τ - τ'|

/-- The assumptions of p. 205 imply that `f(θ|τ)` is Lipschitz in `τ`. -/
theorem IsPrinted.isLipDens {M : SeqModel} (h : M.IsPrinted C) : M.IsLipDens C := by
  intro θ hθ τ hτ τ' hτ'
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => M.dens s θ) (C := C)
    (fun s hs => (h.dens_diff θ hθ' s hs).hasDerivWithinAt) (fun s hs => by
      rw [Real.norm_eq_abs]; exact h.dens_bound s hs θ hθ') (convex_Icc _ _) hτ' hτ
  simpa [Real.norm_eq_abs] using this

/-- `linModel a` has a density that is Lipschitz in `τ`, for every `a ∈ [0, 1]`. -/
theorem linModel_isLipDens {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (linModel a ha).IsLipDens 1 := by
  intro θ hθ τ hτ τ' hτ'
  have hθ' : θ ∈ Set.Ioo (0 : ℝ) 1 := hθ
  rw [linModel_dens ha hτ (Set.Ioo_subset_Icc_self hθ') (Or.inr hθ'.1),
    linModel_dens ha hτ' (Set.Ioo_subset_Icc_self hθ') (Or.inr hθ'.1)]
  have e : 1 + a * τ * (2 * θ - 1) - (1 + a * τ' * (2 * θ - 1)) =
      a * (2 * θ - 1) * (τ - τ') := by ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [ha.1, ha.2, hθ'.1, hθ'.2, mul_nonneg ha.1 hθ'.1.le,
    mul_nonneg ha.1 (sub_nonneg.2 hθ'.2.le)]

variable {M : SeqModel}

/-- The quantile of an interior signal is continuous in the signal. -/
theorem continuousAt_quant (τ : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo M.lo M.hi) :
    ContinuousAt (M.quant τ) (M.F τ θ) := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have h01 : M.F τ θ ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 := M.strictMonoOn_F τ M.lo_mem hθ' hθ.1
    have h2 := M.strictMonoOn_F τ hθ' M.hi_mem hθ.2
    rw [M.F_lo] at h1
    rw [M.F_hi] at h2
    exact ⟨h1, h2⟩
  rw [ContinuousAt, M.quant_F τ hθ', tendsto_order]
  constructor
  · intro a ha
    set b := max a ((M.lo + θ) / 2) with hb
    have hb1 : b < θ := max_lt ha (by linarith [hθ.1])
    have hb2 : b ∈ M.postSet :=
      ⟨le_trans (by linarith [hθ.1]) (le_max_right _ _), hb1.le.trans hθ'.2⟩
    filter_upwards [Ioo_mem_nhds h01.1 h01.2, lt_mem_nhds (M.strictMonoOn_F τ hb2 hθ' hb1)]
      with γ h1 h2
    exact (le_max_left _ _).trans_lt ((M.lt_quant_iff τ (Set.Ioo_subset_Icc_self h1) hb2).2 h2)
  · intro a ha
    set b := min a ((M.hi + θ) / 2) with hb
    have hb1 : θ < b := lt_min ha (by linarith [hθ.2])
    have hb2 : b ∈ M.postSet :=
      ⟨hθ'.1.trans hb1.le, le_trans (min_le_right _ _) (by linarith [hθ.2])⟩
    filter_upwards [Ioo_mem_nhds h01.1 h01.2, gt_mem_nhds (M.strictMonoOn_F τ hθ' hb2 hb1)]
      with γ h1 h2
    exact ((M.quant_lt_iff τ (Set.Ioo_subset_Icc_self h1) hb2).2 h2).trans_le (min_le_left _ _)

/-- The quantile of an interior signal is continuous in the ex ante type. -/
theorem IsSmooth.tendsto_quant (hM : M.IsSmooth C) {τ θ : ℝ} (hτ : τ ∈ M.anteSet)
    (hθ : θ ∈ Set.Ioo M.lo M.hi) :
    Tendsto (fun s => M.quant s (M.F τ θ)) (𝓝[M.anteSet] τ) (𝓝 θ) := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have h01 := M.F_mem τ hθ'
  have hc : ∀ b ∈ M.postSet, Tendsto (fun s => M.F s b) (𝓝[M.anteSet] τ) (𝓝 (M.F τ b)) :=
    fun b hb => (hM.diff b hb).continuousOn τ hτ
  rw [tendsto_order]
  constructor
  · intro a ha
    set b := max a ((M.lo + θ) / 2) with hb
    have hb1 : b < θ := max_lt ha (by linarith [hθ.1])
    have hb2 : b ∈ M.postSet :=
      ⟨le_trans (by linarith [hθ.1]) (le_max_right _ _), hb1.le.trans hθ'.2⟩
    filter_upwards [(hc b hb2).eventually (gt_mem_nhds (M.strictMonoOn_F τ hb2 hθ' hb1))] with s h2
    exact (le_max_left _ _).trans_lt ((M.lt_quant_iff s h01 hb2).2 h2)
  · intro a ha
    set b := min a ((M.hi + θ) / 2) with hb
    have hb1 : θ < b := lt_min ha (by linarith [hθ.2])
    have hb2 : b ∈ M.postSet :=
      ⟨hθ'.1.trans hb1.le, le_trans (min_le_right _ _) (by linarith [hθ.2])⟩
    filter_upwards [(hc b hb2).eventually (lt_mem_nhds (M.strictMonoOn_F τ hθ' hb2 hb1))] with s h2
    exact ((M.quant_lt_iff s h01 hb2).2 h2).trans_le (min_le_left _ _)

/-- The derivative of `F⁻¹(γ|τ)` in `τ` at a point where `F(·|τ)` has the derivative `f(·|τ)`. -/
theorem IsSmooth.hasDerivWithinAt_quant (hM : M.IsSmooth C) (hl : M.IsLipDens C') {τ θ : ℝ}
    (hτ : τ ∈ M.anteSet) (hθ : θ ∈ Set.Ioo M.lo M.hi)
    (hd : HasDerivAt (M.F τ) (M.dens τ θ) θ) :
    HasDerivWithinAt (fun s => M.quant s (M.F τ θ)) (-M.dF τ θ / M.dens τ θ) M.anteSet τ := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have h01 := M.F_mem τ hθ'
  have hpos := M.dens_pos τ θ hθ'
  have hT := hM.tendsto_quant hτ hθ
  -- `k s = F(θ_s|τ)` with `θ_s = F⁻¹(γ|s)`
  have hk : HasDerivWithinAt (fun s => M.F τ (M.quant s (M.F τ θ))) (-M.dF τ θ) M.anteSet τ := by
    have h1 : HasDerivWithinAt (fun s => M.F τ θ + (M.F τ θ - M.F s θ)) (-M.dF τ θ)
        M.anteSet τ := by
      have := ((hM.hasDerivWithinAt hτ hθ').const_sub (M.F τ θ)).const_add (M.F τ θ)
      simpa using this
    have h2 : HasDerivWithinAt (fun s => M.F τ (M.quant s (M.F τ θ)) -
        (M.F τ θ + (M.F τ θ - M.F s θ))) 0 M.anteSet τ := by
      rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      have hC : 0 < |C'| + 1 := by positivity
      have h3 : ∀ᶠ s in 𝓝[M.anteSet] τ, |M.quant s (M.F τ θ) - θ| < ε / (|C'| + 1) := by
        have := (tendsto_iff_dist_tendsto_zero.1 hT).eventually (gt_mem_nhds (div_pos hε hC))
        simpa [Real.dist_eq] using this
      filter_upwards [h3, self_mem_nhdsWithin] with s hs hsm
      set x := M.quant s (M.F τ θ) with hx
      have hxm : x ∈ M.postSet := M.quant_mem _ _
      have hFx : M.F s x = M.F τ θ := M.F_quant s h01
      have e1 : ∀ r, M.F r x - M.F r θ = ∫ y in θ..x, M.dens r y := fun r =>
        intervalIntegral.integral_interval_sub_left (M.intervalIntegrable_dens r _ _)
          (M.intervalIntegrable_dens r _ _)
      have e2 : M.F τ x - (M.F τ θ + (M.F τ θ - M.F s θ)) =
          ∫ y in θ..x, (M.dens τ y - M.dens s y) := by
        rw [intervalIntegral.integral_sub (M.intervalIntegrable_dens τ _ _)
          (M.intervalIntegrable_dens s _ _), ← e1 τ, ← e1 s, hFx]
        ring
      have e3 : M.F τ (M.quant τ (M.F τ θ)) - (M.F τ θ + (M.F τ θ - M.F τ θ)) = 0 := by
        rw [M.F_quant τ h01]
        ring
      rw [e2, e3, sub_zero, smul_zero, sub_zero]
      have h4 : ‖∫ y in θ..x, (M.dens τ y - M.dens s y)‖ ≤ (|C'| * |τ - s|) * |x - θ| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
        have h5 : ∀ᵐ y : ℝ, y ≠ M.hi := by simp [ae_iff]
        filter_upwards [h5] with y hy hyx
        have hy1 : y ∈ Set.Ioo M.lo M.hi := by
          rw [Set.uIoc] at hyx
          exact ⟨(le_min hθ'.1 hxm.1).trans_lt hyx.1,
            lt_of_le_of_ne (hyx.2.trans (max_le hθ'.2 hxm.2)) hy⟩
        rw [Real.norm_eq_abs]
        exact (hl y hy1 τ hτ s hsm).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
      refine h4.trans ?_
      rw [Real.norm_eq_abs, abs_sub_comm s τ]
      have h6 : |C'| * |x - θ| ≤ ε := by
        have := (lt_div_iff₀ hC).1 hs
        nlinarith [abs_nonneg (x - θ), abs_nonneg C']
      nlinarith [abs_nonneg (τ - s)]
    have h3 := h2.add h1
    refine (h3.congr_deriv (zero_add _)).congr (fun s _ => ?_) ?_
    · simp
    · simp
  have hq : HasDerivAt (M.quant τ) (M.dens τ θ)⁻¹ (M.F τ θ) := by
    refine HasDerivAt.of_local_left_inverse (continuousAt_quant τ hθ)
      (by rwa [M.quant_F τ hθ']) hpos.ne' ?_
    have h1 := M.strictMonoOn_F τ M.lo_mem hθ' hθ.1
    have h2 := M.strictMonoOn_F τ hθ' M.hi_mem hθ.2
    rw [M.F_lo] at h1
    rw [M.F_hi] at h2
    filter_upwards [Ioo_mem_nhds h1 h2] with γ hγ
    exact M.F_quant τ (Set.Ioo_subset_Icc_self hγ)
  have hq' : HasDerivAt (M.quant τ) (M.dens τ θ)⁻¹
      ((fun s => M.F τ (M.quant s (M.F τ θ))) τ) := by
    change HasDerivAt _ _ (M.F τ (M.quant τ (M.F τ θ)))
    rwa [M.F_quant τ h01]
  have h := hq'.comp_hasDerivWithinAt τ hk
  refine (h.congr_deriv (by rw [mul_comm]; rfl)).congr (fun s _ => ?_) ?_
  · exact (M.quant_F τ (M.quant_mem _ _)).symm
  · exact (M.quant_F τ (M.quant_mem _ _)).symm

/-- The derivative `∂F⁻¹(γ|τ)/∂τ` (one-sided at the lowest and the highest ex ante type). -/
noncomputable def dquant (M : SeqModel) (τ γ : ℝ) : ℝ :=
  derivWithin (fun s => M.quant s γ) M.anteSet τ

/-- `-(∂F(θ|τ)/∂τ)/f(θ|τ)` at `θ = F⁻¹(γ|τ)`. -/
noncomputable def qslope (M : SeqModel) (τ γ : ℝ) : ℝ :=
  -M.dF τ (M.quant τ γ) / M.dens τ (M.quant τ γ)

theorem ae_hasDerivAt_F (M : SeqModel) (τ : ℝ) :
    ∀ᵐ θ ∂(M.post τ).measure, θ ∈ Set.Ioo M.lo M.hi ∧ HasDerivAt (M.F τ) (M.dens τ θ) θ := by
  refine M.ae_post ?_
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
    (M.integrable_dens τ).locallyIntegrable] with θ h _
  exact h M.lo

/-- For almost every `γ` the quantile has the derivative `qslope` in `τ`. -/
theorem IsSmooth.ae_hasDerivWithinAt_quant (hM : M.IsSmooth C) (hl : M.IsLipDens C') {τ : ℝ}
    (hτ : τ ∈ M.anteSet) : ∀ᵐ γ ∂unitLaw,
      HasDerivWithinAt (fun s => M.quant s γ) (M.qslope τ γ) M.anteSet τ := by
  filter_upwards [M.ae_quant (M.ae_hasDerivAt_F τ), ae_unitLaw_mem] with γ h1 h2
  have := hM.hasDerivWithinAt_quant hl hτ h1.1 h1.2
  rwa [M.F_quant τ h2] at this

end SeqModel

variable {M}

/-- **The derivative of the quantile** (Börgers, pp. 220-221):
`∂F⁻¹(γ|τ)/∂τ = -(∂F(θ|τ)/∂τ)/f(θ|τ)` at `θ = F⁻¹(γ|τ)`. For every `τ` this holds for almost every
`γ`; if `f(·|τ)` is continuous it holds for every `γ ∈ (0, 1)`. -/
theorem claim_11_2_quantile_deriv (hM : M.IsSmooth C) (hl : M.IsLipDens C') {τ : ℝ}
    (hτ : τ ∈ M.anteSet) :
    (∀ᵐ γ ∂unitLaw, DifferentiableWithinAt ℝ (fun s => M.quant s γ) M.anteSet τ ∧
      M.dF τ (M.quant τ γ) / M.dens τ (M.quant τ γ) = -M.dquant τ γ) ∧
    (ContinuousOn (M.dens τ) (Set.Ioo M.lo M.hi) → ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (fun s => M.quant s γ) M.anteSet τ ∧
        M.dF τ (M.quant τ γ) / M.dens τ (M.quant τ γ) = -M.dquant τ γ) := by
  have key : ∀ γ, HasDerivWithinAt (fun s => M.quant s γ) (M.qslope τ γ) M.anteSet τ →
      DifferentiableWithinAt ℝ (fun s => M.quant s γ) M.anteSet τ ∧
        M.dF τ (M.quant τ γ) / M.dens τ (M.quant τ γ) = -M.dquant τ γ := fun γ h => by
    refine ⟨h.differentiableWithinAt, ?_⟩
    rw [SeqModel.dquant, h.derivWithin (M.uniqueDiffOn_anteSet τ hτ), SeqModel.qslope]
    ring
  refine ⟨?_, fun hc γ hγ => key γ ?_⟩
  · filter_upwards [hM.ae_hasDerivWithinAt_quant hl hτ] with γ h
    exact key γ h
  · have hγ' := Set.Ioo_subset_Icc_self hγ
    have hθ : M.quant τ γ ∈ Set.Ioo M.lo M.hi := by
      constructor
      · rw [M.lt_quant_iff τ hγ' M.lo_mem, M.F_lo]
        exact hγ.1
      · rw [M.quant_lt_iff τ hγ' M.hi_mem, M.F_hi]
        exact hγ.2
    have hd : HasDerivAt (M.F τ) (M.dens τ (M.quant τ γ)) (M.quant τ γ) :=
      intervalIntegral.integral_hasDerivAt_right (M.intervalIntegrable_dens τ _ _)
        ((M.post τ).measurable_dens.stronglyMeasurable.stronglyMeasurableAtFilter)
        (hc.continuousAt (Ioo_mem_nhds hθ.1 hθ.2))
    have := hM.hasDerivWithinAt_quant hl hτ hθ hd
    rwa [M.F_quant τ hγ'] at this

end Borgers.DynamicDesign
