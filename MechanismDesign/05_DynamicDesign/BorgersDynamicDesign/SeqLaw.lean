/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SequentialSetup
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Order.UpperLower

/-!
# Sequential screening: the joint distribution of the two types

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 205-218).

* `SeqModel.rect`: Lebesgue measure on the rectangle of types; `SeqModel.law`: the joint
  distribution of `(τ, θ)`, with the density `g(τ) f(θ|τ)`. The two have the same null sets
  (`SeqModel.ae_law_iff`), so "outside a set of probability zero" can be read either way.
* `SeqModel.integral_rect`, `SeqModel.integral_law`: Fubini's theorem in the book's notation.
* `SeqModel.measurable_F`, `SeqModel.aestronglyMeasurable_dF`: `F(θ|τ)` and `∂F(θ|τ)/∂τ` are jointly
  measurable.
* `SeqModel.aestronglyMeasurable_of_monotone`: an allocation rule that is increasing in both types
  is jointly measurable.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

namespace SeqModel

variable (M : SeqModel)

/-- Lebesgue measure on the rectangle of types. -/
noncomputable def rect : Measure (ℝ × ℝ) :=
  (volume.restrict M.anteSet).prod (volume.restrict M.postSet)

theorem isFiniteMeasure_rect : IsFiniteMeasure M.rect := by
  unfold rect
  infer_instance

theorem rect_eq : M.rect = (volume : Measure (ℝ × ℝ)).restrict (M.anteSet ×ˢ M.postSet) := by
  rw [rect, Measure.prod_restrict]
  rfl

theorem ae_rect_mem : ∀ᵐ z ∂M.rect, z.1 ∈ M.anteSet ∧ z.2 ∈ M.postSet := by
  rw [rect_eq]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

/-- Almost every point of the rectangle is an interior point. -/
theorem ae_rect_mem_Ioo :
    ∀ᵐ z ∂M.rect, z.1 ∈ Set.Ioo M.ante.lo M.ante.hi ∧ z.2 ∈ Set.Ioo M.lo M.hi := by
  have e : M.rect = (volume : Measure (ℝ × ℝ)).restrict
      (Set.Ioo M.ante.lo M.ante.hi ×ˢ Set.Ioo M.lo M.hi) := by
    rw [rect, anteSet, postSet, ← restrict_Ioo_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc,
      Measure.prod_restrict]
    rfl
  rw [e]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

/-- Fubini's theorem on the rectangle, in the notation of the book. -/
theorem integral_rect {h : ℝ → ℝ → ℝ} (hh : Integrable (fun z : ℝ × ℝ => h z.1 z.2) M.rect) :
    ∫ τ in M.ante.lo..M.ante.hi, ∫ θ in M.lo..M.hi, h τ θ = ∫ z, h z.1 z.2 ∂M.rect := by
  rw [rect, integral_prod _ hh, intervalIntegral.integral_of_le M.ante.lo_lt_hi.le,
    ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  change ∫ θ in M.lo..M.hi, h τ θ = _
  rw [intervalIntegral.integral_of_le M.lo_lt_hi.le, ← integral_Icc_eq_integral_Ioc]

theorem intervalIntegrable_inner {h : ℝ → ℝ → ℝ}
    (hh : Integrable (fun z : ℝ × ℝ => h z.1 z.2) M.rect) :
    IntervalIntegrable (fun τ => ∫ θ in M.lo..M.hi, h τ θ) volume M.ante.lo M.ante.hi := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le M.ante.lo_lt_hi.le]
  refine (hh.integral_prod_left).congr (Filter.Eventually.of_forall fun τ => ?_)
  change _ = ∫ θ in M.lo..M.hi, h τ θ
  rw [intervalIntegral.integral_of_le M.lo_lt_hi.le, ← integral_Icc_eq_integral_Ioc]

/-- A bounded measurable function on the rectangle is integrable. -/
theorem integrable_rect_of_bound {h : ℝ × ℝ → ℝ} (hm : AEStronglyMeasurable h M.rect) (B : ℝ)
    (hb : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, |h (τ, θ)| ≤ B) : Integrable h M.rect := by
  have := M.isFiniteMeasure_rect
  refine Integrable.of_bound hm B ?_
  filter_upwards [M.ae_rect_mem] with z hz
  exact hb z.1 hz.1 z.2 hz.2

/-- The joint density `f(θ|τ) g(τ)` is integrable on the rectangle. -/
theorem integrable_density :
    Integrable (fun z : ℝ × ℝ => M.dens z.1 z.2 * M.ante.dens z.1) M.rect := by
  have hm : Measurable fun z : ℝ × ℝ => M.dens z.1 z.2 * M.ante.dens z.1 :=
    M.measurable_dens.mul (M.ante.measurable_dens.comp measurable_fst)
  rw [rect, integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun τ =>
    ((M.integrable_dens τ).mul_const (M.ante.dens τ)).integrableOn (s := M.postSet), ?_⟩
  refine (M.ante.integrable_dens.integrableOn (s := M.anteSet)).congr
    (Filter.Eventually.of_forall fun τ => ?_)
  change M.ante.dens τ = ∫ θ in M.postSet, ‖M.dens τ θ * M.ante.dens τ‖
  have e : ∀ θ, ‖M.dens τ θ * M.ante.dens τ‖ = M.dens τ θ * M.ante.dens τ := fun θ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (M.dens_nonneg τ θ) (M.ante.dens_nonneg τ))]
  simp only [e]
  rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le M.lo_lt_hi.le, M.integral_dens, one_mul]

/-- A bounded measurable function times the joint density is integrable. -/
theorem integrable_mul_density {h : ℝ × ℝ → ℝ} (hm : AEStronglyMeasurable h M.rect) (B : ℝ)
    (hb : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, |h (τ, θ)| ≤ B) :
    Integrable (fun z => h z * (M.dens z.1 z.2 * M.ante.dens z.1)) M.rect := by
  refine M.integrable_density.bdd_mul (c := B) hm ?_
  filter_upwards [M.ae_rect_mem] with z hz
  exact hb z.1 hz.1 z.2 hz.2

/-- **The joint distribution of the two types** (Börgers, p. 205): density `f(θ|τ) g(τ)`. -/
noncomputable def law : Measure (ℝ × ℝ) :=
  M.rect.withDensity fun z => ((M.dens z.1 z.2 * M.ante.dens z.1).toNNReal : ENNReal)

theorem measurable_density : Measurable fun z : ℝ × ℝ => M.dens z.1 z.2 * M.ante.dens z.1 :=
  M.measurable_dens.mul (M.ante.measurable_dens.comp measurable_fst)

/-- A property holds with probability one iff it holds at almost every point of the rectangle. -/
theorem ae_law_iff {p : ℝ × ℝ → Prop} : (∀ᵐ z ∂M.law, p z) ↔ ∀ᵐ z ∂M.rect, p z := by
  rw [law, ae_withDensity_iff M.measurable_density.real_toNNReal.coe_nnreal_ennreal]
  refine ⟨fun h => ?_, fun h => h.mono fun z hz _ => hz⟩
  filter_upwards [h, M.ae_rect_mem] with z hz hm
  refine hz ?_
  have : 0 < M.dens z.1 z.2 * M.ante.dens z.1 :=
    mul_pos (M.dens_pos _ _ hm.2) (M.ante.dens_pos _ hm.1)
  simpa using this

theorem integral_law (h : ℝ → ℝ → ℝ)
    (hh : Integrable (fun z : ℝ × ℝ => h z.1 z.2 * (M.dens z.1 z.2 * M.ante.dens z.1)) M.rect) :
    ∫ z, h z.1 z.2 ∂M.law =
      ∫ τ in M.ante.lo..M.ante.hi, (∫ θ in M.lo..M.hi, h τ θ * M.dens τ θ) * M.ante.dens τ := by
  have e1 : ∀ τ, (∫ θ in M.lo..M.hi, h τ θ * M.dens τ θ) * M.ante.dens τ =
      ∫ θ in M.lo..M.hi, h τ θ * (M.dens τ θ * M.ante.dens τ) := fun τ => by
    rw [← intervalIntegral.integral_mul_const]
    simp only [mul_assoc]
  simp only [e1]
  rw [M.integral_rect hh, law,
    integral_withDensity_eq_integral_smul M.measurable_density.real_toNNReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change (M.dens z.1 z.2 * M.ante.dens z.1).toNNReal • h z.1 z.2 = _
  rw [NNReal.smul_def, Real.coe_toNNReal _ (mul_nonneg (M.dens_nonneg _ _)
    (M.ante.dens_nonneg _)), smul_eq_mul, mul_comm]

/-- The joint distribution is a probability measure. -/
theorem isProbabilityMeasure_law : IsProbabilityMeasure M.law := by
  refine ⟨?_⟩
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change ∫⁻ z, ENNReal.ofReal (M.dens z.1 z.2 * M.ante.dens z.1) ∂M.rect = 1
  rw [← ofReal_integral_eq_lintegral_ofReal M.integrable_density
    (Filter.Eventually.of_forall fun z => mul_nonneg (M.dens_nonneg _ _) (M.ante.dens_nonneg _)),
    ← M.integral_rect (h := fun τ θ => M.dens τ θ * M.ante.dens τ) M.integrable_density]
  simp only [intervalIntegral.integral_mul_const, M.integral_dens, one_mul, M.ante.integral_dens,
    ENNReal.ofReal_one]

/-- `F(θ|τ)` is jointly measurable in `(τ, θ)`. -/
theorem measurable_F : Measurable fun z : ℝ × ℝ => M.F z.1 z.2 := by
  have hd : Measurable fun p : (ℝ × ℝ) × ℝ => M.dens p.1.1 p.2 :=
    M.measurable_dens.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h1 : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.2 ∈ Set.Ioc M.lo p.1.2} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  have h2 : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.2 ∈ Set.Ioc p.1.2 M.lo} :=
    (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have m1 := ((hd.indicator h1).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have m2 := ((hd.indicator h2).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert m1.sub m2 using 1
  funext z
  change ∫ x in M.lo..z.2, M.dens z.1 x = _
  rw [intervalIntegral, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  rfl

/-- `∂F(θ|τ)/∂τ` is jointly measurable. -/
theorem IsSmooth.aestronglyMeasurable_dF {M : SeqModel} {C : ℝ} (h : M.IsSmooth C) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => M.dF z.1 z.2) M.rect := by
  have hs : ∀ n : ℕ, AEMeasurable (fun z : ℝ × ℝ => ((1 : ℝ) / ((n : ℝ) + 1))⁻¹ *
      (M.F (z.1 + 1 / ((n : ℝ) + 1)) z.2 - M.F z.1 z.2)) M.rect := fun n => by
    have h1 : Measurable fun z : ℝ × ℝ => M.F (z.1 + 1 / ((n : ℝ) + 1)) z.2 :=
      M.measurable_F.comp ((measurable_fst.add_const _).prodMk measurable_snd)
    exact ((h1.sub M.measurable_F).const_mul _).aemeasurable
  refine (aemeasurable_of_tendsto_metrizable_ae Filter.atTop hs ?_).aestronglyMeasurable
  filter_upwards [M.ae_rect_mem_Ioo] with z hz
  have hd := (h.hasDerivAt hz.1 (Set.Ioo_subset_Icc_self hz.2)).tendsto_slope_zero
  have ht : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop
      (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun n => ?_⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact this.ne'
  exact hd.comp ht

/-- An allocation rule that is increasing in both types is jointly measurable. -/
theorem aestronglyMeasurable_of_monotone {q : ℝ → ℝ → ℝ}
    (h1 : ∀ τ ∈ M.anteSet, MonotoneOn (q τ) M.postSet)
    (h2 : ∀ θ ∈ M.postSet, MonotoneOn (fun τ => q τ θ) M.anteSet) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => q z.1 z.2) M.rect := by
  set Q : ℝ × ℝ → ℝ := fun z => q (Set.projIcc _ _ M.ante.lo_lt_hi.le z.1)
    (Set.projIcc _ _ M.lo_lt_hi.le z.2) with hQ
  have hmono : Monotone Q := fun x y hxy =>
    (h1 _ (Subtype.coe_prop _) (Subtype.coe_prop _) (Subtype.coe_prop _)
      (Set.monotone_projIcc _ hxy.2)).trans
    (h2 _ (Subtype.coe_prop _) (Subtype.coe_prop _) (Subtype.coe_prop _)
      (Set.monotone_projIcc _ hxy.1))
  have hnull : ∀ c, NullMeasurableSet (Q ⁻¹' Set.Ioi c) (volume : Measure (ℝ × ℝ)) := fun c => by
    set e := MeasurableEquiv.finTwoArrow (α := ℝ)
    have hu : IsUpperSet (e ⁻¹' (Q ⁻¹' Set.Ioi c)) := fun x y hxy hx =>
      lt_of_lt_of_le hx (hmono ⟨hxy 0, hxy 1⟩)
    have := hu.ordConnected.nullMeasurableSet.preimage
      (volume_preserving_finTwoArrow ℝ).symm.quasiMeasurePreserving
    convert this using 1
    ext z
    simp [e]
  have hQm : AEMeasurable Q (volume : Measure (ℝ × ℝ)) :=
    NullMeasurable.aemeasurable fun s hs =>
      (@measurable_of_Ioi ℝ (NullMeasurableSpace (ℝ × ℝ) volume) _ _ _ _ _ _ _ Q hnull) hs
  rw [rect_eq]
  refine (hQm.mono_measure Measure.restrict_le_self).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
  simp only [hQ, Set.projIcc_of_mem _ hz.1, Set.projIcc_of_mem _ hz.2]

end SeqModel

end Borgers.DynamicDesign
