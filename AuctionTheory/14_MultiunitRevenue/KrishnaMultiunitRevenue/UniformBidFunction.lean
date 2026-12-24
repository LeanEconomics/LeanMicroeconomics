/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.HazardRates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The bid function for the second unit in the uniform-price auction

Krishna, *Auction Theory*, §14.2 (pp. 208-209): the solution of the differential equation (14.9).
`D` is the distribution `F_2` of the value of the second unit, on `[0, ω]` with `ω` finite.

* `uniformBid D`: `β(z) = z - (1 - F_2(z)) ∫₀ᶻ dy / (1 - F_2(y))`, which also makes sense at
  `z = ω`, where the hazard rate does not exist.
* `uniformBid_strictMonoOn`, `uniformBid_continuousOn`, `uniformBid_mem`: `β` is strictly increasing
  and continuous on `[0, ω]`, `β(0) = 0`, `β(ω) = ω`, and `0 ≤ β(z) ≤ z`.
* `uniformBid_equation`: the integral equation on p. 208 on all of `[0, ω]`.
* `equation_14_9`: the differential equation; `equation_14_9_unique`, `equation_integral_unique`:
  `β` is the only solution of the differential equation and of the integral equation.
* `equation_14_10`: `β(z) = ∫₀ᶻ y λ_2(y) L(y|z) dy`, which is `∫₀ᶻ y dL(y|z)`. The formula (14.10)
  as printed has a further factor `λ_2(y)`.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations

/-- **pp. 208-209** (Krishna): the bid for the second unit in the uniform-price auction,
`β(z) = z - (1 - F_2(z)) ∫₀ᶻ dy / (1 - F_2(y))`. See `equation_14_10` for the formula of the
text. -/
noncomputable def uniformBid (D : ValueDist) (z : ℝ) : ℝ :=
  z - (1 - D.F z) * ∫ y in (0 : ℝ)..z, (1 - D.F y)⁻¹

variable {D : ValueDist} {ω : ℝ} (hω : D.ω = (ω : EReal))

include hω

theorem omega_pos : 0 < ω := by
  have h := D.ω_pos
  rw [hω] at h
  exact_mod_cast h

/-- Below `ω` the probability of a higher value is positive. -/
theorem tail_pos {z : ℝ} (hz : z < ω) : 0 < 1 - D.F z :=
  D.one_sub_F_pos (by rw [hω]; exact_mod_cast hz)

theorem tail_zero {z : ℝ} (hz : ω ≤ z) : 1 - D.F z = 0 := by
  rw [D.F_eq_one (by rw [hω]; exact_mod_cast hz), sub_self]

theorem mem_openSupport_iff {z : ℝ} : z ∈ openSupport D.ω ↔ z ∈ Set.Ioo 0 ω := by
  rw [hω, openSupport_coe]

theorem tailInv_continuousOn : ContinuousOn (fun y => (1 - D.F y)⁻¹) (Set.Iio ω) :=
  (continuous_const.sub D.F_continuous).continuousOn.inv₀ fun _ hy => (tail_pos hω hy).ne'

theorem tailInv_integrable {a b : ℝ} (ha : a < ω) (hb : b < ω) :
    IntervalIntegrable (fun y => (1 - D.F y)⁻¹) volume a b :=
  ((tailInv_continuousOn hω).mono fun _ hy => hy.2.trans_lt (max_lt ha hb)).intervalIntegrable

omit hω in
theorem uniformBid_of_nonpos {z : ℝ} (hz : z ≤ 0) : uniformBid D z = 0 := by
  have h : ∫ y in (0 : ℝ)..z, (1 - D.F y)⁻¹ = ∫ _y in (0 : ℝ)..z, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_ge hz] at hy
    simp [D.F_eq_zero hy.2]
  rw [uniformBid, h, D.F_eq_zero hz]
  simp

omit hω in
/-- `β(0) = 0`. -/
theorem uniformBid_zero : uniformBid D 0 = 0 := uniformBid_of_nonpos le_rfl

/-- `β(ω) = ω`: at the highest value the bid is truthful. -/
theorem uniformBid_of_ge {z : ℝ} (hz : ω ≤ z) : uniformBid D z = z := by
  rw [uniformBid, tail_zero hω hz, zero_mul, sub_zero]

/-- `β` is strictly increasing on `[0, ω]`. No differentiability is used. -/
theorem uniformBid_lt {z z' : ℝ} (hz : 0 ≤ z) (hzz : z < z') (hz' : z' ≤ ω) :
    uniformBid D z < uniformBid D z' := by
  have hH : ∀ {z : ℝ}, 0 ≤ z → 0 ≤ ∫ y in (0 : ℝ)..z, (1 - D.F y)⁻¹ := fun hz =>
    intervalIntegral.integral_nonneg hz fun y _ => inv_nonneg.2 (sub_nonneg.2 (D.F_le_one y))
  rcases hz'.eq_or_lt with h | h
  · rw [uniformBid_of_ge hω h.ge, uniformBid]
    have := mul_nonneg (sub_nonneg.2 (D.F_le_one z)) (hH hz)
    linarith
  · have hS := tail_pos hω h
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (tailInv_integrable hω (omega_pos hω) (hzz.trans h)) (tailInv_integrable hω (hzz.trans h) h)
    have h2 : ∫ y in z..z', (1 - D.F y)⁻¹ < ∫ _y in z..z', (1 - D.F z')⁻¹ := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hzz
        ((tailInv_continuousOn hω).mono fun y hy => hy.2.trans_lt h) continuousOn_const
        (fun y hy => ?_) ⟨z, ⟨le_rfl, hzz.le⟩, ?_⟩
      · exact inv_anti₀ hS (sub_le_sub_left (D.F_mono hy.2) 1)
      · refine inv_strictAnti₀ hS (sub_lt_sub_left ?_ 1)
        exact D.F_strictMonoOn_of_lt hz ((mem_openSupport_iff hω).2 ⟨hz.trans_lt hzz, h⟩) hzz
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have h3 := mul_lt_mul_of_pos_left h2 hS
    have h4 : (1 - D.F z') * ((z' - z) * (1 - D.F z')⁻¹) = z' - z := by field_simp
    have h5 := mul_nonneg (sub_nonneg.2 (D.F_mono hzz.le)) (hH hz)
    rw [h4] at h3
    rw [uniformBid, uniformBid, ← h1]
    nlinarith

theorem uniformBid_strictMonoOn : StrictMonoOn (uniformBid D) (Set.Icc 0 ω) :=
  fun _ hz _ hz' h => uniformBid_lt hω hz.1 h hz'.2

theorem uniformBid_monotone : Monotone (uniformBid D) := by
  intro z z' h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  have h0 := omega_pos hω
  rcases le_or_gt z' 0 with h1 | h1
  · rw [uniformBid_of_nonpos h1, uniformBid_of_nonpos (h.le.trans h1)]
  have h2 : 0 ≤ uniformBid D z' := by
    rcases le_or_gt z' ω with h3 | h3
    · rw [← uniformBid_zero (D := D)]
      exact (uniformBid_lt hω le_rfl h1 h3).le
    · rw [uniformBid_of_ge hω h3.le]
      exact h1.le
  rcases le_or_gt z 0 with h3 | h3
  · rw [uniformBid_of_nonpos h3]
    exact h2
  rcases le_or_gt z' ω with h4 | h4
  · exact (uniformBid_lt hω h3.le h h4).le
  · rw [uniformBid_of_ge hω h4.le]
    rcases le_or_gt z ω with h5 | h5
    · refine le_trans ?_ h4.le
      rw [← uniformBid_of_ge hω le_rfl]
      rcases h5.eq_or_lt with h6 | h6
      · rw [h6]
      · exact (uniformBid_lt hω h3.le h6 le_rfl).le
    · rw [uniformBid_of_ge hω h5.le]
      exact h.le

theorem uniformBid_measurable : Measurable (uniformBid D) := (uniformBid_monotone hω).measurable

omit hω in
theorem uniformBid_le {z : ℝ} (hz : 0 ≤ z) : uniformBid D z ≤ z :=
  sub_le_self _ (mul_nonneg (sub_nonneg.2 (D.F_le_one z))
    (intervalIntegral.integral_nonneg hz fun y _ => inv_nonneg.2 (sub_nonneg.2 (D.F_le_one y))))

theorem uniformBid_nonneg (z : ℝ) : 0 ≤ uniformBid D z := by
  rcases le_or_gt z 0 with h | h
  · rw [uniformBid_of_nonpos h]
  · rw [← uniformBid_zero (D := D)]
    exact uniformBid_monotone hω h.le

/-- `0 ≤ β(z) ≤ z` on `[0, ω]`: bids are shaded. -/
theorem uniformBid_mem {z : ℝ} (hz : z ∈ Set.Icc 0 ω) :
    uniformBid D z ∈ Set.Icc 0 ω ∧ uniformBid D z ≤ z :=
  ⟨⟨uniformBid_nonneg hω z, (uniformBid_le hz.1).trans hz.2⟩, uniformBid_le hz.1⟩

/-- `β(z) < z` for `0 < z < ω`: there is demand reduction for all types except the extreme ones. -/
theorem uniformBid_lt_self {z : ℝ} (hz : z ∈ Set.Ioo 0 ω) : uniformBid D z < z := by
  have h1 : 0 < ∫ y in (0 : ℝ)..z, (1 - D.F y)⁻¹ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (tailInv_integrable hω (omega_pos hω) hz.2)
      (fun y hy => inv_pos.2 (tail_pos hω (hy.2.trans hz.2))) hz.1
  exact sub_lt_self _ (mul_pos (tail_pos hω hz.2) h1)

/-! ### The differential equation -/

theorem uniformBid_hasDerivAt {z : ℝ} (hz : z ∈ Set.Ioo 0 ω) :
    HasDerivAt (uniformBid D) (D.f z * ∫ y in (0 : ℝ)..z, (1 - D.F y)⁻¹) z := by
  have hS := tail_pos hω hz.2
  have h1 : HasDerivAt (fun z => ∫ y in (0 : ℝ)..z, (1 - D.F y)⁻¹) (1 - D.F z)⁻¹ z :=
    intervalIntegral.integral_hasDerivAt_right (tailInv_integrable hω (omega_pos hω) hz.2)
      ((tailInv_continuousOn hω).stronglyMeasurableAtFilter isOpen_Iio z hz.2)
      ((tailInv_continuousOn hω).continuousAt (Iio_mem_nhds hz.2))
  have h2 := (D.hasDerivAt_F ((mem_openSupport_iff hω).2 hz)).const_sub 1
  refine ((hasDerivAt_id z).sub (h2.mul h1)).congr_deriv ?_
  rw [mul_inv_cancel₀ hS.ne']
  ring

/-- **Equation (14.9)** (Krishna, p. 208): `β'(z) = (z - β(z)) λ_2(z)` for `0 < z < ω`, and
`β(0) = 0`. -/
theorem equation_14_9 : uniformBid D 0 = 0 ∧ ∀ z ∈ Set.Ioo 0 ω,
    HasDerivAt (uniformBid D) ((z - uniformBid D z) * D.hazardRate z) z := by
  refine ⟨uniformBid_zero, fun z hz => (uniformBid_hasDerivAt hω hz).congr_deriv ?_⟩
  have hS := (tail_pos hω hz.2).ne'
  rw [uniformBid, ValueDist.hazardRate]
  field_simp
  ring

/-- The product `(1 - F_2(z)) ∫₀ᶻ dy / (1 - F_2(y))` tends to `0` as `z → ω`. -/
theorem uniformBid_tendsto :
    Filter.Tendsto (uniformBid D) (nhdsWithin ω (Set.Iio ω)) (nhds ω) := by
  have h0 := omega_pos hω
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- choose `c < ω` with `c > a`
    obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt ha h0)
    have hc0 : 0 < c := (le_max_right _ _).trans_lt hc1
    have hca : a < c := (le_max_left _ _).trans_lt hc1
    set H := ∫ y in (0 : ℝ)..c, (1 - D.F y)⁻¹ with hH
    have h1 : Filter.Tendsto (fun z => c - (1 - D.F z) * H) (nhdsWithin ω (Set.Iio ω))
        (nhds c) := by
      have h2 : Continuous fun z => c - (1 - D.F z) * H :=
        continuous_const.sub ((continuous_const.sub D.F_continuous).mul continuous_const)
      have h3 := (h2.tendsto ω).mono_left (nhdsWithin_le_nhds (s := Set.Iio ω))
      rwa [tail_zero hω le_rfl, zero_mul, sub_zero] at h3
    filter_upwards [h1.eventually (lt_mem_nhds hca), Ioo_mem_nhdsLT hc2] with z hz hz1
    refine hz.trans_le ?_
    have hS := tail_pos hω hz1.2
    have h4 := intervalIntegral.integral_add_adjacent_intervals
      (tailInv_integrable hω h0 hc2) (tailInv_integrable hω hc2 hz1.2)
    have h5 : ∫ y in c..z, (1 - D.F y)⁻¹ ≤ ∫ _y in c..z, (1 - D.F z)⁻¹ :=
      intervalIntegral.integral_mono_on hz1.1.le (tailInv_integrable hω hc2 hz1.2)
        intervalIntegrable_const fun y hy => inv_anti₀ hS (sub_le_sub_left (D.F_mono hy.2) 1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 hS.le
    have h7 : (1 - D.F z) * ((z - c) * (1 - D.F z)⁻¹) = z - c := by field_simp
    rw [uniformBid, ← h4, ← hH]
    nlinarith
  · filter_upwards [Ioo_mem_nhdsLT h0] with z hz
    exact ((uniformBid_le hz.1.le).trans_lt hz.2).trans ha

/-- `β` is continuous on `[0, ω]`, also at `ω`, where the formulas of the text have no meaning. -/
theorem uniformBid_continuousOn : ContinuousOn (uniformBid D) (Set.Icc 0 ω) := by
  intro z hz
  rcases hz.2.eq_or_lt with h | h
  · subst h
    have h1 := uniformBid_tendsto hω
    have h2 : ContinuousWithinAt (uniformBid D) (Set.Iio z) z := by
      unfold ContinuousWithinAt
      rwa [uniformBid_of_ge hω le_rfl]
    refine (continuousWithinAt_insert_self.2 h2).mono fun y hy => ?_
    rcases hy.2.eq_or_lt with h3 | h3
    exacts [Or.inl h3, Or.inr h3]
  · rcases hz.1.eq_or_lt with h0 | h0
    · subst h0
      have h1 : ContinuousWithinAt (fun z => ∫ y in (0 : ℝ)..z, (1 - D.F y)⁻¹)
          (Set.Icc 0 ω) 0 := by
        have h2 := intervalIntegral.continuousOn_primitive_interval' (b₁ := 0) (b₂ := ω / 2)
          (a := 0) (tailInv_integrable hω h (half_lt_self h)) Set.left_mem_uIcc
        rw [Set.uIcc_of_le (half_pos h).le] at h2
        refine (h2 0 ⟨le_rfl, (half_pos h).le⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (half_pos h))] with y hy hy1
        exact ⟨hy.1, le_of_lt hy1⟩
      exact continuousWithinAt_id.sub
        ((continuous_const.sub D.F_continuous).continuousWithinAt.mul h1)
    · exact (uniformBid_hasDerivAt hω ⟨h0, h⟩).continuousAt.continuousWithinAt

/-- Every bid between `0` and `ω` is made by some type. -/
theorem uniformBid_surjOn : Set.SurjOn (uniformBid D) (Set.Icc 0 ω) (Set.Icc 0 ω) := by
  have h := intermediate_value_Icc (omega_pos hω).le (uniformBid_continuousOn hω)
  rwa [uniformBid_zero, uniformBid_of_ge hω le_rfl] at h

/-! ### The integral equation -/

omit hω in
/-- For a bounded measurable function `g` on `[0, z]`, `g f_2` is integrable. -/
theorem integrable_mul_density {g : ℝ → ℝ} (hg : Measurable g) {a b C : ℝ}
    (hC : ∀ y ∈ Set.uIoc a b, |g y| ≤ C) :
    IntervalIntegrable (fun y => g y * D.f y) volume a b := by
  rw [intervalIntegrable_iff]
  refine (Integrable.bdd_mul D.f_int.integrableOn hg.aestronglyMeasurable.restrict (c := C) ?_)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  rw [Real.norm_eq_abs]
  exact hC y hy

theorem integrable_uniformBid {z : ℝ} (hz : z ∈ Set.Icc 0 ω) :
    IntervalIntegrable (fun y => uniformBid D y * D.f y) volume 0 z ∧
      IntervalIntegrable (fun y => y * D.f y) volume 0 z := by
  constructor
  · refine integrable_mul_density (uniformBid_measurable hω) (C := ω) fun y hy => ?_
    rw [Set.uIoc_of_le hz.1] at hy
    have h1 := uniformBid_mem hω ⟨hy.1.le, hy.2.trans hz.2⟩
    exact abs_le.2 ⟨by linarith [h1.1.1, omega_pos hω], h1.1.2⟩
  · refine integrable_mul_density measurable_id (C := ω) fun y hy => ?_
    rw [Set.uIoc_of_le hz.1] at hy
    exact abs_le.2 ⟨by linarith [hy.1, omega_pos hω, id_def y], hy.2.trans hz.2⟩

/-- **p. 208** (Krishna): the integral equation
`∫₀ᶻ y f_2(y) dy = ∫₀ᶻ 2 β(y) f_2(y) dy + (1 - F_2(z)) β(z)` for all `z ∈ [0, ω]`. -/
theorem uniformBid_equation {z : ℝ} (hz : z ∈ Set.Icc 0 ω) :
    ∫ y in (0 : ℝ)..z, y * D.f y =
      (∫ y in (0 : ℝ)..z, 2 * uniformBid D y * D.f y) + (1 - D.F z) * uniformBid D z := by
  obtain ⟨h1, h2⟩ := integrable_uniformBid hω hz
  have h3 : IntervalIntegrable (fun y => 2 * uniformBid D y * D.f y) volume 0 z := by
    simpa only [mul_assoc] using h1.const_mul 2
  have h4 : ∫ y in (0 : ℝ)..z, (y * D.f y - 2 * uniformBid D y * D.f y) =
      (1 - D.F z) * uniformBid D z - (1 - D.F 0) * uniformBid D 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1
      ((continuous_const.sub D.F_continuous).continuousOn.mul
        ((uniformBid_continuousOn hω).mono (Set.Icc_subset_Icc_right hz.2))) (fun y hy => ?_)
      (h2.sub h3)
    have hy' : y ∈ Set.Ioo 0 ω := ⟨hy.1, hy.2.trans_le hz.2⟩
    have hS := (tail_pos hω hy'.2).ne'
    refine (((D.hasDerivAt_F ((mem_openSupport_iff hω).2 hy')).const_sub 1).mul
      ((equation_14_9 hω).2 y hy')).congr_deriv ?_
    rw [ValueDist.hazardRate]
    field_simp
    ring
  rw [intervalIntegral.integral_sub h2 h3, uniformBid_zero, mul_zero, sub_zero] at h4
  linarith

/-- The function `β` is the only solution of the differential equation (14.9) with `β(0) = 0`. -/
theorem equation_14_9_unique {γ : ℝ → ℝ} (h0 : γ 0 = 0) (hc : ContinuousWithinAt γ (Set.Ici 0) 0)
    (hd : ∀ z ∈ Set.Ioo 0 ω, HasDerivAt γ ((z - γ z) * D.hazardRate z) z) {z : ℝ}
    (hz : z ∈ Set.Ico 0 ω) : γ z = uniformBid D z := by
  have hS := (tail_pos hω hz.2).ne'
  have h1 : ∀ y ∈ Set.Icc 0 z, y ∈ Set.Icc 0 ω := fun y hy => ⟨hy.1, hy.2.trans hz.2.le⟩
  have hcγ : ContinuousOn γ (Set.Icc 0 z) := fun y hy => by
    rcases hy.1.eq_or_lt with h | h
    · subst h
      exact hc.mono fun y hy => hy.1
    · exact (hd y ⟨h, hy.2.trans_lt hz.2⟩).continuousAt.continuousWithinAt
  have h2 : ∫ _y in (0 : ℝ)..z, (0 : ℝ) = (γ z - uniformBid D z) * (1 - D.F z)⁻¹ -
      (γ 0 - uniformBid D 0) * (1 - D.F 0)⁻¹ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun y => (γ y - uniformBid D y) * (1 - D.F y)⁻¹) hz.1
      ((hcγ.sub ((uniformBid_continuousOn hω).mono h1)).mul
        ((tailInv_continuousOn hω).mono fun y hy => hy.2.trans_lt hz.2)) (fun y hy => ?_)
      intervalIntegrable_const
    have hy' : y ∈ Set.Ioo 0 ω := ⟨hy.1, hy.2.trans hz.2⟩
    have hSy := (tail_pos hω hy'.2).ne'
    refine (((hd y hy').sub ((equation_14_9 hω).2 y hy')).mul
      (((D.hasDerivAt_F ((mem_openSupport_iff hω).2 hy')).const_sub 1).fun_inv hSy)).congr_deriv ?_
    rw [ValueDist.hazardRate]
    simp only [Pi.sub_apply]
    field_simp
    ring
  rw [h0, uniformBid_zero, intervalIntegral.integral_zero, sub_zero, zero_mul, sub_zero] at h2
  have := (mul_eq_zero.1 h2.symm).resolve_right (inv_ne_zero hS)
  linarith

/-- The function `β` is the only solution of the integral equation on p. 208 on `[0, ω)`. The
solution is not assumed to be differentiable, continuous or monotone. At `z = ω` the equation does
not determine `β(ω)`, since `F_2(ω) = 1`. -/
theorem equation_integral_unique {γ : ℝ → ℝ}
    (hi : ∀ z ∈ Set.Ico 0 ω, IntervalIntegrable (fun y => γ y * D.f y) volume 0 z)
    (he : ∀ z ∈ Set.Ico 0 ω, ∫ y in (0 : ℝ)..z, y * D.f y =
      (∫ y in (0 : ℝ)..z, 2 * γ y * D.f y) + (1 - D.F z) * γ z) {z : ℝ}
    (hz : z ∈ Set.Ico 0 ω) : γ z = uniformBid D z := by
  set I : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z, 2 * (γ y - uniformBid D y) * D.f y with hI
  have hg : ∀ x ∈ Set.Ico 0 ω, IntervalIntegrable
      (fun y => 2 * (γ y - uniformBid D y) * D.f y) volume 0 x := fun x hx => by
    refine (((hi x hx).sub (integrable_uniformBid hω ⟨hx.1, hx.2.le⟩).1).const_mul 2).congr
      fun y _ => ?_
    ring
  -- the difference in terms of `I`
  have h1 : ∀ x ∈ Set.Ico 0 ω, (1 - D.F x) * (γ x - uniformBid D x) = -I x := fun x hx => by
    have h2 := he x hx
    have h3 := uniformBid_equation hω ⟨hx.1, hx.2.le⟩
    have h4 : I x = (∫ y in (0 : ℝ)..x, 2 * γ y * D.f y) -
        ∫ y in (0 : ℝ)..x, 2 * uniformBid D y * D.f y := by
      rw [hI, ← intervalIntegral.integral_sub]
      · exact intervalIntegral.integral_congr fun y _ => by ring
      · simpa only [mul_assoc] using (hi x hx).const_mul 2
      · simpa only [mul_assoc] using
          (integrable_uniformBid hω ⟨hx.1, hx.2.le⟩).1.const_mul 2
    rw [h4]
    linarith
  have h1' : ∀ x ∈ Set.Ico 0 ω, γ x - uniformBid D x = -I x * (1 - D.F x)⁻¹ := fun x hx => by
    rw [← h1 x hx]
    field_simp [(tail_pos hω hx.2).ne']
  have hIc : ∀ x ∈ Set.Ico 0 ω, ContinuousOn I (Set.Icc 0 x) := fun x hx => by
    have h2 := intervalIntegral.continuousOn_primitive_interval' (a := 0) (hg x hx)
      Set.left_mem_uIcc
    rwa [Set.uIcc_of_le hx.1] at h2
  have h2 : ∫ _y in (0 : ℝ)..z, (0 : ℝ) =
      I z * ((1 - D.F z)⁻¹) ^ 2 - I 0 * ((1 - D.F 0)⁻¹) ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun y => I y * ((1 - D.F y)⁻¹) ^ 2) hz.1
      ((hIc z hz).mul (((tailInv_continuousOn hω).mono fun y hy => hy.2.trans_lt hz.2).pow 2))
      (fun y hy => ?_) intervalIntegrable_const
    have hy' : y ∈ Set.Ioo 0 ω := ⟨hy.1, hy.2.trans hz.2⟩
    have hSy := (tail_pos hω hy'.2).ne'
    have hcont : ContinuousOn (fun y => 2 * (γ y - uniformBid D y) * D.f y) (Set.Ioo 0 z) := by
      have h3 : ContinuousOn (fun y => 2 * (-I y * (1 - D.F y)⁻¹) * D.f y) (Set.Ioo 0 z) :=
        (continuousOn_const.mul (((hIc z hz).mono Set.Ioo_subset_Icc_self).neg.mul
          ((tailInv_continuousOn hω).mono fun y hy => hy.2.trans hz.2))).mul
            (D.f_continuousOn.mono fun y hy =>
              (mem_openSupport_iff hω).2 ⟨hy.1, hy.2.trans hz.2⟩)
      refine h3.congr fun y hy => ?_
      simp only [h1' y ⟨hy.1.le, hy.2.trans hz.2⟩]
    have h4 : HasDerivAt I (2 * (γ y - uniformBid D y) * D.f y) y :=
      intervalIntegral.integral_hasDerivAt_right (hg y ⟨hy.1.le, hy'.2⟩)
        (hcont.stronglyMeasurableAtFilter isOpen_Ioo y hy)
        (hcont.continuousAt (Ioo_mem_nhds hy.1 hy.2))
    refine (h4.mul ((((D.hasDerivAt_F ((mem_openSupport_iff hω).2 hy')).const_sub 1).fun_inv
      hSy).pow 2)).congr_deriv ?_
    rw [h1' y ⟨hy.1.le, hy'.2⟩]
    simp only [Pi.pow_apply]
    push_cast
    rw [pow_one]
    generalize 1 - D.F y = S at hSy ⊢
    field_simp
    ring
  have h3 : I 0 = 0 := intervalIntegral.integral_same
  rw [h3, intervalIntegral.integral_zero, zero_mul, sub_zero] at h2
  have h4 := (mul_eq_zero.1 h2.symm).resolve_right
    (pow_ne_zero 2 (inv_ne_zero (tail_pos hω hz.2).ne'))
  have h5 := h1' z hz
  rw [h4, neg_zero, zero_mul] at h5
  linarith

/-! ### The solution (14.10) -/

/-- **p. 209** (Krishna): the integrating factor `L(y|z) = exp(-∫_y^z λ_2(t) dt)` is equal to
`(1 - F_2(z)) / (1 - F_2(y))`. For fixed `z` it is a distribution function on `[0, z]` with the
density `λ_2(y) L(y|z)` and an atom `L(0|z)` at `0`. -/
theorem claim_14_integrating_factor {z : ℝ} (hz : z ∈ Set.Ico 0 ω) :
    (∀ y ∈ Set.Icc 0 z, Real.exp (-∫ t in y..z, D.hazardRate t) =
        (1 - D.F z) * (1 - D.F y)⁻¹) ∧
      ∀ y ∈ Set.Ioo 0 z, HasDerivAt (fun y => (1 - D.F z) * (1 - D.F y)⁻¹)
        (D.hazardRate y * ((1 - D.F z) * (1 - D.F y)⁻¹)) y := by
  constructor
  · intro y hy
    have hyω := hy.2.trans_lt hz.2
    have h1 := D.integral_hazardRate hy.1 (by rw [hω]; exact_mod_cast hyω)
    have h2 := D.integral_hazardRate hz.1 (by rw [hω]; exact_mod_cast hz.2)
    have h3 := intervalIntegral.integral_interval_sub_left h2.1 h1.1
    rw [← h3, h1.2, h2.2, show -(-Real.log (1 - D.F z) - -Real.log (1 - D.F y)) =
      Real.log (1 - D.F z) - Real.log (1 - D.F y) by ring, Real.exp_sub,
      Real.exp_log (tail_pos hω hz.2), Real.exp_log (tail_pos hω hyω), div_eq_mul_inv]
  · intro y hy
    have hy' : y ∈ Set.Ioo 0 ω := ⟨hy.1, hy.2.trans hz.2⟩
    have hSy := (tail_pos hω hy'.2).ne'
    refine ((((D.hasDerivAt_F ((mem_openSupport_iff hω).2 hy')).const_sub 1).fun_inv
      hSy).const_mul (1 - D.F z)).congr_deriv ?_
    rw [ValueDist.hazardRate]
    field_simp

/-- **Equation (14.10)** (Krishna, p. 208), corrected: for `0 ≤ z < ω` the solution of (14.9) is
`β(z) = ∫₀ᶻ y λ_2(y) L(y|z) dy`, that is `∫₀ᶻ y dL(y|z)`. The formula as printed,
`∫₀ᶻ y λ_2(y) dL(y|z)`, counts the hazard rate twice, see `equation_14_10_printed_false`. -/
theorem equation_14_10 {z : ℝ} (hz : z ∈ Set.Ico 0 ω) :
    uniformBid D z = ∫ y in (0 : ℝ)..z,
      y * (D.hazardRate y * Real.exp (-∫ t in y..z, D.hazardRate t)) := by
  obtain ⟨h1, h2⟩ := claim_14_integrating_factor hω hz
  have hsub : ∀ y ∈ Set.uIoc 0 z, y ∈ Set.Icc 0 z := fun y hy => by
    rw [Set.uIoc_of_le hz.1] at hy
    exact ⟨hy.1.le, hy.2⟩
  have hSc : ContinuousOn (fun y => (1 - D.F y)⁻¹) (Set.Icc 0 z) :=
    (tailInv_continuousOn hω).mono fun y hy => hy.2.trans_lt hz.2
  have h3 : ∫ y in (0 : ℝ)..z, y * (D.hazardRate y * Real.exp (-∫ t in y..z, D.hazardRate t)) =
      ∫ y in (0 : ℝ)..z, y * (D.hazardRate y * ((1 - D.F z) * (1 - D.F y)⁻¹)) :=
    intervalIntegral.integral_congr fun y hy => by
      rw [Set.uIcc_of_le hz.1] at hy
      simp only [h1 y hy]
  have hl := (D.integral_hazardRate hz.1 (by rw [hω]; exact_mod_cast hz.2)).1
  have hLc : ContinuousOn (fun y => (1 - D.F z) * (1 - D.F y)⁻¹) (Set.Icc 0 z) :=
    continuousOn_const.mul hSc
  have hint : IntervalIntegrable (fun y => y * (D.hazardRate y *
      ((1 - D.F z) * (1 - D.F y)⁻¹))) volume 0 z := by
    refine (hl.mul_continuousOn (g := fun y => y * ((1 - D.F z) * (1 - D.F y)⁻¹)) ?_).congr
      fun y _ => ?_
    · rw [Set.uIcc_of_le hz.1]
      exact continuousOn_id.mul hLc
    · ring
  have hint2 : IntervalIntegrable (fun y => (1 - D.F z) * (1 - D.F y)⁻¹) volume 0 z :=
    (tailInv_integrable hω (omega_pos hω) hz.2).const_mul _
  have h4 : ∫ y in (0 : ℝ)..z, ((1 - D.F z) * (1 - D.F y)⁻¹ +
      y * (D.hazardRate y * ((1 - D.F z) * (1 - D.F y)⁻¹))) =
        z * ((1 - D.F z) * (1 - D.F z)⁻¹) - 0 * ((1 - D.F z) * (1 - D.F 0)⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun y => y * ((1 - D.F z) * (1 - D.F y)⁻¹)) hz.1 (continuousOn_id.mul hLc)
      (fun y hy => ?_) (hint2.add hint)
    exact ((hasDerivAt_id y).mul (h2 y hy)).congr_deriv (by simp only [id]; ring)
  rw [intervalIntegral.integral_add hint2 hint, mul_inv_cancel₀ (tail_pos hω hz.2).ne',
    intervalIntegral.integral_const_mul] at h4
  rw [h3, uniformBid]
  linarith

end Krishna.MultiunitRevenue
