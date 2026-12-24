/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.HazardRates
import KrishnaMultiunitPrivate.TwoBidderUniform

/-!
# Three units and two bidders with values for two units

Krishna, *Auction Theory*, §14.2 (pp. 206-207): the environment.

* `threeValue`: a value vector `(x_1, x_2)` as the vector `(x_1, x_2, 0)` of marginal values for the
  three units.
* `IsSecondUnitLaw μ D`: `μ` is a distribution of `(X_1, X_2)` on `{x ∈ [0, ω]² : x_1 ≥ x_2}` under
  which `X_2` has the distribution `F_2` given by `D`. Only this marginal distribution matters. The
  assumption that `D` is a `ValueDist` means that `F_2` has a density that is positive and
  continuous on `(0, ω)`.
* `lowMean D z`: `∫₀ᶻ y f_2(y) dy`, the right side of (14.6), which is
  `Prob[X_2 < z] E[X_2 | X_2 < z]` (`lowMean_eq`).
* `secondUnit_integral`: expectations of functions of `X_2`.
* `lowMean_optimal`: `F_2(z) x - ∫₀ᶻ y f_2(y) dy` is maximal at `z = x`.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-- **p. 206** (Krishna): a bidder with the value vector `(x_1, x_2)` has the marginal values
`(x_1, x_2, 0)` for the three units. -/
def threeValue {ω : ℝ} (t : valueSet ω 2) : BidVec 3 :=
  ⟨![t.1 0, t.1 1, 0], by
    have h0 := t.2.2 0
    have h1 := t.2.2 1
    have h2 : t.1 1 ≤ t.1 0 := t.2.1 (by decide)
    exact ⟨Fin.antitone_iff_succ_le.2 (Fin.forall_fin_two.2 ⟨h2, h1.1⟩),
      Fin.forall_fin_succ.2 ⟨h0.1, Fin.forall_fin_two.2 ⟨h1.1, le_rfl⟩⟩⟩⟩

variable {ω : ℝ}

/-- This is the limited demand model of §13.1 with `K = 3` and `L = 2`. -/
theorem threeValue_eq (t : valueSet ω 2) : (threeValue t).1 = padUnits 3 t.1 := by
  funext k
  fin_cases k <;> simp [threeValue, padUnits]

theorem measurable_firstValue : Measurable fun t : valueSet ω 2 => t.1 0 :=
  (measurable_pi_apply 0).comp measurable_subtype_coe

theorem measurable_secondValue : Measurable fun t : valueSet ω 2 => t.1 1 :=
  (measurable_pi_apply 1).comp measurable_subtype_coe

theorem measurable_threeValue : Measurable (threeValue (ω := ω)) := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  exacts [measurable_firstValue, measurable_secondValue, measurable_const]

/-- **pp. 206-207** (Krishna): `μ` is the distribution of a value vector `(X_1, X_2)`, and the value
`X_2` of the second unit has the distribution `F_2` given by `D`, on `[0, ω]`. (The book takes
`ω = 1`.) -/
structure IsSecondUnitLaw (μ : Measure (valueSet ω 2)) (D : ValueDist) : Prop where
  prob : IsProbabilityMeasure μ
  top : D.ω = (ω : EReal)
  cdf : ∀ y, μ.real {t | t.1 1 ≤ y} = D.F y

variable {μ : Measure (valueSet ω 2)} {D : ValueDist}

theorem IsSecondUnitLaw.map_eq (h : IsSecondUnitLaw μ D) :
    μ.map (fun t : valueSet ω 2 => t.1 1) = D.law := by
  have := h.prob
  have := D.isProbabilityMeasure_law
  have hm : IsProbabilityMeasure (μ.map fun t : valueSet ω 2 => t.1 1) :=
    (Measure.isProbabilityMeasure_map_iff measurable_secondValue.aemeasurable).2 h.prob
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [Measure.map_apply measurable_secondValue measurableSet_Iic, D.law_Iic, ← h.cdf,
    ofReal_measureReal]
  rfl

/-- Almost surely `0 < X_2 < ω`, and `X_2` has no atoms. -/
theorem IsSecondUnitLaw.ae_mem (h : IsSecondUnitLaw μ D) (y : ℝ) :
    ∀ᵐ t ∂μ, (0 < t.1 1 ∧ t.1 1 < ω) ∧ t.1 1 ≠ y := by
  have h1 : ∀ᵐ z ∂(μ.map fun t : valueSet ω 2 => t.1 1), (0 < z ∧ z < ω) ∧ z ≠ y := by
    rw [h.map_eq]
    have := D.noAtoms_law
    filter_upwards [D.ae_mem_openSupport, D.law_absolutelyContinuous.ae_le
      (Measure.ae_ne volume y)] with z hz hz1
    rw [h.top, openSupport_coe] at hz
    exact ⟨hz, hz1⟩
  exact ae_of_ae_map measurable_secondValue.aemeasurable h1

theorem IsSecondUnitLaw.pos (h : IsSecondUnitLaw μ D) : 0 < ω := by
  have h1 := D.ω_pos
  rw [h.top] at h1
  exact_mod_cast h1

/-- A function on `[0, ω]` that is monotone is measurable for the distribution of `X_2`. -/
theorem aestronglyMeasurable_of_monotoneOn (hω : D.ω = (ω : EReal)) {g : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Icc 0 ω)) : AEStronglyMeasurable g D.law := by
  have h1 : D.law.restrict (Set.Icc 0 ω) = D.law := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [D.ae_mem_openSupport] with y hy
    rw [hω, openSupport_coe] at hy
    exact ⟨hy.1.le, hy.2.le⟩
  rw [← h1]
  exact (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hg).aestronglyMeasurable

/-- The expectation of a function that is `h(X_2)` for `X_2 < z` and the constant `c` otherwise. -/
theorem secondUnit_integral (h : IsSecondUnitLaw μ D) {z : ℝ} (hz : z ∈ Set.Icc 0 ω) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g D.law) {C : ℝ} (hC : ∀ y ∈ Set.Icc 0 ω, |g y| ≤ C) (c : ℝ) :
    ∫ t, (if t.1 1 < z then g (t.1 1) else c) ∂μ =
      (∫ y in (0 : ℝ)..z, g y * D.f y) + (1 - D.F z) * c := by
  have := D.isProbabilityMeasure_law
  have hgi : Integrable g D.law := Integrable.of_bound hg C (by
    filter_upwards [D.ae_mem_openSupport] with y hy
    rw [h.top, openSupport_coe] at hy
    exact hC y ⟨hy.1.le, hy.2.le⟩)
  have h1 : (fun y => if y < z then g y else c) = fun y =>
      (Set.Iio z).indicator g y + (Set.Ici z).indicator (fun _ => c) y := by
    funext y
    by_cases hy : y < z
    · simp [hy, not_le.2 hy]
    · simp [hy, not_lt.1 hy]
  have hi1 := hgi.indicator (measurableSet_Iio (a := z))
  have hi2 := (integrable_const (μ := D.law) c).indicator (measurableSet_Ici (a := z))
  have h2 : ∫ t, (if t.1 1 < z then g (t.1 1) else c) ∂μ =
      ∫ y, (if y < z then g y else c) ∂D.law := by
    rw [← h.map_eq, integral_map measurable_secondValue.aemeasurable]
    rw [h.map_eq, h1]
    exact (hi1.add hi2).aestronglyMeasurable
  rw [h2, h1, integral_add hi1 hi2, integral_indicator measurableSet_Iio,
    D.setIntegral_law_Iio g hz.1, integral_indicator_const _ measurableSet_Ici, D.law_real_Ici,
    smul_eq_mul]

/-- The probability that the rival has a lower value for the second unit. -/
theorem secondUnit_prob (h : IsSecondUnitLaw μ D) {z : ℝ} (hz : z ∈ Set.Icc 0 ω) :
    ∫ t, (if t.1 1 < z then (1 : ℝ) else 0) ∂μ = D.F z := by
  rw [secondUnit_integral h hz (g := fun _ => 1) aestronglyMeasurable_const (C := 1)
    (fun _ _ => by simp) 0]
  simp only [one_mul, mul_zero, add_zero]
  exact (D.F_eq_integral z).symm

/-! ### The expected value of low values -/

/-- `∫₀ᶻ y f_2(y) dy`. -/
noncomputable def lowMean (D : ValueDist) (z : ℝ) : ℝ := ∫ y in (0 : ℝ)..z, y * D.f y

/-- **Equation (14.6)** (Krishna, p. 207), second equality:
`Prob[X_2 < z] E[X_2 | X_2 < z] = ∫₀ᶻ y f_2(y) dy`. -/
theorem lowMean_eq (D : ValueDist) {z : ℝ} (hz : 0 < z) :
    lowMean D z = D.law.real (Set.Iio z) *
      ∫ y, y ∂(ProbabilityTheory.cond D.law (Set.Iio z)) := by
  rw [D.law_real_Iio, ← D.condMeanBelow_eq_cond hz.le, D.F_mul_condMeanBelow hz, lowMean]

theorem lowMean_nonneg (D : ValueDist) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ lowMean D z :=
  intervalIntegral.integral_nonneg hz fun y hy => mul_nonneg hy.1 (D.f_nonneg y)

/-- `∫₀ᶻ y f_2(y) dy ≤ z F_2(z)`. -/
theorem lowMean_le (D : ValueDist) {z : ℝ} (hz : 0 ≤ z) : lowMean D z ≤ z * D.F z := by
  rw [lowMean, D.integral_id_mul_f hz]
  exact sub_le_self _ (intervalIntegral.integral_nonneg hz fun y _ => D.F_nonneg y)

/-- `∫_z^w y f_2(y) dy ≥ z (F_2(w) - F_2(z))`. -/
theorem lowMean_sub_ge (D : ValueDist) {z w : ℝ} (hzw : z ≤ w) :
    z * (D.F w - D.F z) ≤ lowMean D w - lowMean D z := by
  rw [lowMean, lowMean, intervalIntegral.integral_interval_sub_left
    (D.intervalIntegrable_id_mul_f _ _) (D.intervalIntegrable_id_mul_f _ _), D.F_sub_F,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hzw (D.f_int.intervalIntegrable.const_mul z)
    (D.intervalIntegrable_id_mul_f _ _) fun y hy => mul_le_mul_of_nonneg_right hy.1 (D.f_nonneg y)

/-- `∫_z^w y f_2(y) dy ≤ w (F_2(w) - F_2(z))`. -/
theorem lowMean_sub_le (D : ValueDist) {z w : ℝ} (hzw : z ≤ w) :
    lowMean D w - lowMean D z ≤ w * (D.F w - D.F z) := by
  rw [lowMean, lowMean, intervalIntegral.integral_interval_sub_left
    (D.intervalIntegrable_id_mul_f _ _) (D.intervalIntegrable_id_mul_f _ _), D.F_sub_F,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hzw (D.intervalIntegrable_id_mul_f _ _)
    (D.f_int.intervalIntegrable.const_mul w) fun y hy =>
      mul_le_mul_of_nonneg_right hy.2 (D.f_nonneg y)

/-- The payoff `F_2(z) x - ∫₀ᶻ y f_2(y) dy` from acting like a bidder with the value `z` for the
second unit is highest at the true value `z = x`. -/
theorem lowMean_optimal (D : ValueDist) (x z : ℝ) :
    D.F z * x - lowMean D z ≤ D.F x * x - lowMean D x := by
  rcases le_total z x with h | h
  · have := lowMean_sub_le D h
    linarith
  · have := lowMean_sub_ge D h
    linarith

/-! ### An instance -/

/-- `x (2 - x)`, the distribution function of the lower of two uniform draws, as a `ValueDist`. -/
noncomputable def lowerUniform : ValueDist :=
  ValueDist.ofCDF ((1 : ℝ) : EReal) (by exact_mod_cast one_pos) (fun x => 2 * x - x ^ 2)
    (fun x => 2 * (1 - x))
    (fun x _ => (((hasDerivAt_id x).const_mul 2).sub (hasDerivAt_pow 2 x)).congr_deriv
      (by push_cast; ring))
    (fun x hx => by
      rw [openSupport_coe] at hx
      linarith [hx.2])
    (by fun_prop)
    (by
      have h : Continuous fun x : ℝ => 2 * x - x ^ 2 := by fun_prop
      have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h1)
    (by
      have h : Continuous fun x : ℝ => 2 * x - x ^ 2 := by fun_prop
      have h1 := (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      rw [upperEnd_coe]
      norm_num at h1
      exact h1)

theorem lowerUniform_top : lowerUniform.ω = ((1 : ℝ) : EReal) := rfl

/-- The density of the lower of two uniform draws is `f_2(y) = 2 (1 - y)`. -/
theorem lowerUniform_f {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) : lowerUniform.f y = 2 * (1 - y) :=
  ValueDist.ofCDF_f _ _ _ _ _ (by rwa [openSupport_coe])

/-- The distribution function of the lower of two uniform draws is `F_2(y) = 2 y - y²`. -/
theorem lowerUniform_F {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : lowerUniform.F y = 2 * y - y ^ 2 := by
  rcases hy.1.eq_or_lt with h | h
  · rw [← h, ValueDist.F_zero]
    norm_num
  rcases hy.2.eq_or_lt with h1 | h1
  · rw [h1, ValueDist.F_eq_one _ (le_of_eq lowerUniform_top)]
    norm_num
  · exact ValueDist.ofCDF_F _ _ _ _ _ (by rw [openSupport_coe]; exact ⟨h, h1⟩)

/-- **Example 14.1** (Krishna, p. 207): if `(X_1, X_2)` are the order statistics of two independent
uniform draws, `X_2` has the distribution function `2 y - y²`. So the model of §14.2 is not
empty. -/
theorem lowerUniform_isSecondUnitLaw : IsSecondUnitLaw (uniformValues 2) lowerUniform := by
  have hp := (uniformValues_isValueLaw 2).2
  refine ⟨hp, lowerUniform_top, fun y => ?_⟩
  rcases lt_or_ge y 0 with h | h
  · rw [ValueDist.F_eq_zero _ h.le]
    have : {t : valueSet 1 2 | t.1 1 ≤ y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => absurd ((t.2.2 1).1.trans ht) (not_le.2 h)
    rw [this, measureReal_empty]
  rcases le_or_gt y 1 with h1 | h1
  · rw [lowerUniform_F ⟨h, h1⟩, uniformValues_cdf 1 ⟨h, h1⟩]
    have : (((1 : Fin 2) : ℕ) + 1) = 2 := rfl
    rw [this, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    ring
  · rw [ValueDist.F_eq_one _ (by rw [lowerUniform_top]; exact_mod_cast h1.le)]
    have : {t : valueSet 1 2 | t.1 1 ≤ y} = Set.univ :=
      Set.eq_univ_of_forall fun t => (t.2.2 1).2.trans h1.le
    rw [this, probReal_univ]

end Krishna.MultiunitRevenue
