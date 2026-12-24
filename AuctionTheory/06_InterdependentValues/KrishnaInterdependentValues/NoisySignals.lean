/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.AffiliationExamples
import KrishnaInterdependentValues.RegretAndUniqueness
import KrishnaInterdependentValues.TwoBidders

/-!
# Examples 6.2 and 6.3: signals with a common noise term

Krishna, *Auction Theory*, pp. 96-97 and 99-100. `S₁`, `S₂`, `T` are independent and uniform on
`[0, 1]`; the two bidders receive the signals `X₁ = S₁ + T` and `X₂ = S₂ + T`, and the object has
the common value `V = (X₁ + X₂) / 2`.

* `example_6_2_law`: the joint density of `(X₁, X₂)` is `sharedNoiseDensity`.
* `noiseModel`: the example as an instance of the symmetric model; the signals are not independent.
* `example_6_2`: `g(x | x) / G(x | x) = 2 / x`, `L(y | x) = y² / x²`, and `β^I(x) = 2 x / 3`.
* `example_6_3`: `β^II(x) = x`, and the expected revenues are `5/6` and `7/9`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem isProbabilityMeasure_unitLaw : IsProbabilityMeasure unitLaw :=
  ⟨by simp [unitLaw]⟩

/-- The law of `((S₁, S₂), T)`: three independent draws from the uniform distribution. -/
noncomputable def noiseLaw : Measure ((ℝ × ℝ) × ℝ) := (unitLaw.prod unitLaw).prod unitLaw

theorem isProbabilityMeasure_noiseLaw : IsProbabilityMeasure noiseLaw := by
  have := isProbabilityMeasure_unitLaw
  unfold noiseLaw; infer_instance

/-- The signals `(S₁ + T, S₂ + T)`. -/
def noisySignals (s : (ℝ × ℝ) × ℝ) : ℝ × ℝ := (s.1.1 + s.2, s.1.2 + s.2)

theorem measurable_noisySignals : Measurable noisySignals := by unfold noisySignals; fun_prop

theorem measurable_sharedNoiseDensity : Measurable sharedNoiseDensity := by
  unfold sharedNoiseDensity; fun_prop

theorem sharedNoiseDensity_nonneg (p : ℝ × ℝ) : 0 ≤ sharedNoiseDensity p := le_max_right _ _

theorem ofReal_sharedNoiseDensity (p : ℝ × ℝ) : ENNReal.ofReal (sharedNoiseDensity p) =
    ∫⁻ t, (Set.Icc (0 : ℝ) 1).indicator (fun t => (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
      (fun _ => (1 : ENNReal)) (p.1 - t, p.2 - t)) t := by
  have h1 : (fun t => (Set.Icc (0 : ℝ) 1).indicator (fun t => (Set.Icc (0 : ℝ) 1 ×ˢ
      Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ENNReal)) (p.1 - t, p.2 - t)) t) =
      (Set.Icc (max 0 (max (p.1 - 1) (p.2 - 1))) (min 1 (min p.1 p.2))).indicator 1 := by
    funext t
    have h2 : t ∈ Set.Icc (max 0 (max (p.1 - 1) (p.2 - 1))) (min 1 (min p.1 p.2)) ↔
        t ∈ Set.Icc (0 : ℝ) 1 ∧ (p.1 - t, p.2 - t) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      simp only [Set.mem_Icc, Set.mem_prod, max_le_iff, le_min_iff]
      constructor
      · rintro ⟨⟨a, b, c⟩, d, e, f⟩
        exact ⟨⟨a, d⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro ⟨⟨a, d⟩, ⟨e, b⟩, f, c⟩
        exact ⟨⟨a, by linarith, by linarith⟩, d, by linarith, by linarith⟩
    by_cases ha : t ∈ Set.Icc (0 : ℝ) 1
    · by_cases hb : (p.1 - t, p.2 - t) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem hb, Set.indicator_of_mem (h2.2 ⟨ha, hb⟩)]
        rfl
      · rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hb,
          Set.indicator_of_notMem fun h => hb (h2.1 h).2]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem fun h => ha (h2.1 h).1]
  rw [h1, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, sharedNoiseDensity]
  rcases le_total 0 (min 1 (min p.1 p.2) - max 0 (max (p.1 - 1) (p.2 - 1))) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]

/-- **The joint density of the signals in Example 6.2** (Krishna, p. 96 and Figure 6.2, p. 97): if
`S₁`, `S₂`, `T` are independent and uniform on `[0, 1]`, then `(S₁ + T, S₂ + T)` has the density
`sharedNoiseDensity`. -/
theorem example_6_2_law : noiseLaw.map noisySignals =
    volume.withDensity fun p => ENNReal.ofReal (sharedNoiseDensity p) := by
  have hU : unitLaw.prod unitLaw =
      (volume : Measure (ℝ × ℝ)).restrict (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    rw [unitLaw, Measure.prod_restrict, Measure.volume_eq_prod]
  have hsq : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have := isProbabilityMeasure_unitLaw
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  rw [lintegral_map hG measurable_noisySignals, noiseLaw,
    lintegral_prod_symm' (fun a => G (noisySignals a)) (hG.comp measurable_noisySignals),
    lintegral_withDensity_eq_lintegral_mul _ measurable_sharedNoiseDensity.ennreal_ofReal hG]
  have hK : Measurable fun q : (ℝ × ℝ) × ℝ => (Set.Icc (0 : ℝ) 1).indicator
      (fun t => (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
        (fun _ => (1 : ENNReal)) (q.1.1 - t, q.1.2 - t)) q.2 := by
    have h1 : Measurable fun q : (ℝ × ℝ) × ℝ => (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
        (fun _ => (1 : ENNReal)) (q.1.1 - q.2, q.1.2 - q.2) :=
      (measurable_const.indicator hsq).comp
        (((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
          ((measurable_snd.comp measurable_fst).sub measurable_snd))
    exact h1.indicator (measurable_snd measurableSet_Icc)
  have e1 : ∀ p : ℝ × ℝ, ((fun p => ENNReal.ofReal (sharedNoiseDensity p)) * G) p =
      ∫⁻ t, (Set.Icc (0 : ℝ) 1).indicator (fun t => (Set.Icc (0 : ℝ) 1 ×ˢ
        Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ENNReal)) (p.1 - t, p.2 - t)) t * G p := by
    intro p
    rw [Pi.mul_apply, ofReal_sharedNoiseDensity]
    exact (lintegral_mul_const _ (hK.comp (measurable_prodMk_left (x := p)))).symm
  simp only [e1]
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ := (volume : Measure (ℝ × ℝ)))
    (ν := (volume : Measure ℝ)) (f := fun p t => (Set.Icc (0 : ℝ) 1).indicator
      (fun t => (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
        (fun _ => (1 : ENNReal)) (p.1 - t, p.2 - t)) t * G p) (hK.mul (hG.comp
          measurable_fst)).aemeasurable).symm
  have hinv : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  have e2 : ∀ t : ℝ, ∫⁻ p : ℝ × ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun t => (Set.Icc (0 : ℝ) 1 ×ˢ
      Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ENNReal)) (p.1 - t, p.2 - t)) t * G p =
      (Set.Icc (0 : ℝ) 1).indicator (fun t => ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        G (p.1 + t, p.2 + t)) t := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem ht]
      rw [← lintegral_add_right_eq_self _ ((t, t) : ℝ × ℝ), ← lintegral_indicator hsq]
      refine lintegral_congr fun p => ?_
      simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right]
      by_cases hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show (p.1, p.2) ∈ _ from hp), one_mul]
        rfl
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show (p.1, p.2) ∉ _ from hp),
          zero_mul]
    · simp only [Set.indicator_of_notMem ht, zero_mul, lintegral_zero]
  simp only [e2]
  rw [lintegral_indicator measurableSet_Icc, hU]
  rfl

theorem integral_sharedNoise (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
    ∫ p, g p * sharedNoiseDensity p = ∫ s, g (noisySignals s) ∂noiseLaw := by
  rw [← integral_map measurable_noisySignals.aemeasurable hg.aestronglyMeasurable, example_6_2_law,
    integral_withDensity_ofReal_eq measurable_sharedNoiseDensity sharedNoiseDensity_nonneg]

theorem noiseData : PairData 2 sharedNoiseDensity fun p => (p.1 + p.2) / 2 where
  pos := two_pos
  meas := measurable_sharedNoiseDensity
  nonneg := sharedNoiseDensity_nonneg
  one := by
    have := isProbabilityMeasure_noiseLaw
    have h := integral_sharedNoise (fun _ => 1) measurable_const
    simpa using h
  symm a b := by simp only [sharedNoiseDensity, min_comm a b, max_comm (a - 1) (b - 1)]
  aff := affiliated_sharedNoise
  zero a b h := by
    refine max_eq_right (sub_nonpos.2 ?_)
    simp only [Set.mem_Icc, not_and_or, not_le] at h
    rcases h with (h | h) | (h | h)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (h.le.trans (le_max_left _ _))
    · exact (min_le_left _ _).trans ((by linarith : (1 : ℝ) ≤ a - 1).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (h.le.trans (le_max_left _ _))
    · exact (min_le_left _ _).trans ((by linarith : (1 : ℝ) ≤ b - 1).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  q_meas := by fun_prop
  q_mono a a' b b' _ h1 _ _ h2 _ := by simp only; linarith
  q_zero := by simp

/-- **Example 6.2 as a symmetric model.** -/
noncomputable def noiseModel : SymmetricModel 0 := pairModel noiseData

/-- The density on the part of the square below the diagonal. -/
theorem sharedNoiseDensity_of_le {t s : ℝ} (h : s ≤ t) :
    sharedNoiseDensity (t, s) = max (min 1 s - max 0 (t - 1)) 0 := by
  simp only [sharedNoiseDensity]
  rw [min_eq_right h, max_eq_left (by linarith : s - 1 ≤ t - 1)]

/-- The mass below the diagonal: `∫₀ᵗ f(t, s) ds = t f(t, t) / 2`. -/
theorem sharedNoise_mass {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    0 < sharedNoiseDensity (t, t) ∧
      ∫ s in Set.Iic t, sharedNoiseDensity (t, s) = t / 2 * sharedNoiseDensity (t, t) := by
  have e0 : ∫ s in Set.Iic t, sharedNoiseDensity (t, s) =
      ∫ s in (0 : ℝ)..t, max (min 1 s - max 0 (t - 1)) 0 := by
    rw [intervalIntegral.integral_of_le h0.le, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      measurableSet_Iic (Set.Ioc_subset_Iic_self : Set.Ioc 0 t ⊆ Set.Iic t) fun s hs => ?_]
    · exact setIntegral_congr_fun measurableSet_Ioc fun s hs => sharedNoiseDensity_of_le hs.2
    · have h3 : s ≤ 0 := not_lt.1 fun h => hs.2 ⟨h, hs.1⟩
      rw [sharedNoiseDensity_of_le hs.1]
      exact max_eq_right (sub_nonpos.2 ((min_le_right _ _).trans (h3.trans (le_max_left _ _))))
  have hc : ∀ a b, IntervalIntegrable (fun s => max (min 1 s - max 0 (t - 1)) 0) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  rw [e0, sharedNoiseDensity_of_le le_rfl]
  rcases le_total t 1 with h1 | h1
  · rw [min_eq_right h1, max_eq_left (by linarith : t - 1 ≤ 0), sub_zero, max_eq_left h0.le]
    refine ⟨h0, ?_⟩
    have : ∫ s in (0 : ℝ)..t, max (min 1 s - 0) 0 = ∫ s in (0 : ℝ)..t, s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le h0.le] at hs
      simp only [sub_zero]
      rw [min_eq_right (hs.2.trans h1), max_eq_left hs.1]
    rw [this, integral_id]; ring
  · have hm : max 0 (t - 1) = t - 1 := max_eq_right (by linarith)
    rw [min_eq_left h1, hm, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - (t - 1))]
    rw [hm] at hc
    refine ⟨by linarith, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 (t - 1)) (hc (t - 1) t),
      ← intervalIntegral.integral_add_adjacent_intervals (hc (t - 1) 1) (hc 1 t)]
    have a1 : ∫ s in (0 : ℝ)..(t - 1), max (min 1 s - (t - 1)) 0 = ∫ s in (0 : ℝ)..(t - 1), 0 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact max_eq_right (sub_nonpos.2 ((min_le_right _ _).trans hs.2))
    have a2 : ∫ s in (t - 1)..1, max (min 1 s - (t - 1)) 0 = ∫ s in (t - 1)..1, (s - (t - 1)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith)] at hs
      rw [min_eq_right hs.2, max_eq_left (by linarith [hs.1])]
    have a3 : ∫ s in (1 : ℝ)..t, max (min 1 s - (t - 1)) 0 = ∫ s in (1 : ℝ)..t, (1 - (t - 1)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le h1] at hs
      rw [min_eq_left hs.1, max_eq_left (by linarith)]
    rw [a1, a2, a3, intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring

theorem sharedNoiseDensity_le_one (p : ℝ × ℝ) : sharedNoiseDensity p ≤ 1 :=
  max_le (by linarith [min_le_left (1 : ℝ) (min p.1 p.2),
    le_max_left (0 : ℝ) (max (p.1 - 1) (p.2 - 1))]) zero_le_one

/-- **`g(x | x) / G(x | x) = 2 / x`** in Example 6.2 (Krishna, p. 96), and the regularity conditions
of Proposition 6.3 hold. -/
theorem noiseModel_regular : noiseModel.FirstPriceRegular ∧
    ∀ t, 0 < t → t < 2 → t ∈ noiseModel.types ∧ noiseModel.hazard t = 2 / t := by
  refine pairModel_regular noiseData (noiseData.integrable_slice sharedNoiseDensity_le_one)
    (fun t h0 h2 => ?_) (fun t h0 h2 => ?_) fun a b ha hab _ _ => ?_
  · obtain ⟨h3, h4⟩ := sharedNoise_mass h0 h2
    rw [h4]; positivity
  · rw [(sharedNoise_mass h0 h2).2]
    field_simp
  · refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun s hs => ?_)
    rw [Set.uIcc_of_le hab] at hs
    exact (ha.trans_le hs.1).ne'

theorem noiseModel_strictOwn : noiseModel.StrictOwn := fun t t' w h _ _ => by
  change (t + w 0) / 2 < (t' + w 0) / 2
  linarith

theorem noiseModel_mem_bidDomain {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) : x ∈ noiseModel.bidDomain := by
  refine ⟨(pairModel_closed noiseData).2 ⟨h0, h2⟩, fun hx => ?_⟩
  have h1 : IntervalIntegrable (fun t : ℝ => 2 / t) volume (x / 2) x := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun s hs => ?_)
    rw [Set.uIcc_of_le (half_le_self h0)] at hs
    exact ((half_pos hx).trans_le hs.1).ne'
  refine h1.congr_ae ?_
  rw [Set.uIoc_of_le (half_le_self h0), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (noiseModel_regular.2 t ((half_pos hx).trans ht.1) (ht.2.trans_le h2)).2.symm

/-- **Example 6.2** (Krishna, pp. 96-97): with `X₁ = S₁ + T`, `X₂ = S₂ + T` and `V = (X₁ + X₂) / 2`,
`g(x | x) / G(x | x) = 2 / x` for `0 < x < 2`, `L(y | x) = y² / x²` for `0 < y ≤ x ≤ 2`, and the
equilibrium strategy in the first-price auction is `β^I(x) = 2 x / 3` for `0 ≤ x ≤ 2`. -/
theorem example_6_2 :
    (∀ x, 0 < x → x < 2 →
      noiseModel.highestDensity x x / noiseModel.highestCdf x x = 2 / x) ∧
    (∀ x y, 0 < y → y ≤ x → x ≤ 2 → noiseModel.lossCdf y x = y ^ 2 / x ^ 2) ∧
    (∀ x, 0 ≤ x → x ≤ 2 →
      noiseModel.firstPriceBid (fun x y => (x + y) / 2) x = 2 / 3 * x) ∧
    noiseModel.IsReducedValue (fun x y => (x + y) / 2) ∧
    noiseModel.IsSymmetricEq (firstPrice _ 0) fun x => 2 / 3 * x := by
  have hv : noiseModel.IsReducedValue fun x y => (x + y) / 2 := pairModel_value noiseData
  obtain ⟨hR, hz⟩ := noiseModel_regular
  have hb : ∀ x, 0 ≤ x → x ≤ 2 →
      noiseModel.firstPriceBid (fun x y => (x + y) / 2) x = 2 / 3 * x := by
    intro x h0 h2
    rcases h0.eq_or_lt with rfl | h0
    · rw [(SymmetricModel.firstPriceBid_properties hv hR).1, mul_zero]
    refine (SymmetricModel.firstPriceBid_eq_of_hasDerivAt (β := fun x => 2 / 3 * x)
      (β' := fun _ => 2 / 3) hv hR (noiseModel_mem_bidDomain h0.le h2) h0
      (by fun_prop) (fun t ht => ⟨?_, ?_⟩) (fun a _ => by simp) one_pos (C := 1)
      fun y h3 h4 => ?_).symm
    · simpa using (hasDerivAt_id t).const_mul (2 / 3 : ℝ)
    · rw [(hz t ht.1 (ht.2.trans_le h2)).2]
      have := ht.1.ne'
      field_simp
      ring
    · rw [abs_of_nonneg (by positivity)]; linarith
  refine ⟨fun x h0 h2 => (hz x h0 h2).2, fun x y hy hyx h2 => ?_, hb, hv, ?_⟩
  · rw [SymmetricModel.equation_6_7 hy hyx]
    have h1 : ∫ t in y..x, noiseModel.highestDensity t t / noiseModel.highestCdf t t =
        2 * Real.log x - 2 * Real.log y := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx
        (f := fun t => 2 * Real.log t)
        (continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => (hy.trans_le ht.1).ne'))
        (fun t ht => ?_) (hR.isRate.int y x hy hyx
          (noiseModel_mem_bidDomain (hy.le.trans hyx) h2))
      rw [show noiseModel.highestDensity t t / noiseModel.highestCdf t t = 2 / t from
        (hz t (hy.trans ht.1) (ht.2.trans_le h2)).2, div_eq_mul_inv]
      exact (Real.hasDerivAt_log (hy.trans ht.1).ne').const_mul 2
    rw [h1, neg_sub, Real.exp_sub]
    have e : ∀ z : ℝ, 0 < z → Real.exp (2 * Real.log z) = z ^ 2 := fun z hz => by
      rw [show (2 : ℝ) * Real.log z = ((2 : ℕ) : ℝ) * Real.log z by norm_num, Real.exp_nat_mul,
        Real.exp_log hz]
    rw [e y hy, e x (hy.trans_le hyx)]
  · have hs := hv.strictMonoOn_diag noiseModel_strictOwn.strictTogether hR.hasPosDiag
    refine (SymmetricModel.proposition_6_3 hv hR hs).congr fun x hx => ?_
    have h3 := (pairModel_closed noiseData).1 hx
    exact hb x h3.1 h3.2

/-! ### Example 6.3 -/

theorem unitLaw_integral (g : ℝ → ℝ) : ∫ s, g s ∂unitLaw = ∫ s in (0 : ℝ)..1, g s := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]; rfl

/-- `E[min (S₁, S₂)] = 1/3` and `E[max (S₁, S₂)] = 2/3` for independent uniform variables. -/
theorem unitLaw_min_max : ∫ p, min p.1 p.2 ∂(unitLaw.prod unitLaw) = 1 / 3 ∧
    ∫ p, max p.1 p.2 ∂(unitLaw.prod unitLaw) = 2 / 3 := by
  have := isProbabilityMeasure_unitLaw
  have hU : unitLaw.prod unitLaw =
      (volume : Measure (ℝ × ℝ)).restrict (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    rw [unitLaw, Measure.prod_restrict, Measure.volume_eq_prod]
  have hi : ∀ g : ℝ × ℝ → ℝ, Continuous g → Integrable g (unitLaw.prod unitLaw) := fun g hg => by
    rw [hU]
    exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hmin : ∫ p, min p.1 p.2 ∂(unitLaw.prod unitLaw) = 1 / 3 := by
    rw [integral_prod _ (hi _ (by fun_prop)), unitLaw_integral]
    have e : ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∫ y, min x y ∂unitLaw = x - x ^ 2 / 2 := fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hc : ∀ a b, IntervalIntegrable (fun y => min x y) volume a b :=
        fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
      rw [unitLaw_integral, ← intervalIntegral.integral_add_adjacent_intervals (hc 0 x) (hc x 1)]
      have a1 : ∫ y in (0 : ℝ)..x, min x y = ∫ y in (0 : ℝ)..x, y := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hx.1] at hs
        exact min_eq_right hs.2
      have a2 : ∫ y in x..1, min x y = ∫ y in x..1, x := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hx.2] at hs
        exact min_eq_left hs.1
      rw [a1, a2, integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [intervalIntegral.integral_congr e]
    rw [intervalIntegral.integral_sub (by simp) (by simp), intervalIntegral.integral_div,
      integral_id, integral_pow]
    norm_num
  refine ⟨hmin, ?_⟩
  have h1 : ∫ p, (p.1 + p.2) ∂(unitLaw.prod unitLaw) = 1 := by
    rw [integral_add (hi _ continuous_fst) (hi _ continuous_snd), integral_fun_fst (fun x => x),
      integral_fun_snd (fun x => x), unitLaw_integral, integral_id]
    simp
    norm_num
  have h2 : ∫ p, max p.1 p.2 ∂(unitLaw.prod unitLaw) =
      ∫ p, ((p.1 + p.2) - min p.1 p.2) ∂(unitLaw.prod unitLaw) :=
    integral_congr_ae (.of_forall fun p => by simp only; linarith [min_add_max p.1 p.2])
  rw [h2, integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)), h1, hmin]
  norm_num

/-- `E[min (X₁, X₂)] = E[min (S₁, S₂)] + E[T] = 5/6` and
`E[max (X₁, X₂)] = E[max (S₁, S₂)] + E[T] = 7/6` (Krishna, p. 100). -/
theorem noisySignals_min_max : ∫ p, min p.1 p.2 * sharedNoiseDensity p = 5 / 6 ∧
    ∫ p, max p.1 p.2 * sharedNoiseDensity p = 7 / 6 := by
  have := isProbabilityMeasure_unitLaw
  have hU : unitLaw.prod unitLaw =
      (volume : Measure (ℝ × ℝ)).restrict (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    rw [unitLaw, Measure.prod_restrict, Measure.volume_eq_prod]
  have hi : ∀ g : ℝ × ℝ → ℝ, Continuous g → Integrable (fun s => g s.1) noiseLaw := fun g hg => by
    have : Integrable g (unitLaw.prod unitLaw) := by
      rw [hU]
      exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact this.comp_fst _
  have ht : Integrable (fun s : (ℝ × ℝ) × ℝ => s.2) noiseLaw := by
    have : Integrable (fun t : ℝ => t) unitLaw :=
      continuous_id.continuousOn.integrableOn_compact isCompact_Icc
    exact this.comp_snd _
  have eT : ∫ s, s.2 ∂noiseLaw = 1 / 2 := by
    rw [noiseLaw, integral_fun_snd (fun x : ℝ => x), unitLaw_integral, integral_id]
    simp
  have key : ∀ g : ℝ × ℝ → ℝ, Continuous g → (∀ a b t, g (a + t, b + t) = g (a, b) + t) →
      ∫ p, g p * sharedNoiseDensity p = ∫ p, g p ∂(unitLaw.prod unitLaw) + 1 / 2 := by
    intro g hg h
    rw [integral_sharedNoise g hg.measurable, ← eT]
    have e1 : ∀ s, g (noisySignals s) = g s.1 + s.2 := fun s => h _ _ _
    simp only [e1]
    rw [integral_add (hi g hg) ht]
    congr 1
    rw [noiseLaw, integral_fun_fst g]
    simp
  constructor
  · rw [key (fun p => min p.1 p.2) (by fun_prop) fun a b t => (min_add_add_right a b t),
      unitLaw_min_max.1]
    norm_num
  · rw [key (fun p => max p.1 p.2) (by fun_prop) fun a b t => (max_add_add_right a b t),
      unitLaw_min_max.2]
    norm_num

/-- **Example 6.3** (Krishna, pp. 99-100): in the setting of Example 6.2 the second-price auction
has the symmetric equilibrium `β^II(x) = x`. Its expected revenue is `5/6`, as is that of the
English auction; the expected revenue of the first-price auction is `7/9`. So the inequality in
Proposition 6.5 can be strict. -/
theorem example_6_3 :
    noiseModel.IsSymmetricEq (secondPrice _ 0) (fun x => x) ∧
      noiseModel.secondPriceRevenue (fun x y => (x + y) / 2) = 5 / 6 ∧
      noiseModel.englishRevenue = 5 / 6 ∧
      noiseModel.firstPriceRevenue (fun x y => (x + y) / 2) = 7 / 9 ∧
      noiseModel.firstPriceRevenue (fun x y => (x + y) / 2) <
        noiseModel.secondPriceRevenue fun x y => (x + y) / 2 := by
  have hv : noiseModel.IsReducedValue fun x y => (x + y) / 2 := pairModel_value noiseData
  obtain ⟨hR, -⟩ := noiseModel_regular
  have hu := noiseModel_strictOwn.strictTogether
  have hs := hv.strictMonoOn_diag hu hR.hasPosDiag
  have hd : (fun x : ℝ => (x + x) / 2) = fun x => x := by funext x; ring
  have h2 : noiseModel.secondPriceRevenue (fun x y => (x + y) / 2) = 5 / 6 := by
    rw [← noisySignals_min_max.1, SymmetricModel.secondPriceRevenue, hd]
    exact (pairModel_revenue noiseData (β := fun x => x) fun x h _ => h).2
  have h1 : noiseModel.firstPriceRevenue (fun x y => (x + y) / 2) = 7 / 9 := by
    have hb := example_6_2.2.2.1
    refine ((pairModel_revenue noiseData (β := noiseModel.firstPriceBid fun x y => (x + y) / 2)
      fun x h h' => by rw [hb x h h']; positivity).1).trans ?_
    have e : ∀ p : ℝ × ℝ, max (noiseModel.firstPriceBid (fun x y => (x + y) / 2) p.1)
        (noiseModel.firstPriceBid (fun x y => (x + y) / 2) p.2) * sharedNoiseDensity p =
          2 / 3 * (max p.1 p.2 * sharedNoiseDensity p) := fun p => by
      by_cases h : p.1 ∉ Set.Icc (0 : ℝ) 2 ∨ p.2 ∉ Set.Icc (0 : ℝ) 2
      · rw [show sharedNoiseDensity p = 0 from noiseData.zero p.1 p.2 h]; ring
      · push Not at h
        rw [hb _ h.1.1 h.1.2, hb _ h.2.1 h.2.2, ← mul_max_of_nonneg _ _ (by norm_num), mul_assoc]
    simp only [e]
    rw [integral_const_mul, noisySignals_min_max.2]
    norm_num
  refine ⟨?_, h2, ?_, h1, ?_⟩
  · have := SymmetricModel.proposition_6_1 hv hs
    rwa [hd] at this
  · rw [SymmetricModel.claim_6_equality_two hu hR.hasPosDiag hv, h2]
  · rw [h1, h2]; norm_num

end Krishna.InterdependentValues
