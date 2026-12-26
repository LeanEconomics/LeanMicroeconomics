/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.BudgetConstraintsRevenue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Equilibria of the first-price auction with budget constraints

Krishna, *Auction Theory*, §4.2 (pp. 42-45) assumes that the first-price auction has an equilibrium
of the form `B^I(x, w) = min{β(x), w}`. The first two laws of types
below have one for every number `N ≥ 2` of bidders, with `β(x) = (N - 1) x / N`.

* `bindingLaw N`: values and budgets are independent, budgets are uniform, and all pairs in
  `(0, 1)²` have positive density. Budgets bind with positive probability and the first-price
  auction has the greater expected revenue (`proposition_4_3_example`).
* `slackLaw`: values are uniform and the budget always exceeds the value. The two auctions have the
  same expected revenue (`proposition_4_3_printed_false`).
* `highLaw`, for `N = 2`: types with small values never win, and bid more than their values
  (`claim_4_2_f_printed_false`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### A sufficient condition for a linear `β` -/

/-- The factor `(N - 1) / N`. -/
noncomputable def shade (N : ℕ) : ℝ := ((N : ℝ) - 1) / N

theorem shade_mem {N : ℕ} (hN : 2 ≤ N) : shade N ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem hasDerivAt_shade (m : ℕ) (x b : ℝ) : HasDerivAt (fun b : ℝ => b ^ (m + 1) * (x - b))
    (b ^ m * ((m + 1) * x - (m + 2) * b)) b := by
  have h := (hasDerivAt_pow (m + 1) b).mul ((hasDerivAt_id b).const_sub x)
  refine (h.congr_deriv ?_)
  simp only [Nat.add_sub_cancel, id]
  push_cast
  ring

/-- The function `b^{N-1} (x - b)` increases up to `b = (N - 1) x / N`. -/
theorem shade_monotoneOn {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    MonotoneOn (fun b : ℝ => b ^ (N - 1) * (x - b)) (Set.Icc 0 (shade N * x)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) fun b hb => ?_
  rw [interior_Icc] at hb
  change 0 ≤ deriv (fun b : ℝ => b ^ (m + 1) * (x - b)) b
  rw [(hasDerivAt_shade m x b).deriv]
  refine mul_nonneg (pow_nonneg hb.1.le _) ?_
  have h := hb.2
  rw [shade, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h
  push_cast at h
  linarith

/-- The function `b^{N-1} (x - b)` decreases from `b = (N - 1) x / N` on. -/
theorem shade_antitoneOn {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    AntitoneOn (fun b : ℝ => b ^ (N - 1) * (x - b)) (Set.Ici (shade N * x)) := by
  have h0 : 0 ≤ shade N * x := mul_nonneg (shade_mem hN).1.le hx
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (by fun_prop) (by fun_prop) fun b hb => ?_
  rw [interior_Ici] at hb
  change deriv (fun b : ℝ => b ^ (m + 1) * (x - b)) b ≤ 0
  rw [(hasDerivAt_shade m x b).deriv]
  refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (h0.trans (Set.mem_Ioi.1 hb).le) _) ?_
  have h := Set.mem_Ioi.1 hb
  rw [shade, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at h
  push_cast at h
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ℝ × ℝ)} {δ : ℝ}

/-- If the bids `min{c x, w}`, with `c = (N - 1) / N`, are uniformly distributed on `[0, c]`, they
are an equilibrium of the first-price auction. -/
theorem isBudgetEq_linear [Nontrivial ι] (hδ : 0 ≤ δ) (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hlaw : ∀ b ∈ Set.Icc (0 : ℝ) (shade (Fintype.card ι)),
      μ {t | b ≤ shade (Fintype.card ι) * t.1 ∧ b ≤ t.2} =
        ENNReal.ofReal (1 - b / shade (Fintype.card ι))) :
    IsBudgetEq ι δ μ fun x => shade (Fintype.card ι) * x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  set N := Fintype.card ι
  obtain ⟨hc0, hc1⟩ := shade_mem hN
  set c := shade N with hc
  have hmono : StrictMonoOn (fun x : ℝ => c * x) (Set.Icc 0 1) := fun a _ b _ hab =>
    mul_lt_mul_of_pos_left hab hc0
  have hB := aemeasurable_firstBudgetBid h hmono.monotoneOn
  set ν := μ.map (firstBudgetBid fun x => c * x) with hν
  have hνp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hB).2 inferInstance
  have hF : ∀ b ∈ Set.Icc (0 : ℝ) c, ν.real (Set.Iio b) = b / c := fun b hb => by
    have h1 : ν.real (Set.Ici b) = 1 - b / c := by
      rw [measureReal_def, hν, Measure.map_apply_of_aemeasurable hB measurableSet_Ici]
      have : firstBudgetBid (fun x => c * x) ⁻¹' Set.Ici b = {t | b ≤ c * t.1 ∧ b ≤ t.2} := by
        ext t; exact le_min_iff (a := c * t.1) (b := t.2) (c := b)
      rw [this, hlaw b hb, ENNReal.toReal_ofReal (sub_nonneg.2 ((div_le_one hc0).2 hb.2))]
    have h2 := probReal_compl_eq_one_sub (μ := ν) (measurableSet_Ici (a := b))
    rw [Set.compl_Ici, h1] at h2
    linarith
  have hFle : ∀ b, 0 ≤ b → ν.real (Set.Iio b) ≤ b / c := fun b hb => by
    rcases le_total b c with h1 | h1
    · exact (hF b ⟨hb, h1⟩).le
    · exact measureReal_le_one.trans ((one_le_div hc0).2 h1)
  refine isBudgetEq_of_budgetOptimal hδ h ⟨fun a b hab => ?_, fun b => pow_nonneg
    measureReal_nonneg _, fun b => pow_le_one₀ measureReal_nonneg measureReal_le_one, ?_, hmono,
    fun x hx => mul_nonneg hc0.le hx.1, ?_⟩
  · exact pow_le_pow_left₀ measureReal_nonneg (measureReal_mono (Set.Iio_subset_Iio hab)) _
  · have h1 : ν.real (Set.Iio c) = 1 := by rw [hF c ⟨hc0.le, le_rfl⟩, div_self hc0.ne']
    have h2 : ν.real (Set.Iio 1) = 1 :=
      le_antisymm measureReal_le_one
        (h1.symm.trans_le (measureReal_mono (Set.Iio_subset_Iio hc1.le)))
    simp only [← hν, h2, one_pow]
  · intro x hx w hw b hb
    change ν.real (Set.Iio b) ^ (N - 1) * (x - b) ≤
      ν.real (Set.Iio (min (c * x) w)) ^ (N - 1) * (x - min (c * x) w)
    have hcx : 0 ≤ c * x := mul_nonneg hc0.le hx.1
    have hm0 : 0 ≤ min (c * x) w := le_min hcx hw.1
    have hmc : min (c * x) w ≤ c :=
      (min_le_left _ _).trans (mul_le_of_le_one_right hc0.le hx.2)
    have hxc : c * x ≤ x := mul_le_of_le_one_left hx.1 hc1.le
    rw [hF _ ⟨hm0, hmc⟩]
    have hcp : 0 < c ^ (N - 1) := pow_pos hc0 _
    rcases le_or_gt b x with hbx | hbx
    · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ measureReal_nonneg (hFle b hb.1) _)
        (sub_nonneg.2 hbx)).trans ?_
      rw [div_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hcp.le
      rcases le_or_gt b (c * x) with h1 | h1
      · exact shade_monotoneOn hN x ⟨hb.1, h1⟩ ⟨hm0, min_le_left _ _⟩ (le_min h1 hb.2)
      · rw [min_eq_left (h1.le.trans hb.2)]
        exact shade_antitoneOn hN hx.1 Set.self_mem_Ici (Set.mem_Ici.2 h1.le) h1.le
    · refine (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg measureReal_nonneg _)
        (by linarith)).trans (mul_nonneg (pow_nonneg (div_nonneg hm0 hc0.le) _) ?_)
      linarith [min_le_left (c * x) w]

/-! ### Budgets that bind -/

/-- The density `(1 - c) / (1 - c x)²` on `[0, 1]²`, with `c = (N - 1) / N`: the value `X` has the
distribution function `(1 - c) x / (1 - c x)`, and the budget is independent and uniform. -/
noncomputable def bindingDensity (N : ℕ) (t : ℝ × ℝ) : ℝ :=
  (1 - shade N) / (1 - shade N * t.1) ^ 2

/-- The law with the density `bindingDensity N`. -/
noncomputable def bindingLaw (N : ℕ) : Measure (ℝ × ℝ) :=
  (volume.restrict typeSquare).withDensity fun t => ENNReal.ofReal (bindingDensity N t)

theorem measurable_bindingDensity (N : ℕ) : Measurable (bindingDensity N) := by
  unfold bindingDensity
  fun_prop

theorem bindingDensity_pos {N : ℕ} (hN : 2 ≤ N) {t : ℝ × ℝ} (h1 : t.1 ≤ 1) :
    0 < bindingDensity N t := by
  obtain ⟨hc0, hc1⟩ := shade_mem hN
  have : 0 < 1 - shade N * t.1 := by nlinarith
  exact div_pos (sub_pos.2 hc1) (pow_pos this 2)

/-- The mass of a rectangle `[a, 1] × [b, 1]`. -/
theorem lintegral_bindingDensity {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ t in Set.Icc a 1 ×ˢ Set.Icc b 1, ENNReal.ofReal (bindingDensity N t) =
      ENNReal.ofReal ((1 - a) / (1 - shade N * a) * (1 - b)) := by
  obtain ⟨hc0, hc1⟩ := shade_mem hN
  set c := shade N with hc
  have hpos : ∀ x : ℝ, x ≤ 1 → 0 < 1 - c * x := fun x hx => by nlinarith
  have hd : ∀ x ∈ Set.uIcc a 1, HasDerivAt (fun x => x * (1 - c) / (1 - c * x))
      ((1 - c) / (1 - c * x) ^ 2) x := fun x hx => by
    rw [Set.uIcc_of_le ha.2] at hx
    have h0 := (hpos x hx.2).ne'
    refine (((hasDerivAt_id x).mul_const (1 - c)).div
      (((hasDerivAt_id x).const_mul c).const_sub 1) h0).congr_deriv ?_
    simp only [id]
    congr 1
    ring
  have hcont : ContinuousOn (fun x => (1 - c) / (1 - c * x) ^ 2) (Set.Icc a 1) :=
    continuousOn_const.div (by fun_prop) fun x hx => pow_ne_zero 2 (hpos x hx.2).ne'
  have h1 : ∫⁻ x in Set.Icc a 1, ENNReal.ofReal ((1 - c) / (1 - c * x) ^ 2) =
      ENNReal.ofReal ((1 - a) / (1 - c * a)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)
      (Eventually.of_forall fun x => div_nonneg (sub_nonneg.2 hc1.le) (sq_nonneg _)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by rw [← Set.uIcc_of_le ha.2] at hcont; exact hcont.intervalIntegrable)]
    congr 1
    have h2 := (hpos a ha.2).ne'
    have h3 : (1 : ℝ) - c ≠ 0 := (sub_pos.2 hc1).ne'
    rw [mul_one, one_mul, div_self h3]
    rw [eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
    ring
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _
    (measurable_bindingDensity N).ennreal_ofReal.aemeasurable]
  simp only [bindingDensity, ← hc, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
  rw [lintegral_mul_const _ (by fun_prop), h1,
    ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.2 ha.2) (hpos a ha.2).le)]

theorem isTypeLaw_bindingLaw {N : ℕ} (hN : 2 ≤ N) : IsTypeLaw (bindingLaw N) := by
  refine isTypeLaw_of_density ?_
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [typeSquare, lintegral_bindingDensity hN h0]
  norm_num

/-- **Existence of the equilibrium of §4.2.2** when budgets bind: for each `N ≥ 2`, with types from
`bindingLaw N`, the strategy `min{(N - 1) x / N, w}` is an equilibrium of the first-price
auction. -/
theorem isBudgetEq_bindingLaw [Nontrivial ι] (hδ : 0 ≤ δ)
    [IsProbabilityMeasure (bindingLaw (Fintype.card ι))] :
    IsBudgetEq ι δ (bindingLaw (Fintype.card ι)) fun x => shade (Fintype.card ι) * x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  refine isBudgetEq_linear hδ (isTypeLaw_bindingLaw hN) fun b hb => ?_
  obtain ⟨hc0, hc1⟩ := shade_mem hN
  set c := shade (Fintype.card ι) with hc
  have hm : MeasurableSet {t : ℝ × ℝ | b ≤ c * t.1 ∧ b ≤ t.2} :=
    (measurableSet_le measurable_const (measurable_fst.const_mul c)).inter
      (measurableSet_le measurable_const measurable_snd)
  have ha : b / c ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hb.1 hc0.le, (div_le_one hc0).2 hb.2⟩
  have hb1 : b < 1 := hb.2.trans_lt hc1
  have hS : {t : ℝ × ℝ | b ≤ c * t.1 ∧ b ≤ t.2} ∩ typeSquare =
      Set.Icc (b / c) 1 ×ˢ Set.Icc b 1 := by
    ext t
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨(div_le_iff₀' hc0).2 h1, h3.2⟩, h2, h4.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨(div_le_iff₀' hc0).1 h1.1, h2.1⟩, ⟨ha.1.trans h1.1, h1.2⟩, hb.1.trans h2.1, h2.2⟩
  rw [bindingLaw, withDensity_apply _ hm, Measure.restrict_restrict hm, hS,
    lintegral_bindingDensity hN ha, ← hc, mul_div_cancel₀ _ hc0.ne',
    div_mul_cancel₀ _ (sub_pos.2 hb1).ne']

theorem fullSupport_bindingLaw {N : ℕ} (hN : 2 ≤ N) : FullSupport (bindingLaw N) :=
  fullSupport_of_density (measurable_bindingDensity N) fun _ ht => bindingDensity_pos hN ht.1.2.le

/-- **Proposition 4.3** (Krishna, p. 45) applies to a genuine example, for every number of bidders:
types from `bindingLaw N` have full support, budgets bind with positive probability, the
equilibrium exists, and the first-price auction has the greater expected revenue. -/
theorem proposition_4_3_example [Nontrivial ι] (hδ : 0 ≤ δ)
    [IsProbabilityMeasure (bindingLaw (Fintype.card ι))] :
    IsBudgetEq ι δ (bindingLaw (Fintype.card ι)) (fun x => shade (Fintype.card ι) * x) ∧
      bindingLaw (Fintype.card ι) {t | t.2 < t.1} ≠ 0 ∧
      budgetRevenue (secondPrice ι 0) (bindingLaw (Fintype.card ι)) secondBudgetBid <
        budgetRevenue (firstPrice ι 0) (bindingLaw (Fintype.card ι))
          (firstBudgetBid fun x => shade (Fintype.card ι) * x) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h1 := isBudgetEq_bindingLaw (ι := ι) hδ
  have h2 : bindingLaw (Fintype.card ι) {t | t.2 < t.1} ≠ 0 := fun h0 =>
    fullSupport_bindingLaw hN (1 / 2) 1 0 (1 / 2) (by norm_num) (by norm_num) le_rfl le_rfl
      (by norm_num) (by norm_num)
      (measure_mono_null (fun t ht => (ht.2.2.trans ht.1.1 : t.2 < t.1)) h0)
  exact ⟨h1, h2, proposition_4_3 (isTypeLaw_bindingLaw hN) h1 h2⟩

/-! ### Budgets that never bind -/

/-- The density `1 / (1 - x)` on `0 < x < w < 1`: values are uniform, and given the value `x` the
budget is uniform on `[x, 1]`. -/
noncomputable def slackDensity (t : ℝ × ℝ) : ℝ :=
  (Set.Ioi t.1).indicator (fun _ => 1 / (1 - t.1)) t.2

/-- The law with the density `slackDensity`. -/
noncomputable def slackLaw : Measure (ℝ × ℝ) :=
  (volume.restrict typeSquare).withDensity fun t => ENNReal.ofReal (slackDensity t)

theorem measurable_slackDensity : Measurable slackDensity := by
  have : slackDensity = {t : ℝ × ℝ | t.1 < t.2}.indicator fun t => 1 / (1 - t.1) := by
    funext t
    by_cases h : t.1 < t.2
    · rw [slackDensity, Set.indicator_of_mem (show t.2 ∈ Set.Ioi t.1 from h),
        Set.indicator_of_mem (show t ∈ {t : ℝ × ℝ | t.1 < t.2} from h)]
    · rw [slackDensity, Set.indicator_of_notMem (show t.2 ∉ Set.Ioi t.1 from h),
        Set.indicator_of_notMem (show t ∉ {t : ℝ × ℝ | t.1 < t.2} from h)]
  rw [this]
  exact Measurable.indicator (by fun_prop) (measurableSet_lt measurable_fst measurable_snd)

/-- The mass of `[a, 1] × [0, 1]`. -/
theorem lintegral_slackDensity {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ t in Set.Icc a 1 ×ˢ Set.Icc 0 1, ENNReal.ofReal (slackDensity t) =
      ENNReal.ofReal (1 - a) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _
    measurable_slackDensity.ennreal_ofReal.aemeasurable]
  have h1 : ∀ᵐ x ∂(volume.restrict (Set.Icc a 1)),
      ∫⁻ w in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (slackDensity (x, w)) = 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae
      (measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := 1)))] with x hx hx1
    have hx1' : 0 < 1 - x := sub_pos.2 (lt_of_le_of_ne hx.2 hx1)
    have h2 : (fun w => ENNReal.ofReal (slackDensity (x, w))) =
        (Set.Ioi x).indicator fun _ => ENNReal.ofReal (1 / (1 - x)) := by
      funext w
      by_cases h : x < w
      · rw [slackDensity, Set.indicator_of_mem (show w ∈ Set.Ioi x from h),
          Set.indicator_of_mem (show w ∈ Set.Ioi x from h)]
      · rw [slackDensity, Set.indicator_of_notMem (show w ∉ Set.Ioi x from h),
          Set.indicator_of_notMem (show w ∉ Set.Ioi x from h), ENNReal.ofReal_zero]
    have h3 : Set.Ioi x ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc x 1 := by
      ext w
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (ha.1.trans hx.1).trans h.1.le, h.2⟩⟩
    rw [h2, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, h3,
      lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (one_div_nonneg.2 hx1'.le), one_div_mul_cancel hx1'.ne',
      ENNReal.ofReal_one]
  rw [lintegral_congr_ae h1, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, one_mul]

theorem isTypeLaw_slackLaw : IsTypeLaw slackLaw := by
  refine isTypeLaw_of_density ?_
  rw [typeSquare, lintegral_slackDensity ⟨le_rfl, zero_le_one⟩, sub_zero, ENNReal.ofReal_one]

/-- The budget exceeds the value with probability one. -/
theorem slackLaw_ae : ∀ᵐ t ∂slackLaw, t.1 < t.2 := by
  refine (ae_withDensity_iff measurable_slackDensity.ennreal_ofReal).2
    (Eventually.of_forall fun t ht => ?_)
  by_contra h
  refine ht ?_
  rw [slackDensity, Set.indicator_of_notMem (show t.2 ∉ Set.Ioi t.1 from h), ENNReal.ofReal_zero]

/-- With types from `slackLaw` the first-price auction has the equilibrium
`min{(N - 1) x / N, w}`. -/
theorem isBudgetEq_slackLaw [Nontrivial ι] (hδ : 0 ≤ δ) [IsProbabilityMeasure slackLaw] :
    IsBudgetEq ι δ slackLaw fun x => shade (Fintype.card ι) * x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  refine isBudgetEq_linear hδ isTypeLaw_slackLaw fun b hb => ?_
  obtain ⟨hc0, hc1⟩ := shade_mem hN
  set c := shade (Fintype.card ι) with hc
  have ha : b / c ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hb.1 hc0.le, (div_le_one hc0).2 hb.2⟩
  have hR : MeasurableSet (Set.Icc (b / c) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have h1 : slackLaw {t : ℝ × ℝ | b ≤ c * t.1 ∧ b ≤ t.2} =
      slackLaw (Set.Icc (b / c) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine measure_congr ?_
    filter_upwards [slackLaw_ae, isTypeLaw_slackLaw.mem] with t ht htI
    refine propext ⟨fun h => ⟨⟨(div_le_iff₀' hc0).2 h.1, htI.1.2⟩, htI.2⟩, fun h => ?_⟩
    have h2 : b ≤ c * t.1 := (div_le_iff₀' hc0).1 h.1.1
    exact ⟨h2, (h2.trans (mul_le_of_le_one_left htI.1.1 hc1.le)).trans ht.le⟩
  have h2 : Set.Icc (b / c) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∩ typeSquare =
      Set.Icc (b / c) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.inter_eq_left.2 (Set.prod_mono (Set.Icc_subset_Icc_left ha.1) le_rfl)
  rw [h1, slackLaw, withDensity_apply _ hR, Measure.restrict_restrict hR, h2,
    lintegral_slackDensity ha]

/-- **Proposition 4.3** (Krishna, p. 45) is false as printed: its hypothesis is only that the
first-price auction has a symmetric equilibrium of the form `B^I(x, w) = min{β(x), w}`. If budgets
always exceed values, as they do for `slackLaw`, there is such an equilibrium, for each number of
bidders, but the two auctions have the same expected revenue. -/
theorem proposition_4_3_printed_false [Nontrivial ι] (hδ : 0 ≤ δ) [IsProbabilityMeasure slackLaw] :
    IsTypeLaw slackLaw ∧
      IsBudgetEq ι δ slackLaw (fun x => shade (Fintype.card ι) * x) ∧
      budgetRevenue (firstPrice ι 0) slackLaw (firstBudgetBid fun x => shade (Fintype.card ι) * x) =
        budgetRevenue (secondPrice ι 0) slackLaw secondBudgetBid := by
  have h1 := isBudgetEq_slackLaw (ι := ι) hδ
  obtain ⟨h2, h3⟩ := proposition_4_3_iff isTypeLaw_slackLaw h1
  refine ⟨isTypeLaw_slackLaw, h1, le_antisymm (not_lt.1 fun h => h3.1 h ?_) h2⟩
  exact measure_eq_zero_iff_ae_notMem.2 (slackLaw_ae.mono fun t ht => not_lt.2 ht.le)

omit [DecidableEq ι] in
/-- **p. 45** (Krishna): "`F^I(x) < F^II(x)` for all `x ∈ (0, 1)`" is false without a condition on
the law of the types: for `slackLaw` and its equilibrium the two functions are equal. -/
theorem claim_4_2_h_printed_false [Nontrivial ι] [IsProbabilityMeasure slackLaw] {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    outbidProb slackLaw (firstBudgetBid fun x => shade (Fintype.card ι) * x) z =
      outbidProb slackLaw secondBudgetBid z := by
  obtain ⟨hc0, hc1⟩ := shade_mem (Fintype.one_lt_card (α := ι))
  refine measureReal_congr ?_
  filter_upwards [slackLaw_ae, isTypeLaw_slackLaw.mem] with t ht htI
  refine propext ?_
  rw [equation_4_9 hz.2]
  change min (shade (Fintype.card ι) * t.1) t.2 < min (shade (Fintype.card ι) * z) 1 ↔
    min t.1 t.2 < z
  rw [min_eq_left ht.le, min_eq_left ((mul_le_of_le_one_left htI.1.1 hc1.le).trans ht.le),
    min_eq_left ((mul_le_of_le_one_left hz.1 hc1.le).trans hz.2)]
  exact mul_lt_mul_iff_right₀ hc0

/-! ### Types that never win -/

/-- The uniform law on `[1/2, 1] × [3/4, 1]`, as a density on `[0, 1]²`. -/
noncomputable def highLaw : Measure (ℝ × ℝ) :=
  (volume.restrict typeSquare).withDensity fun t => ENNReal.ofReal
    ((Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1).indicator (fun _ => 8) t)

theorem highLaw_apply {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    highLaw s = 8 * volume (s ∩ Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1) := by
  have hR : MeasurableSet (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have h1 : (fun t => ENNReal.ofReal
      ((Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1).indicator (fun _ => 8) t)) =
      (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1).indicator fun _ => 8 := by
    funext t
    by_cases h : t ∈ Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ENNReal.ofReal_ofNat]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]
  have h2 : (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1) ∩ (s ∩ typeSquare) =
      s ∩ Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1 := by
    ext t
    refine ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, ⟨?_, h.2.1.2⟩, ?_, h.2.2.2⟩⟩
    · linarith [h.2.1.1]
    · linarith [h.2.2.1]
  rw [highLaw, withDensity_apply _ hs, Measure.restrict_restrict hs, h1, lintegral_indicator hR,
    Measure.restrict_restrict hR, h2, lintegral_const, Measure.restrict_apply_univ]

theorem isTypeLaw_highLaw : IsTypeLaw highLaw := by
  have h : highLaw Set.univ = 1 := by
    rw [highLaw_apply MeasurableSet.univ, Set.univ_inter, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one]
    norm_num
  refine isTypeLaw_of_density ?_
  rwa [highLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

/-- **p. 44** (Krishna): "it must be that `β(x) < x`" is false without a condition on the law of the
types. With two bidders and the uniform law on `[1/2, 1] × [3/4, 1]`, the first-price auction has an
equilibrium with `β(x) = (x + 1/2) / 2`, and `β(x) > x` for all `x < 1/2`: these types never win.
The strategy is optimal for every type in `[0, 1]²`. -/
theorem claim_4_2_f_printed_false (hι : Fintype.card ι = 2) (hδ : 0 ≤ δ)
    [IsProbabilityMeasure highLaw] :
    IsBudgetEq ι δ highLaw (fun x => (x + 1 / 2) / 2) ∧
      ∀ x : ℝ, x < 1 / 2 → x < (x + 1 / 2) / 2 := by
  refine ⟨?_, fun x hx => by linarith⟩
  have h := isTypeLaw_highLaw
  have hmono : StrictMonoOn (fun x : ℝ => (x + 1 / 2) / 2) (Set.Icc 0 1) := fun a _ b _ hab => by
    simp only
    linarith
  have hBm : Measurable (firstBudgetBid fun x => (x + 1 / 2) / 2) := by
    unfold firstBudgetBid
    fun_prop
  set ν := highLaw.map (firstBudgetBid fun x => (x + 1 / 2) / 2) with hν
  have hνp : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hBm.aemeasurable).2 inferInstance
  have hF : ∀ b ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), ν.real (Set.Iio b) = 4 * b - 2 := fun b hb => by
    have h1 : firstBudgetBid (fun x => (x + 1 / 2) / 2) ⁻¹' Set.Iio b ∩
        Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1 =
          Set.Ico (1 / 2 : ℝ) (2 * b - 1 / 2) ×ˢ Set.Icc (3 / 4 : ℝ) 1 := by
      ext t
      constructor
      · rintro ⟨h2, h3⟩
        have h4 : (t.1 + 1 / 2) / 2 < b :=
          (min_lt_iff.1 (show min ((t.1 + 1 / 2) / 2) t.2 < b from h2)).resolve_right
            (not_lt.2 (hb.2.trans h3.2.1))
        exact ⟨⟨h3.1.1, by linarith⟩, h3.2⟩
      · rintro ⟨h2, h3⟩
        have h4 : (t.1 + 1 / 2) / 2 < b := by linarith [h2.2]
        exact ⟨(min_le_left ((t.1 + 1 / 2) / 2) t.2).trans_lt h4,
          ⟨h2.1, by linarith [h2.2, hb.2]⟩, h3⟩
    rw [measureReal_def, hν, Measure.map_apply hBm measurableSet_Iio,
      highLaw_apply (hBm measurableSet_Iio), h1, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ico, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith [hb.1]), ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofNat]
    ring
  have hF0 : ∀ b ≤ 1 / 2, ν.real (Set.Iio b) = 0 := fun b hb => by
    refine le_antisymm ?_ measureReal_nonneg
    refine (measureReal_mono (Set.Iio_subset_Iio hb)).trans (le_of_eq ?_)
    rw [hF _ ⟨le_rfl, by norm_num⟩]
    norm_num
  have hF1 : ∀ b, 3 / 4 ≤ b → ν.real (Set.Iio b) = 1 := fun b hb => by
    refine le_antisymm measureReal_le_one ?_
    refine (le_of_eq ?_).trans (measureReal_mono (Set.Iio_subset_Iio hb))
    rw [hF _ ⟨by norm_num, le_rfl⟩]
    norm_num
  refine isBudgetEq_of_budgetOptimal hδ h ⟨fun a b hab => ?_, fun b => pow_nonneg
    measureReal_nonneg _, fun b => pow_le_one₀ measureReal_nonneg measureReal_le_one, ?_, hmono,
    fun x hx => by linarith [hx.1], ?_⟩
  · exact pow_le_pow_left₀ measureReal_nonneg (measureReal_mono (Set.Iio_subset_Iio hab)) _
  · simp only [← hν, hF1 1 (by norm_num), one_pow]
  · intro x hx w hw b hb
    simp only [← hν, hι, show 2 - 1 = 1 from rfl, pow_one]
    set m := min ((x + 1 / 2) / 2) w with hm
    have hm1 : m ≤ (x + 1 / 2) / 2 := min_le_left _ _
    have hm2 : m ≤ 3 / 4 := by linarith [hx.2]
    have hR : 0 ≤ ν.real (Set.Iio m) * (x - m) := by
      rcases le_or_gt m (1 / 2) with h1 | h1
      · rw [hF0 m h1, zero_mul]
      · exact mul_nonneg measureReal_nonneg (by linarith)
    rcases le_or_gt b (1 / 2) with h1 | h1
    · rwa [hF0 b h1, zero_mul]
    · rcases le_or_gt x b with h2 | h2
      · exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (by linarith)).trans hR
      · have h3 : ν.real (Set.Iio b) ≤ 4 * b - 2 := by
          rcases le_total b (3 / 4) with h4 | h4
          · exact (hF b ⟨h1.le, h4⟩).le
          · rw [hF1 b h4]; linarith
        have hm3 : 1 / 2 ≤ m := le_min (by linarith) (h1.le.trans hb.2)
        rw [hF m ⟨hm3, hm2⟩]
        refine (mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 h2.le)).trans ?_
        rcases min_choice ((x + 1 / 2) / 2) w with e | e
        · rw [← hm] at e
          rw [e]
          nlinarith [sq_nonneg ((x + 1 / 2) / 2 - b)]
        · rw [← hm] at e
          have h5 : b ≤ m := hb.2.trans e.ge
          nlinarith [mul_nonneg (sub_nonneg.2 h5)
            (show 0 ≤ (x + 1 / 2) / 2 - m + ((x + 1 / 2) / 2 - b) by linarith)]

end Krishna.Extensions
