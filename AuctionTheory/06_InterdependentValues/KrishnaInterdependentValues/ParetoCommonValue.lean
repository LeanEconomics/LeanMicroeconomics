/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.MineralRights
import KrishnaInterdependentValues.TwoBidderBeliefs

/-!
# Problem 6.4: a common value with a Pareto distribution

Krishna, *Auction Theory*, p. 103. The common value has the distribution function `1 - v⁻²` on
`[1, ∞)`, and given `V = v` two signals are drawn independently from the uniform distribution on
`[0, v]`.

* `problem_6_4_density`: the signals have the joint density `1 / (2 m⁴)` on `x₁, x₂ ≥ 0`, where
  `m = max (x₁, x₂, 1)`, and `E[V | X₁, X₂] = 4 m / 3`.
* `problem_6_4`: the printed strategy `β(x) = (2/3) max(x, 1) (1 + max(x, 1)⁻²)` is a symmetric
  equilibrium of the first-price auction; every bid is allowed as a deviation, for every signal.

The model of §6.1 does not apply directly, since a bidder's value is `4 / 3` if both signals are
`0`. All signals in `[0, 1]` bid `4 / 3`, so there are ties with positive probability; the object
is then worth `4 / 3`, and the bidders are indifferent.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-! ### The distribution of the signals -/

/-- The integral of `1 / vᵏ` over `(m, ∞)`. -/
theorem integral_inv_pow (n : ℕ) {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun v : ℝ => 1 / v ^ (n + 2)) (Set.Ioi m) ∧
      ∫ v in Set.Ioi m, 1 / v ^ (n + 2) = 1 / ((n + 1) * m ^ (n + 1)) := by
  have hn : (-((n + 2 : ℕ) : ℝ)) < -1 := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have e : ∀ v ∈ Set.Ioi m, v ^ (-((n + 2 : ℕ) : ℝ)) = 1 / v ^ (n + 2) := fun v hv => by
    rw [Real.rpow_neg (hm.trans hv).le, Real.rpow_natCast, one_div]
  refine ⟨(integrableOn_Ioi_rpow_of_lt hn hm).congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt hn hm]
  have h1 : (-((n + 2 : ℕ) : ℝ)) + 1 = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h1, Real.rpow_neg hm.le, Real.rpow_natCast]
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The Pareto density `2 / v³` on `(1, ∞)`. -/
noncomputable def paretoPdf : ℝ → ℝ := (Set.Ioi (1 : ℝ)).indicator fun v => 2 / v ^ 3

theorem measurable_paretoPdf : Measurable paretoPdf :=
  Measurable.indicator (by fun_prop) measurableSet_Ioi

theorem paretoPdf_nonneg (v : ℝ) : 0 ≤ paretoPdf v :=
  Set.indicator_nonneg (fun v hv => by
    have : (0 : ℝ) < v := one_pos.trans hv
    positivity) v

/-- The distribution of `V`. -/
noncomputable def paretoLaw : Measure ℝ := volume.withDensity fun v => ENNReal.ofReal (paretoPdf v)

theorem paretoPdf_tail {m : ℝ} (hm : 1 ≤ m) :
    ∫⁻ v in Set.Ioi m, ENNReal.ofReal (paretoPdf v) = ENNReal.ofReal (1 / m ^ 2) := by
  obtain ⟨h1, h2⟩ := integral_inv_pow 1 (one_pos.trans_le hm)
  have e : ∀ v ∈ Set.Ioi m, paretoPdf v = 2 * (1 / v ^ (1 + 2)) := fun v hv => by
    rw [paretoPdf, Set.indicator_of_mem (show v ∈ Set.Ioi (1 : ℝ) from hm.trans_lt hv)]
    ring
  have hi : IntegrableOn paretoPdf (Set.Ioi m) :=
    IntegrableOn.congr_fun (h1.const_mul 2) (fun v hv => (e v hv).symm) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall paretoPdf_nonneg),
    setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h2]
  congr 1
  norm_num
  ring

theorem isProbabilityMeasure_paretoLaw : IsProbabilityMeasure paretoLaw := ⟨by
  have e : (fun v => ENNReal.ofReal (paretoPdf v)) =
      (Set.Ioi (1 : ℝ)).indicator fun v => ENNReal.ofReal (paretoPdf v) := by
    funext v
    by_cases h : v ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, paretoPdf, Set.indicator_of_notMem h, ENNReal.ofReal_zero]
  rw [paretoLaw, withDensity_apply _ .univ, Measure.restrict_univ, e,
    lintegral_indicator measurableSet_Ioi, paretoPdf_tail le_rfl]
  simp⟩

/-- **The distribution function is `1 - v⁻²`** (Krishna, p. 103), stated as
`Prob[V > v] = v⁻²` for `v ≥ 1`. -/
theorem paretoLaw_tail {v : ℝ} (hv : 1 ≤ v) : paretoLaw (Set.Ioi v) = ENNReal.ofReal (1 / v ^ 2)
    := by
  rw [paretoLaw, withDensity_apply _ measurableSet_Ioi, paretoPdf_tail hv]

/-- The joint law of `V` and the two signals: given `V = v` the signals are independent and uniform
on `[0, v]`. -/
noncomputable def paretoJoint : Measure (ℝ × (Fin 2 → ℝ)) := proportionalLaw 2 1 paretoPdf

theorem isProbabilityMeasure_paretoJoint : IsProbabilityMeasure paretoJoint := by
  have h1 := isProbabilityMeasure_unitCubeLaw 2
  have h2 : IsProbabilityMeasure ((volume : Measure ℝ).withDensity fun v =>
      ENNReal.ofReal (paretoPdf v)) := isProbabilityMeasure_paretoLaw
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2
    inferInstance

open Classical in
/-- The joint density of the signals. -/
noncomputable def paretoDens (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 then 1 / (2 * max (max p.1 p.2) 1 ^ 4) else 0

/-- `E[V | X₁, X₂]`. -/
noncomputable def paretoValue (p : ℝ × ℝ) : ℝ := 4 / 3 * max (max p.1 p.2) 1

theorem measurable_paretoDens : Measurable paretoDens :=
  Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)) (by fun_prop) measurable_const

theorem paretoDens_nonneg (p : ℝ × ℝ) : 0 ≤ paretoDens p := by
  unfold paretoDens
  split_ifs
  · positivity
  · exact le_rfl

/-- For signals `a, b > 0` the joint density with `V` lives on `v ≥ max (a, b, 1)`. -/
theorem pareto_joint {x : Fin 2 → ℝ} (h0 : 0 < x 0) (h1 : 0 < x 1) {v : ℝ}
    (hv : v ≠ max (max (x 0) (x 1)) 1) : proportionalDensity 2 1 paretoPdf (v, x) =
      (Set.Ioi (max (max (x 0) (x 1)) 1)).indicator (fun v => 2 * (1 / v ^ (3 + 2))) v := by
  have hall : (∀ i, 0 < x i ∧ x i ≤ 1 * v) ↔ max (x 0) (x 1) ≤ v := by
    rw [max_le_iff, one_mul]
    refine ⟨fun h => ⟨(h 0).2, (h 1).2⟩, fun h i => ?_⟩
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · exact ⟨h0, h.1⟩
    · exact ⟨h1, h.2⟩
  unfold proportionalDensity
  by_cases h : v ∈ Set.Ioi (max (max (x 0) (x 1)) 1)
  · obtain ⟨h2, h3⟩ := max_lt_iff.1 (show max (max (x 0) (x 1)) 1 < v from h)
    have hv0 : (0 : ℝ) < v := one_pos.trans h3
    simp only [hall, h2.le, ↓reduceIte]
    rw [Set.indicator_of_mem h, paretoPdf, Set.indicator_of_mem (show v ∈ Set.Ioi (1 : ℝ) from h3)]
    field_simp
  · rw [Set.indicator_of_notMem h]
    split_ifs with h2
    · have h3 : v ∉ Set.Ioi (1 : ℝ) := fun h3 =>
        h (lt_of_le_of_ne (max_le (hall.1 h2) (le_of_lt h3)) hv.symm)
      simp only [paretoPdf, Set.indicator_of_notMem h3, zero_div]
    · rfl

/-- **The signals and the value of Problem 6.4** (Krishna, p. 103): the signals have the joint
density `1 / (2 m⁴)` with `m = max (x₁, x₂, 1)`, and `E[V | X₁, X₂] = 4 m / 3`. -/
theorem problem_6_4_density :
    paretoJoint.map (fun p => p.2) =
        volume.withDensity (fun x => ENNReal.ofReal (paretoDens (x 0, x 1))) ∧
      IsEffectiveValue paretoJoint (fun p => p.2) (fun p => p.1)
        fun x => paretoValue (x 0, x 1) := by
  have hP := isProbabilityMeasure_paretoJoint
  have hz : ∀ v ≤ 0, paretoPdf v = 0 := fun v hv =>
    Set.indicator_of_notMem (fun h => absurd (show (1 : ℝ) < v from h) (by linarith)) _
  have hL : paretoJoint = _ := proportionalLaw_eq 2 one_pos measurable_paretoPdf hz
  have hjm := measurable_proportionalDensity 2 1 measurable_paretoPdf
  have hj0 : ∀ p, 0 ≤ proportionalDensity 2 1 paretoPdf p := fun p => by
    unfold proportionalDensity
    split_ifs with h
    · have : 0 < 1 * p.1 := (h 0).1.trans_le (h 0).2
      exact div_nonneg (paretoPdf_nonneg _) (pow_pos this _).le
    · exact le_rfl
  have hV : Integrable (fun p : ℝ × (Fin 2 → ℝ) => p.1) paretoJoint := by
    have h1 := isProbabilityMeasure_unitCubeLaw 2
    have h2 : IsProbabilityMeasure ((volume : Measure ℝ).withDensity fun v =>
        ENNReal.ofReal (paretoPdf v)) := isProbabilityMeasure_paretoLaw
    refine (integrable_map_measure measurable_fst.aestronglyMeasurable
      (Measurable.aemeasurable (by fun_prop))).2 ?_
    have h3 : Integrable (fun v : ℝ => v) ((volume : Measure ℝ).withDensity fun v =>
        ENNReal.ofReal (paretoPdf v)) := by
      refine (integrable_withDensity_ofReal_iff measurable_paretoPdf paretoPdf_nonneg _).2 ?_
      have h4 := IntegrableOn.integrable_indicator ((integral_inv_pow 0 one_pos).1.const_mul 2)
        (measurableSet_Ioi (a := (1 : ℝ)))
      refine h4.congr (.of_forall fun v => ?_)
      simp only [paretoPdf]
      by_cases h : v ∈ Set.Ioi (1 : ℝ)
      · have hv0 : v ≠ 0 := (one_pos.trans h).ne'
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        field_simp
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    exact h3.comp_fst _
  have hae : ∀ᵐ x : Fin 2 → ℝ, x 0 ≠ 0 ∧ x 1 ≠ 0 := by
    have h : ∀ i : Fin 2, ∀ᵐ x : Fin 2 → ℝ, x i ≠ 0 := fun i =>
      (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 2 => (volume : Measure ℝ)) i).ae
        (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : ℝ)))
    filter_upwards [h 0, h 1] with x a b using ⟨a, b⟩
  have hvae : ∀ c : ℝ, ∀ᵐ v : ℝ, v ≠ c := fun c =>
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) c)
  have hneg : ∀ x : Fin 2 → ℝ, ¬ (0 ≤ x 0 ∧ 0 ≤ x 1) → ∀ v,
      proportionalDensity 2 1 paretoPdf (v, x) = 0 := fun x hx v => by
    unfold proportionalDensity
    split_ifs with h
    · exact absurd ⟨(h 0).1.le, (h 1).1.le⟩ hx
    · rfl
  have hm : ∀ x : Fin 2 → ℝ, 0 < max (max (x 0) (x 1)) 1 := fun x =>
    one_pos.trans_le (le_max_right _ _)
  refine bayes_effectiveValue hjm hj0 hL hV (measurable_paretoDens.comp measurable_pairOf)
    ?_ (hae.mono fun x hx => ?_) (hae.mono fun x hx => ?_)
  · unfold paretoValue; fun_prop
  · by_cases h : 0 ≤ x 0 ∧ 0 ≤ x 1
    · have h0 := lt_of_le_of_ne h.1 hx.1.symm
      have h1 := lt_of_le_of_ne h.2 hx.2.symm
      rw [integral_congr_ae ((hvae _).mono fun v hv => pareto_joint h0 h1 hv),
        integral_indicator measurableSet_Ioi, integral_const_mul, (integral_inv_pow 3 (hm x)).2]
      have := (hm x).ne'
      simp only [paretoDens, h, and_self, ↓reduceIte]
      push_cast
      field_simp
      norm_num
    · simp only [hneg x h, integral_zero, paretoDens, h, ↓reduceIte]
  · by_cases h : 0 ≤ x 0 ∧ 0 ≤ x 1
    · have h0 := lt_of_le_of_ne h.1 hx.1.symm
      have h1 := lt_of_le_of_ne h.2 hx.2.symm
      have e : ∀ᵐ v : ℝ, v * proportionalDensity 2 1 paretoPdf (v, x) =
          (Set.Ioi (max (max (x 0) (x 1)) 1)).indicator (fun v => 2 * (1 / v ^ (2 + 2))) v :=
        (hvae _).mono fun v hv => by
          rw [pareto_joint h0 h1 hv]
          by_cases h2 : v ∈ Set.Ioi (max (max (x 0) (x 1)) 1)
          · have : v ≠ 0 := ((hm x).trans h2).ne'
            rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2]
            field_simp
            ring
          · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2, mul_zero]
      rw [integral_congr_ae e, integral_indicator measurableSet_Ioi, integral_const_mul,
        (integral_inv_pow 2 (hm x)).2]
      have := (hm x).ne'
      simp only [paretoDens, paretoValue, h, and_self, ↓reduceIte]
      push_cast
      field_simp
      norm_num
    · simp only [hneg x h, mul_zero, integral_zero, paretoDens, h, ↓reduceIte]

theorem paretoPair : PairDensity paretoDens where
  meas := measurable_paretoDens
  nonneg := paretoDens_nonneg
  one := by
    have hP := isProbabilityMeasure_paretoJoint
    have h1 : IsProbabilityMeasure (paretoJoint.map fun p => p.2) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    rw [problem_6_4_density.1] at h1
    have h2 := h1.measure_univ
    rw [withDensity_apply _ .univ, Measure.restrict_univ] at h2
    have h3 : ∫ x : Fin 2 → ℝ, paretoDens (x 0, x 1) = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => paretoDens_nonneg _)
        (measurable_paretoDens.comp measurable_pairOf).aestronglyMeasurable, h2]
      rfl
    rw [← h3]
    exact ((volume_preserving_finTwoArrow ℝ).integral_comp
      (MeasurableEquiv.finTwoArrow).measurableEmbedding paretoDens).symm
  symm a b := by simp only [paretoDens, max_comm, and_comm]

/-! ### The equilibrium -/

/-- **The strategy of Problem 6.4**, as printed. -/
noncomputable def paretoBid (x : ℝ) : ℝ := 2 / 3 * max x 1 * (1 + (max x 1)⁻¹ ^ 2)

/-- The first-price auction of Problem 6.4, in which a bidder uses `E[V | X₁, X₂]` as his value. -/
noncomputable def paretoGame : IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  pairGame paretoPair paretoValue

theorem integral_nonneg_signals {t : ℝ} (ht : 0 ≤ t) (g : ℝ → ℝ) :
    ∫ s, g s * paretoDens (t, s) =
      ∫ s in Set.Ioi 0, g s * (1 / (2 * max s (max t 1) ^ 4)) := by
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (.of_forall fun s => ?_)
  by_cases h : 0 ≤ s
  · rw [Set.indicator_of_mem (show s ∈ Set.Ici (0 : ℝ) from h)]
    simp only [paretoDens, ht, h, and_self, ↓reduceIte]
    rw [max_comm t s, max_assoc]
  · rw [Set.indicator_of_notMem (show s ∉ Set.Ici (0 : ℝ) from h)]
    simp only [paretoDens, h, and_false, ↓reduceIte, mul_zero]

/-- An integral over the rival's signals below `z`, for `z ≥ T`. -/
theorem pareto_integral {T : ℝ} (hT : 1 ≤ T) (b : ℝ) {z : ℝ} (hz : T ≤ z) :
    IntervalIntegrable (fun s => (4 / 3 * max s T - b) * (1 / (2 * max s T ^ 4))) volume 0 z ∧
      ∫ s in (0 : ℝ)..z, (4 / 3 * max s T - b) * (1 / (2 * max s T ^ 4)) =
        T * ((4 / 3 * T - b) * (1 / (2 * T ^ 4))) +
          ((-(1 / (3 * z ^ 2)) + b / (6 * z ^ 3)) - (-(1 / (3 * T ^ 2)) + b / (6 * T ^ 3))) := by
  have hT0 : 0 < T := one_pos.trans_le hT
  have hc : Continuous fun s : ℝ => (4 / 3 * max s T - b) * (1 / (2 * max s T ^ 4)) := by
    refine Continuous.mul (by fun_prop) (continuous_const.div (by fun_prop) fun s => ?_)
    have : 0 < max s T := hT0.trans_le (le_max_right _ _)
    positivity
  refine ⟨hc.intervalIntegrable _ _, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 T)
    (hc.intervalIntegrable T z)]
  congr 1
  · have e : ∀ s ∈ Set.uIcc 0 T, (4 / 3 * max s T - b) * (1 / (2 * max s T ^ 4)) =
        (4 / 3 * T - b) * (1 / (2 * T ^ 4)) := fun s hs => by
      rw [Set.uIcc_of_le hT0.le] at hs
      rw [max_eq_right hs.2]
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  · refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ =>
      -(1 / (3 * s ^ 2)) + b / (6 * s ^ 3)) (fun s hs => ?_) (hc.intervalIntegrable _ _)
    rw [Set.uIcc_of_le hz] at hs
    have hs0 : s ≠ 0 := (hT0.trans_le hs.1).ne'
    rw [max_eq_left hs.1]
    have d1 := (((hasDerivAt_pow 2 s).const_mul 3).fun_inv (by positivity)).neg
    have d2 := (((hasDerivAt_pow 3 s).const_mul 6).fun_inv (by positivity)).const_mul b
    have d3 := d1.add d2
    refine HasDerivAt.congr_deriv (f := fun s : ℝ => -(1 / (3 * s ^ 2)) + b / (6 * s ^ 3))
      (d3.congr_of_eventuallyEq (.of_forall fun x => ?_)) ?_
    · simp only [Pi.add_apply, Pi.neg_apply, div_eq_mul_inv, one_mul]
    · field_simp
      ring

theorem pareto_mass {t : ℝ} (ht : 0 ≤ t) :
    ∫ s, paretoDens (t, s) = 2 / (3 * max t 1 ^ 3) := by
  have h := integral_nonneg_signals ht fun _ => 1
  simp only [one_mul] at h
  have hT : 1 ≤ max t 1 := le_max_right _ _
  set T := max t 1
  have hT0 : 0 < T := one_pos.trans_le hT
  obtain ⟨h1, h2⟩ := integral_inv_pow 2 hT0
  rw [h, ← Set.Ioc_union_Ioi_eq_Ioi hT0.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi, setIntegral_congr_fun (g := fun _ => 1 / (2 * T ^ 4)) measurableSet_Ioc
      fun s hs => by simp only [max_eq_right hs.2],
    setIntegral_congr_fun (g := fun s => 1 / 2 * (1 / s ^ (2 + 2))) measurableSet_Ioi
      fun s hs => by
        have hs' : T < s := hs
        have : s ≠ 0 := (hT0.trans hs').ne'
        simp only [max_eq_left hs'.le]
        field_simp, integral_const_mul, h2]
  · simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
      Real.volume_real_Ioc_of_le hT0.le, smul_eq_mul]
    push_cast
    field_simp
    ring
  · refine (integrableOn_const (C := 1 / (2 * T ^ 4)) (by simp)).congr_fun
      (fun s hs => ?_) measurableSet_Ioc
    simp only [max_eq_right hs.2]
  · refine IntegrableOn.congr_fun (h1.const_mul (1 / 2)) (fun s hs => ?_) measurableSet_Ioi
    have hs' : T < s := hs
    have : s ≠ 0 := (hT0.trans hs').ne'
    simp only [max_eq_left hs'.le]
    field_simp

theorem paretoGame_interim (β : ℝ → ℝ) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) :
    paretoGame.interim (fun _ => β) i t b = 3 * max t 1 ^ 3 / 2 *
      ∫ s in Set.Ioi 0, winShare b (β s) *
        ((4 / 3 * max s (max t 1) - b) * (1 / (2 * max s (max t 1) ^ 4))) := by
  have hm := pareto_mass ht
  have hT0 : 0 < max t 1 := one_pos.trans_le (le_max_right _ _)
  refine (pairGame_interim paretoPair _ _ i (by rw [hm]; positivity) b).trans ?_
  rw [hm]
  have e : ∀ s, winShare b (β s) * (paretoValue (t, s) - b) *
      (paretoDens (t, s) / (2 / (3 * max t 1 ^ 3))) = 3 * max t 1 ^ 3 / 2 *
        (winShare b (β s) * (4 / 3 * max s (max t 1) - b) * paretoDens (t, s)) := fun s => by
    rw [paretoValue, max_comm t s, max_assoc]
    field_simp
  simp only [e]
  rw [integral_const_mul, integral_nonneg_signals ht]
  simp only [mul_assoc]

theorem paretoBid_eq (x : ℝ) : paretoBid x = 2 / 3 * (max x 1 + 1 / max x 1) := by
  have : max x 1 ≠ 0 := (one_pos.trans_le (le_max_right x 1)).ne'
  unfold paretoBid
  field_simp

theorem pareto_sum_lt {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : a + 1 / a < b + 1 / b := by
  have h0 : 0 < a := one_pos.trans_le ha
  have h1 : 0 < b := h0.trans hab
  have h2 : b + 1 / b - (a + 1 / a) = (b - a) * (a * b - 1) / (a * b) := by field_simp; ring
  have h3 : 0 < (b - a) * (a * b - 1) / (a * b) :=
    div_pos (mul_pos (by linarith) (by nlinarith)) (mul_pos h0 h1)
  linarith

/-- A bid of the form `β(z)` with `z > 1` wins against the signals below `z`. -/
theorem paretoGame_interim_bid (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) {z : ℝ} (hz : 1 < z) :
    paretoGame.interim (fun _ => paretoBid) i t (2 / 3 * (z + 1 / z)) = 3 * max t 1 ^ 3 / 2 *
      ∫ s in (0 : ℝ)..z, (4 / 3 * max s (max t 1) - 2 / 3 * (z + 1 / z)) *
        (1 / (2 * max s (max t 1) ^ 4)) := by
  have hz0 : 0 < z := one_pos.trans hz
  rw [paretoGame_interim _ i ht, intervalIntegral.integral_of_le hz0.le,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) z)] with s hs
  by_cases h0 : 0 < s
  · rw [Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from h0), paretoBid_eq]
    rcases lt_or_gt_of_ne hs with h1 | h1
    · rw [Set.indicator_of_mem (show s ∈ Set.Ioc 0 z from ⟨h0, h1.le⟩),
        winShare_of_lt (by positivity), one_mul]
      have := pareto_sum_lt (le_max_right s 1) (max_lt h1 hz)
      linarith
    · rw [Set.indicator_of_notMem (show s ∉ Set.Ioc 0 z from fun h => absurd h.2 (not_le.2 h1)),
        winShare_of_gt, zero_mul]
      rw [max_eq_left (hz.trans h1).le]
      have := pareto_sum_lt hz.le h1
      linarith
  · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi (0 : ℝ) from h0),
      Set.indicator_of_notMem (show s ∉ Set.Ioc 0 z from fun h => h0 h.1)]

/-- The profit from the bid `4 / 3` of the signals in `[0, 1]`, which ties with all of them. -/
theorem paretoGame_interim_tie (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    paretoGame.interim (fun _ => paretoBid) i t (4 / 3) = 1 / 2 * (1 - 1 / max t 1) := by
  have hT : 1 ≤ max t 1 := le_max_right _ _
  rw [paretoGame_interim _ i ht]
  set T := max t 1
  have hT0 : 0 < T := one_pos.trans_le hT
  have e : ∫ s in Set.Ioi 0, winShare (4 / 3) (paretoBid s) *
      ((4 / 3 * max s T - 4 / 3) * (1 / (2 * max s T ^ 4))) =
        ∫ s in Set.Ioc (0 : ℝ) 1, 1 / 2 * ((4 / 3 * T - 4 / 3) * (1 / (2 * T ^ 4))) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun s => ?_)
    by_cases h0 : 0 < s
    · rw [Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from h0), paretoBid_eq]
      rcases le_or_gt s 1 with h1 | h1
      · rw [Set.indicator_of_mem (show s ∈ Set.Ioc (0 : ℝ) 1 from ⟨h0, h1⟩), max_eq_right h1,
          max_eq_right (h1.trans hT), show 2 / 3 * (1 + 1 / 1 : ℝ) = 4 / 3 by norm_num,
          winShare_self (by norm_num)]
      · rw [Set.indicator_of_notMem (show s ∉ Set.Ioc (0 : ℝ) 1 from
          fun h => absurd h.2 (not_le.2 h1)), winShare_of_gt, zero_mul]
        rw [max_eq_left h1.le]
        have := pareto_sum_lt le_rfl h1
        linarith
    · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi (0 : ℝ) from h0),
        Set.indicator_of_notMem (show s ∉ Set.Ioc (0 : ℝ) 1 from fun h => h0 h.1)]
  rw [e]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
    Real.volume_real_Ioc_of_le zero_le_one, smul_eq_mul]
  field_simp
  ring

/-- **The equilibrium profit** is `(T - 1/T) / 2` with `T = max (t, 1)`. -/
theorem paretoGame_profit (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    paretoGame.interim (fun _ => paretoBid) i t (paretoBid t) = 1 / 2 * (max t 1 - 1 / max t 1) :=
        by
  rcases le_or_gt t 1 with h | h
  · have h1 : paretoBid t = 4 / 3 := by rw [paretoBid_eq, max_eq_right h]; norm_num
    rw [h1, paretoGame_interim_tie i ht, max_eq_right h]
  · rw [paretoBid_eq, max_eq_left h.le, paretoGame_interim_bid i ht h, max_eq_left h.le,
      (pareto_integral h.le _ le_rfl).2]
    have : t ≠ 0 := (one_pos.trans h).ne'
    field_simp
    ring

/-- **Problem 6.4** (Krishna, p. 103): the strategy
`β(x) = (2/3) max(x, 1) (1 + max(x, 1)⁻²)` is a symmetric equilibrium of the first-price auction: at
every signal `x ≥ 0` the bid `β(x)` is optimal among all bids. -/
theorem problem_6_4 : paretoGame.IsBNEOn (fun _ => Set.Ici 0) fun _ => paretoBid := by
  intro i t ht b
  simp only [Set.mem_Ici] at ht
  change _ ≤ paretoGame.interim (fun _ => paretoBid) i t (paretoBid t)
  rw [paretoGame_profit i ht]
  have hT : 1 ≤ max t 1 := le_max_right _ _
  have hT0 : 0 < max t 1 := one_pos.trans_le hT
  have hT1 : 1 / max t 1 ≤ 1 := (div_le_one hT0).2 hT
  rcases lt_trichotomy b (4 / 3) with hb | rfl | hb
  · have h0 : ∀ s, winShare b (paretoBid s) = 0 := fun s => winShare_of_gt (hb.trans_le (by
      rw [paretoBid_eq]
      rcases (le_max_right s 1).eq_or_lt with h1 | h1
      · rw [← h1]; norm_num
      · have := pareto_sum_lt le_rfl h1
        linarith))
    rw [paretoGame_interim _ i ht]
    simp only [h0, zero_mul, integral_zero, mul_zero]
    linarith
  · rw [paretoGame_interim_tie i ht]; linarith
  · obtain ⟨z, hz, rfl⟩ : ∃ z, 1 < z ∧ b = 2 / 3 * (z + 1 / z) := by
      have h1 : 0 < (3 * b / 2) ^ 2 - 4 := by nlinarith
      have h2 := Real.sq_sqrt h1.le
      have h3 := Real.sqrt_pos.2 h1
      refine ⟨(3 * b / 2 + √((3 * b / 2) ^ 2 - 4)) / 2, by linarith, ?_⟩
      set q := √((3 * b / 2) ^ 2 - 4)
      have h4 : (3 * b / 2 + q) / 2 ≠ 0 := by
        have : 0 < (3 * b / 2 + q) / 2 := by linarith
        exact this.ne'
      have h5 : ((3 * b / 2 + q) / 2) ^ 2 + 1 = 3 * b / 2 * ((3 * b / 2 + q) / 2) := by nlinarith
      set z := (3 * b / 2 + q) / 2
      field_simp
      linarith
    have hz0 : 0 < z := one_pos.trans hz
    rw [paretoGame_interim_bid i ht hz]
    set T := max t 1
    rcases le_total z T with h | h
    · have e : ∀ s ∈ Set.uIcc 0 z, (4 / 3 * max s T - 2 / 3 * (z + 1 / z)) *
          (1 / (2 * max s T ^ 4)) = (4 / 3 * T - 2 / 3 * (z + 1 / z)) * (1 / (2 * T ^ 4)) :=
        fun s hs => by
          rw [Set.uIcc_of_le hz0.le] at hs
          rw [max_eq_right (hs.2.trans h)]
      rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have h6 : 1 / 2 * (T - 1 / T) - 3 * T ^ 3 / 2 *
          (z * ((4 / 3 * T - 2 / 3 * (z + 1 / z)) * (1 / (2 * T ^ 4)))) =
            (T - z) ^ 2 / (2 * T) := by
        field_simp
        ring
      have h7 : 0 ≤ (T - z) ^ 2 / (2 * T) := by positivity
      linarith
    · rw [(pareto_integral hT _ h).2]
      have h6 : 1 / 2 * (T - 1 / T) - 3 * T ^ 3 / 2 *
          (T * ((4 / 3 * T - 2 / 3 * (z + 1 / z)) * (1 / (2 * T ^ 4))) +
            ((-(1 / (3 * z ^ 2)) + 2 / 3 * (z + 1 / z) / (6 * z ^ 3)) -
              (-(1 / (3 * T ^ 2)) + 2 / 3 * (z + 1 / z) / (6 * T ^ 3)))) =
            (z - T) ^ 2 * (2 * T * z ^ 2 * (2 * z + T) - (3 * z ^ 2 + 2 * z * T + T ^ 2)) /
              (6 * T * z ^ 4) := by
        field_simp
        ring
      have h7 : 0 ≤ 2 * T * z ^ 2 * (2 * z + T) - (3 * z ^ 2 + 2 * z * T + T ^ 2) := by
        have a1 : 1 ≤ T * z := by nlinarith
        have a2 : z ^ 2 ≤ z ^ 2 * (T * z) := le_mul_of_one_le_right (sq_nonneg z) a1
        have a3 : z ^ 2 ≤ z ^ 2 * T ^ 2 :=
          le_mul_of_one_le_right (sq_nonneg z) (by nlinarith)
        nlinarith
      have h8 : 0 ≤ (z - T) ^ 2 * (2 * T * z ^ 2 * (2 * z + T) -
          (3 * z ^ 2 + 2 * z * T + T ^ 2)) / (6 * T * z ^ 4) :=
        div_nonneg (mul_nonneg (sq_nonneg _) h7) (by positivity)
      linarith

end Krishna.InterdependentValues
