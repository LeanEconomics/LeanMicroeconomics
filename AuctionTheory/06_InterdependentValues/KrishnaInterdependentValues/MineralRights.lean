/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.GeneralValues
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The mineral rights model: Bayes' rule and proportional signals

Tools for Example 6.1 and Problem 6.4 of Krishna, *Auction Theory* (pp. 90-91 and 103), where the
object has a common value `V` and, given `V = v`, the signals are independent and uniform on
`[0, c v]`.

* `bayes_effectiveValue`: if `(V, X)` has a joint density `j(v, x)`, then `X` has the density
  `f(x) = ∫ j(v, x) dv`, and `E[V | X = x] = ∫ v j(v, x) dv / f(x)`.
* `proportionalLaw`: the joint law of `V` and `X_i = c V U_i`, with `U_i` independent and uniform on
  `[0, 1]`, which is the same as independent uniform signals on `[0, c v]` given `V = v`.
* `proportionalLaw_eq`: its density is `h(v) / (c v)ⁿ` for `0 < x_i ≤ c v`, where `h` is the density
  of `V`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations

/-! ### Bayes' rule -/

/-- **Bayes' rule for a common value.** Let `(V, X)` have the joint density `j` with respect to
`dv ν(dx)`, and let `V` have a finite mean. If `f(x) = ∫ j(v, x) dv` and
`u(x) f(x) = ∫ v j(v, x) dv` for almost every `x`, then the signals `X` have the density `f`, and
`u(X) = E[V | X]`. -/
theorem bayes_effectiveValue {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    {P : Measure (ℝ × E)} [IsProbabilityMeasure P] {j : ℝ × E → ℝ} (hj : Measurable j)
    (hj0 : ∀ p, 0 ≤ j p)
    (hP : P = ((volume : Measure ℝ).prod ν).withDensity fun p => ENNReal.ofReal (j p))
    (hV : Integrable (fun p => p.1) P) {f u : E → ℝ} (hf : Measurable f) (hu : Measurable u)
    (hfj : ∀ᵐ x ∂ν, f x = ∫ v, j (v, x)) (huj : ∀ᵐ x ∂ν, u x * f x = ∫ v, v * j (v, x)) :
    P.map (fun p => p.2) = ν.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      IsEffectiveValue P (fun p => p.2) (fun p => p.1) u := by
  have hjE : Measurable fun p => ENNReal.ofReal (j p) := hj.ennreal_ofReal
  have hji : Integrable j ((volume : Measure ℝ).prod ν) := by
    have h1 : Integrable (fun _ : ℝ × E => (1 : ℝ)) P := integrable_const _
    rw [hP, integrable_withDensity_ofReal_iff hj hj0] at h1
    simpa using h1
  have hf0 : ∀ᵐ x ∂ν, 0 ≤ f x := hfj.mono fun x hx => by
    rw [hx]; exact integral_nonneg fun _ => hj0 _
  have hmap : P.map (fun p => p.2) = ν.withDensity fun x => ENNReal.ofReal (f x) := by
    refine Measure.ext_of_lintegral _ fun G hG => ?_
    have hGs : Measurable fun p : ℝ × E => G p.2 := hG.comp measurable_snd
    rw [lintegral_map hG measurable_snd, hP,
      lintegral_withDensity_eq_lintegral_mul _ hjE hGs,
      lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hG,
      lintegral_prod_symm' _ (hjE.mul hGs)]
    refine lintegral_congr_ae ?_
    filter_upwards [hfj, hji.prod_left_ae] with x hx hi
    simp only [Pi.mul_apply]
    have hjx : Measurable fun v => ENNReal.ofReal (j (v, x)) := hjE.comp measurable_prodMk_right
    rw [lintegral_mul_const _ hjx, hx,
      ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => hj0 _)]
  refine ⟨hmap, hu, ?_⟩
  have hVj : Integrable (fun p : ℝ × E => p.1 * j p) ((volume : Measure ℝ).prod ν) := by
    rwa [hP, integrable_withDensity_ofReal_iff hj hj0] at hV
  have hif : ∀ g : E → ℝ, Integrable g (P.map fun p => p.2) ↔
      Integrable (fun x => g x * f x) ν := fun g => by
    have h1 : (fun x => ENNReal.ofReal (f x)) =ᵐ[ν] fun x => ENNReal.ofReal (max (f x) 0) :=
      hf0.mono fun x hx => by simp only [max_eq_left hx]
    rw [hmap, withDensity_congr_ae h1, integrable_withDensity_ofReal_iff (hf.max measurable_const)
      fun _ => le_max_right _ _]
    exact integrable_congr (hf0.mono fun x hx => by simp only [max_eq_left hx])
  have hint : ∀ g : E → ℝ, ∫ x, g x ∂(P.map fun p => p.2) = ∫ x, g x * f x ∂ν := fun g => by
    have h1 : (fun x => ENNReal.ofReal (f x)) =ᵐ[ν] fun x => ENNReal.ofReal (max (f x) 0) :=
      hf0.mono fun x hx => by simp only [max_eq_left hx]
    rw [hmap, withDensity_congr_ae h1, integral_withDensity_ofReal_eq (hf.max measurable_const)
      fun _ => le_max_right _ _]
    exact integral_congr_ae (hf0.mono fun x hx => by simp only [max_eq_left hx])
  have hui : Integrable (fun x => u x * f x) ν :=
    hVj.integral_prod_right.congr (huj.mono fun x hx => hx.symm)
  have hum : Integrable u (P.map fun p => p.2) := (hif u).2 hui
  have hui' : Integrable (fun p : ℝ × E => u p.2) P := hum.comp_measurable measurable_snd
  refine ae_eq_condExp_of_forall_setIntegral_eq measurable_snd.comap_le hV
    (fun s _ _ => hui'.integrableOn) (fun s hs _ => ?_)
    (hu.comp (comap_measurable _)).aestronglyMeasurable
  obtain ⟨A, hA, rfl⟩ := hs
  have e1 : ∫ p in (fun p : ℝ × E => p.2) ⁻¹' A, u p.2 ∂P = ∫ x, A.indicator u x * f x ∂ν := by
    rw [← hint, integral_map measurable_snd.aemeasurable (hu.indicator hA).aestronglyMeasurable,
      ← integral_indicator (measurable_snd hA)]
    rfl
  have e2 : ∫ p in (fun p : ℝ × E => p.2) ⁻¹' A, p.1 ∂P =
      ∫ p, A.indicator (fun _ => (1 : ℝ)) p.2 * (p.1 * j p) ∂((volume : Measure ℝ).prod ν) := by
    rw [← integral_indicator (measurable_snd hA), hP, integral_withDensity_ofReal_eq hj hj0]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : p.2 ∈ A
    · simp only [Set.indicator_of_mem h, one_mul,
        Set.indicator_of_mem (show p ∈ (fun p : ℝ × E => p.2) ⁻¹' A from h)]
    · simp only [Set.indicator_of_notMem h, zero_mul,
        Set.indicator_of_notMem (show p ∉ (fun p : ℝ × E => p.2) ⁻¹' A from h)]
  have hi2 : Integrable (fun p : ℝ × E => A.indicator (fun _ => (1 : ℝ)) p.2 * (p.1 * j p))
      ((volume : Measure ℝ).prod ν) :=
    hVj.bdd_mul (c := 1) ((measurable_const.indicator hA).comp measurable_snd).aestronglyMeasurable
      (.of_forall fun p => by
        by_cases h : p.2 ∈ A
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h])
  rw [e1, e2, integral_prod_symm _ hi2]
  refine integral_congr_ae (huj.mono fun x hx => ?_)
  simp only
  rw [integral_const_mul, ← hx]
  by_cases h : x ∈ A
  · simp only [Set.indicator_of_mem h, one_mul]
  · simp only [Set.indicator_of_notMem h, zero_mul]

/-! ### Proportional signals -/

/-- `n` independent draws from the uniform distribution on `[0, 1]`. -/
noncomputable def unitCubeLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => (volume : Measure ℝ).restrict (Set.Icc 0 1)

theorem isProbabilityMeasure_unitCubeLaw (n : ℕ) : IsProbabilityMeasure (unitCubeLaw n) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := ⟨by simp⟩
  unfold unitCubeLaw; infer_instance

/-- **The joint law of `V` and the signals**: `V` has the density `h`, and `X_i = c V U_i` with
`U_1, ..., U_n` independent and uniform on `[0, 1]`. Given `V = v` the signals are independent and
uniform on `[0, c v]`. -/
noncomputable def proportionalLaw (n : ℕ) (c : ℝ) (h : ℝ → ℝ) : Measure (ℝ × (Fin n → ℝ)) :=
  ((volume.withDensity fun v => ENNReal.ofReal (h v)).prod (unitCubeLaw n)).map
    fun p => (p.1, fun i => c * p.1 * p.2 i)

open Classical in
/-- The joint density of `V` and the signals: `h(v) / (c v)ⁿ` if `0 < x_i ≤ c v` for all `i`. -/
noncomputable def proportionalDensity (n : ℕ) (c : ℝ) (h : ℝ → ℝ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  if ∀ i, 0 < p.2 i ∧ p.2 i ≤ c * p.1 then h p.1 / (c * p.1) ^ n else 0

theorem measurable_proportionalDensity (n : ℕ) (c : ℝ) {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (proportionalDensity n c h) := by
  refine Measurable.ite ?_ ?_ measurable_const
  · have : {p : ℝ × (Fin n → ℝ) | ∀ i, 0 < p.2 i ∧ p.2 i ≤ c * p.1} =
        ⋂ i, {p | 0 < p.2 i} ∩ {p | p.2 i ≤ c * p.1} := by ext p; simp
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    exact (measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd)).inter
      (measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
        (measurable_const.mul measurable_fst))
  · exact (hh.comp measurable_fst).div ((measurable_const.mul measurable_fst).pow_const _)

/-- **The joint density of `(V, X)`** (Krishna, p. 90, there `1 / (8 v³)` for three signals that are
uniform on `[0, 2 v]`). -/
theorem proportionalLaw_eq (n : ℕ) {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ} (hh : Measurable h)
    (hz : ∀ v ≤ 0, h v = 0) : proportionalLaw n c h =
      ((volume : Measure ℝ).prod volume).withDensity fun p =>
        ENNReal.ofReal (proportionalDensity n c h p) := by
  have := isProbabilityMeasure_unitCubeLaw n
  have hm : Measurable fun p : ℝ × (Fin n → ℝ) => (p.1, fun i => c * p.1 * p.2 i) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
      (measurable_const.mul measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd))
  have hU : unitCubeLaw n = (volume : Measure (Fin n → ℝ)).restrict
      (Set.univ.pi fun _ => Set.Ioc 0 1) := by
    rw [unitCubeLaw, volume_pi, Measure.restrict_pi_pi, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hbox : MeasurableSet (Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hd := (measurable_proportionalDensity n c hh).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  have hGm : Measurable fun p : ℝ × (Fin n → ℝ) => G (p.1, fun i => c * p.1 * p.2 i) := hG.comp hm
  rw [proportionalLaw, lintegral_map hG hm, lintegral_prod _ hGm.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hh.ennreal_ofReal.aemeasurable
      hGm.lintegral_prod_right'.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hd hG, lintegral_prod _ (hd.mul hG).aemeasurable]
  refine lintegral_congr fun v => ?_
  simp only [Pi.mul_apply]
  rcases le_or_gt v 0 with hv | hv
  · simp only [proportionalDensity, hz v hv, ENNReal.ofReal_zero, zero_mul, zero_div, ite_self,
      lintegral_zero]
  have hcv : 0 < c * v := mul_pos hc hv
  have hGv : Measurable fun x : Fin n → ℝ => G (v, x) := hG.comp measurable_prodMk_left
  -- change of variables `x = c v u`
  have hdv : Measurable fun x : Fin n → ℝ =>
      ENNReal.ofReal (proportionalDensity n c h (v, x)) * G (v, x) :=
    (hd.comp measurable_prodMk_left).mul hGv
  have hs := Measure.map_addHaar_smul (volume : Measure (Fin n → ℝ)) hcv.ne'
  have e1 : ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (proportionalDensity n c h (v, x)) * G (v, x) =
      ENNReal.ofReal ((c * v) ^ n) * ∫⁻ y : Fin n → ℝ,
        ENNReal.ofReal (proportionalDensity n c h (v, (c * v) • y)) * G (v, (c * v) • y) := by
    rw [← lintegral_map hdv (measurable_const_smul (c * v)), hs, lintegral_smul_measure,
      Module.finrank_fin_fun, abs_of_pos (inv_pos.2 (pow_pos hcv n)), smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_pos hcv n).le, mul_inv_cancel₀ (pow_pos hcv n).ne',
      ENNReal.ofReal_one, one_mul]
  rw [e1, hU, ← lintegral_indicator hbox, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  have hiff : (∀ i, 0 < ((c * v) • y) i ∧ ((c * v) • y) i ≤ c * v) ↔
      y ∈ Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, Set.mem_univ_pi, Set.mem_Ioc]
    refine forall_congr' fun i => ?_
    rw [mul_pos_iff_of_pos_left hcv, mul_le_iff_le_one_right hcv]
  by_cases hy : y ∈ Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1
  · have e2 : proportionalDensity n c h (v, (c * v) • y) = h v / (c * v) ^ n := ite_eq_left
      (hiff.2 hy)
    rw [Set.indicator_of_mem hy, e2, ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hcv n).le,
      mul_div_cancel₀ _ (pow_pos hcv n).ne']
    rfl
  · have : ¬ ∀ i, 0 < ((c * v) • y) i ∧ ((c * v) • y) i ≤ c * v := fun h => hy (hiff.1 h)
    simp only [Set.indicator_of_notMem hy, proportionalDensity, this, ↓reduceIte,
      ENNReal.ofReal_zero, zero_mul, mul_zero]

end Krishna.InterdependentValues
