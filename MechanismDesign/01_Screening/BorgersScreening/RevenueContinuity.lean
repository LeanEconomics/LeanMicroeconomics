/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersScreening.MonotoneCompactness
import BorgersScreening.SellerRevenue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Continuity of expected revenue in the allocation

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 2.2 (p. 16). The text says
that the seller's objective, the expected value of (2.15), is a continuous linear function of `q`
for the `L¹`-norm of Lebesgue measure on `[lo, hi]`.

* `claim_2_2_revenue_continuous`: it is continuous on the set `M` of increasing allocations with
  values in `[0, 1]`. This is what the argument in the book needs.
* `claim_2_2_revenue_bounded_density`: it is a bounded linear functional on all integrable functions
  if the density is bounded.
* `claim_2_2_revenue_continuous_printed_false`: it is not continuous on the space of all bounded
  functions in general. The density `1 / (2 √(1 - θ))` on `[0, 1]` is a counterexample.
-/

namespace Borgers.Screening

open MeasureTheory Filter Topology MWG.MechanismDesign

/-- **Continuity of revenue on `M`** (Börgers, p. 16). If the allocations `Q n ∈ M` converge to
`q ∈ M` in the `L¹`-norm of Lebesgue measure on `[lo, hi]`, then expected revenue converges. The
density of types need not be bounded. -/
theorem claim_2_2_revenue_continuous (D : TypeDensity) (h0 : 0 ≤ D.lo) {Q : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hQ : ∀ n, Q n ∈ IncreasingRules D.lo D.hi) (hq : q ∈ IncreasingRules D.lo D.hi)
    (hlim : Tendsto (fun n => ∫ θ in Set.Icc D.lo D.hi, |Q n θ - q θ|) atTop (𝓝 0)) :
    Tendsto (fun n => ruleRevenue D.measure D.lo (Q n)) atTop
      (𝓝 (ruleRevenue D.measure D.lo q)) := by
  have hP := D.isProbabilityMeasure
  have hle := D.lo_lt_hi.le
  have hm := D.measure_compl_Icc
  set r : Measure ℝ := volume.restrict (Set.Icc D.lo D.hi) with hr
  have hrc : r (Set.Icc D.lo D.hi)ᶜ = 0 := by
    rw [hr, Measure.restrict_apply measurableSet_Icc.compl]; simp
  have hac : D.measure ≪ r := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
    have h1 : D.measure (s ∩ Set.Icc D.lo D.hi) = 0 := by
      rw [hr, Measure.restrict_apply hs] at h
      exact (withDensity_absolutelyContinuous _ _) h
    refine measure_mono_null (t := (s ∩ Set.Icc D.lo D.hi) ∪ (Set.Icc D.lo D.hi)ᶜ) ?_
      (measure_union_null h1 hm)
    intro x hx
    by_cases hx' : x ∈ Set.Icc D.lo D.hi
    · exact Or.inl ⟨hx, hx'⟩
    · exact Or.inr hx'
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  -- a further subsequence converges almost everywhere
  have hint : ∀ n, Integrable (fun θ => Q n θ - q θ) r := fun n =>
    (integrable_of_mem_increasingRules hrc (hQ n)).sub (integrable_of_mem_increasingRules hrc hq)
  have h1 : TendstoInMeasure r (fun n => Q (ns n)) atTop q := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have h2 : ∀ n, eLpNorm (Q n - q) 1 r = ENNReal.ofReal (∫ θ, |Q n θ - q θ| ∂r) := fun n => by
      rw [eLpNorm_one_eq_lintegral_enorm]
      · exact (ofReal_integral_norm_eq_lintegral_enorm (hint n)).symm
      · exact (hint n).aestronglyMeasurable
    simp only [h2]
    have := (ENNReal.continuous_ofReal.tendsto _).comp (hlim.comp hns)
    rwa [ENNReal.ofReal_zero] at this
  obtain ⟨ms, -, hms⟩ := h1.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  simp only [ruleRevenue_eq h0 hle hm (hQ _).1 (hQ _).2, ruleRevenue_eq h0 hle hm hq.1 hq.2]
  refine Tendsto.sub ?_ ?_
  · refine tendsto_integral_of_dominated_convergence (fun _ => D.hi)
      (fun n => (integrable_rent h0 hle hm (hQ _).1 (hQ _).2).2.1.aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [mem_ae_iff.2 hm] with θ hθ
      have h3 := (hQ (ns (ms n))).2 θ hθ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0.trans hθ.1) h3.1)]
      exact (mul_le_of_le_one_right (h0.trans hθ.1) h3.2).trans hθ.2
    · filter_upwards [hac.ae_le hms] with θ hθ using hθ.const_mul θ
  · simp only [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    have hmeas : Measurable fun x => D.measure.real (Set.Ici x) :=
      Antitone.measurable fun _ _ hxy => measureReal_mono (Set.Ici_subset_Ici.2 hxy)
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (integrable_of_mem_increasingRules hrc (hQ _)).aestronglyMeasurable.mul
        hmeas.aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [mem_ae_iff.2 hrc] with θ hθ
      have h3 := (hQ (ns (ms n))).2 θ hθ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3.1 measureReal_nonneg)]
      exact (mul_le_of_le_one_left measureReal_nonneg h3.2).trans measureReal_le_one
    · filter_upwards [hms] with θ hθ using hθ.mul_const _

/-- If the density is at most `C`, expected revenue is a bounded linear functional for the `L¹`-norm
of Lebesgue measure, on all integrable functions (Börgers, p. 16):
`|E[θ f(θ) - ∫_{lo}^{θ} f]| ≤ (hi C + 1) ∫ |f|`. -/
theorem claim_2_2_revenue_bounded_density (D : TypeDensity) (h0 : 0 ≤ D.lo) {C : ℝ}
    (hC : ∀ θ ∈ Set.Icc D.lo D.hi, D.dens θ ≤ C) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc D.lo D.hi)) :
    |ruleRevenue D.measure D.lo f| ≤ (D.hi * C + 1) * ∫ θ in Set.Icc D.lo D.hi, |f θ| := by
  have hP := D.isProbabilityMeasure
  have hC0 : 0 ≤ C := (D.dens_nonneg _).trans (hC D.lo ⟨le_rfl, D.lo_lt_hi.le⟩)
  have hle : D.measure ≤ ENNReal.ofReal C • volume.restrict (Set.Icc D.lo D.hi) := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [TypeDensity.measure, withDensity_apply _ hs, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hs]
    calc ∫⁻ x in s, ((D.dens x).toNNReal : ENNReal)
        ≤ ∫⁻ x in s, (Set.Icc D.lo D.hi).indicator (fun _ => ENNReal.ofReal C) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Set.Icc D.lo D.hi
          · rw [Set.indicator_of_mem hx]
            exact ENNReal.ofReal_le_ofReal (hC x hx)
          · simp [D.dens_eq_zero x hx]
      _ = ENNReal.ofReal C * volume (s ∩ Set.Icc D.lo D.hi) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const,
            Measure.restrict_apply measurableSet_Icc, Set.inter_comm]
  set I := ∫ θ in Set.Icc D.lo D.hi, |f θ| with hI
  have hfa : Integrable (fun θ => |f θ|) (volume.restrict (Set.Icc D.lo D.hi)) := hf.abs
  have hfs : Integrable (fun θ => |f θ|)
      (ENNReal.ofReal C • volume.restrict (Set.Icc D.lo D.hi)) :=
    hfa.smul_measure ENNReal.ofReal_ne_top
  have hfD : Integrable (fun θ => |f θ|) D.measure := hfs.mono_measure hle
  have h1 : ∫ θ, |f θ| ∂D.measure ≤ C * I := by
    have := integral_mono_measure hle (Eventually.of_forall fun θ => abs_nonneg (f θ)) hfs
    rwa [integral_smul_measure, ENNReal.toReal_ofReal hC0, smul_eq_mul] at this
  have h2 : |ruleRevenue D.measure D.lo f| ≤ ∫ θ, (D.hi * |f θ| + I) ∂D.measure := by
    rw [ruleRevenue, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hfD.const_mul _).add (integrable_const _)) ?_
    filter_upwards [mem_ae_iff.2 D.measure_compl_Icc] with θ hθ
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (h0.trans hθ.1)]
      exact mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg _)
    · refine (intervalIntegral.abs_integral_le_integral_abs hθ.1).trans ?_
      rw [intervalIntegral.integral_of_le hθ.1]
      exact setIntegral_mono_set hfa (Eventually.of_forall fun x => abs_nonneg (f x))
        (Eventually.of_forall fun x hx => ⟨hx.1.le, hx.2.trans hθ.2⟩)
  have h3 : ∫ θ, (D.hi * |f θ| + I) ∂D.measure = D.hi * ∫ θ, |f θ| ∂D.measure + I := by
    rw [integral_add (hfD.const_mul _) (integrable_const _), integral_const_mul]
    simp
  have h4 := mul_le_mul_of_nonneg_left h1 (h0.trans D.lo_lt_hi.le)
  rw [h3] at h2
  linarith

/-- The unbounded density `1 / (2 √(1 - θ))` on `[0, 1)`. -/
noncomputable def spikeDens (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then (if x = 1 then 1 else (1 - x) ^ (-1 / 2 : ℝ) / 2) else 0

theorem integral_spikeDens {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..p, spikeDens x = 1 - √(1 - p) := by
  have h1 : ∫ x in (0 : ℝ)..p, spikeDens x = ∫ x in (0 : ℝ)..p, (1 - x) ^ (-1 / 2 : ℝ) / 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have h2 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
    filter_upwards [h2] with x hx hx'
    rw [Set.uIoc_of_le hp.1] at hx'
    have h3 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx'.1.le, hx'.2.trans hp.2⟩
    simp only [spikeDens, h3, hx, ↓reduceIte]
  rw [h1, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ (-1 / 2 : ℝ)) 1,
    integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow, sub_zero, Real.one_rpow]
  rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num]
  ring

/-- The distribution with density `1 / (2 √(1 - θ))` on `[0, 1]`: `F(θ) = 1 - √(1 - θ)`. -/
noncomputable def spikeDensity : TypeDensity where
  lo := 0
  hi := 1
  lo_lt_hi := zero_lt_one
  dens := spikeDens
  measurable_dens := by
    refine Measurable.ite measurableSet_Icc (Measurable.ite (measurableSet_singleton 1)
      measurable_const ?_) measurable_const
    fun_prop
  dens_pos := fun x hx => by
    simp only [spikeDens, hx, ↓reduceIte]
    split_ifs with h
    · exact zero_lt_one
    · have : 0 < 1 - x := sub_pos.2 (lt_of_le_of_ne hx.2 h)
      positivity
  dens_eq_zero := fun x hx => by simp only [spikeDens, hx, ↓reduceIte]
  integral_dens := by rw [integral_spikeDens ⟨zero_le_one, le_rfl⟩]; simp

/-- **The continuity claim of p. 16 fails on the space of all bounded functions** (Börgers, p. 16).
For the density `1 / (2 √(1 - θ))` on `[0, 1]` there are bounded functions `g n` that converge to
`0` in the `L¹`-norm of Lebesgue measure while the seller's objective, the expected value of (2.15),
converges to `1`; its value at the function `0` is `0`. On the set `M` the objective is
continuous (`claim_2_2_revenue_continuous`), which suffices for Proposition 2.5. -/
theorem claim_2_2_revenue_continuous_printed_false : ∃ g : ℕ → ℝ → ℝ,
    (∀ n, ∃ B, ∀ θ, |g n θ| ≤ B) ∧
      Tendsto (fun n => ∫ θ in Set.Icc (0 : ℝ) 1, |g n θ|) atTop (𝓝 0) ∧
      Tendsto (fun n => ruleRevenue spikeDensity.measure 0 (g n)) atTop (𝓝 1) ∧
      ruleRevenue spikeDensity.measure 0 (fun _ => 0) = 0 := by
  have hP := spikeDensity.isProbabilityMeasure
  -- `n + 1` times the posted price `1 - 1 / (n + 1)²`
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ha : ∀ n, 0 < a n ∧ a n ≤ 1 := fun n => by
    refine ⟨by positivity, ?_⟩
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    exact (div_le_one (by positivity)).2 (by linarith)
  have hlim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : ∀ n, 1 - a n ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨by nlinarith [ha n], by nlinarith [ha n]⟩
  have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun n θ => (a n)⁻¹ * (postedPrice (1 - a n ^ 2) 1).q θ, fun n => ⟨(a n)⁻¹, fun θ => ?_⟩,
    ?_, ?_, by simp [ruleRevenue]⟩
  · have h1 := postedPrice_mem (p := 1 - a n ^ 2) hx1 θ
    have h2 := inv_pos.2 (ha n).1
    rw [abs_of_nonneg (mul_nonneg h2.le h1.1)]
    exact mul_le_of_le_one_right h2.le h1.2
  · have h1 : ∀ n, ∫ θ in Set.Icc (0 : ℝ) 1,
        |(a n)⁻¹ * (postedPrice (1 - a n ^ 2) 1).q θ| = a n := by
      intro n
      have h2 := inv_pos.2 (ha n).1
      have e : ∀ θ, |(a n)⁻¹ * (postedPrice (1 - a n ^ 2) 1).q θ| =
          (a n)⁻¹ * (postedPrice (1 - a n ^ 2) 1).q θ := fun θ =>
        abs_of_nonneg (mul_nonneg h2.le (postedPrice_mem hx1 θ).1)
      simp only [e]
      rw [integral_const_mul, (postedPrice_revenue _ _ _).1, measureReal_def, measureReal_def,
        Measure.restrict_apply measurableSet_Ioi,
        Measure.restrict_apply (measurableSet_singleton _)]
      have h3 : Set.Ioi (1 - a n ^ 2) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (1 - a n ^ 2) 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hp n).1.trans h.1.le, h.2⟩⟩
      have h4 : volume ({1 - a n ^ 2} ∩ Set.Icc (0 : ℝ) 1) = 0 :=
        measure_mono_null Set.inter_subset_left Real.volume_singleton
      rw [h3, h4, Real.volume_Ioc, ENNReal.toReal_ofReal (by nlinarith [ha n])]
      have := (ha n).1.ne'
      simp only [ENNReal.toReal_zero, mul_zero, add_zero]
      field_simp
      ring
    simp only [h1]
    exact hlim
  · have h1 : ∀ n, ruleRevenue spikeDensity.measure 0
        (fun θ => (a n)⁻¹ * (postedPrice (1 - a n ^ 2) 1).q θ) = 1 - a n ^ 2 := by
      intro n
      have h2 : ruleRevenue spikeDensity.measure 0
          (fun θ => (a n)⁻¹ * (postedPrice (1 - a n ^ 2) 1).q θ) =
          (a n)⁻¹ * ruleRevenue spikeDensity.measure 0 (postedPrice (1 - a n ^ 2) 1).q := by
        simp only [ruleRevenue]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        simp only [intervalIntegral.integral_const_mul]
        ring
      have h3 : spikeDensity.cdf (1 - a n ^ 2) = 1 - a n := by
        change ∫ x in (0 : ℝ)..(1 - a n ^ 2), spikeDens x = _
        rw [integral_spikeDens (hp n), sub_sub_cancel, Real.sqrt_sq (ha n).1.le]
      have h4 : ruleRevenue spikeDensity.measure 0 (postedPrice (1 - a n ^ 2) 1).q =
          (postedPrice (1 - a n ^ 2) 1).revenue spikeDensity.measure :=
        ruleRevenue_postedPrice (hi := 1) spikeDensity.measure_compl_Icc (hp n) hx1
      rw [h2, h4,
        (claim_2_2_posted_price_revenue spikeDensity (hp n) 1).2.2, h3]
      have := (ha n).1.ne'
      field_simp
      ring
    simp only [h1]
    simpa using (hlim.pow 2).const_sub 1

end Borgers.Screening
