/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.RegretAndUniqueness
import KrishnaInterdependentValues.TwoBidders
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Problem 6.1: signals that are uniform between two parabolas

Krishna, *Auction Theory*, pp. 102-103. Two bidders have the common value `V = (X₁ + X₂) / 2`, and
the signals are uniformly distributed on a subset `S` of the unit square.

* `problem_6_1_printed_false`: the printed set `√x₁ ≤ x₂ ≤ x₁²` has area zero.
* With the two bounds interchanged, `S` is the set of points with `x₁² ≤ x₂ ≤ √x₁`, which has area
  `1/3` and is a sublattice, so the signals are affiliated.
* `problem_6_1_a`: `β^II(x) = x` and `β^I(x) = 1 + (1 - x) log (1 - x) / x`.
* `problem_6_1_b`: the expected revenues are `2/5` and `1/3`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- **The printed set in Problem 6.1 is a misprint**: a point of the unit square with
`√x₁ ≤ x₂ ≤ x₁²` is `(0, 0)` or `(1, 1)`, so there is no uniform distribution with a density on this
set. -/
theorem problem_6_1_printed_false :
    {p : ℝ × ℝ | p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 ∧ √p.1 ≤ p.2 ∧ p.2 ≤ p.1 ^ 2} ⊆
        {((0 : ℝ), (0 : ℝ)), (1, 1)} ∧
      volume {p : ℝ × ℝ | p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 ∧ √p.1 ≤ p.2 ∧ p.2 ≤ p.1 ^ 2} = 0 := by
  have h : {p : ℝ × ℝ | p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 ∧ √p.1 ≤ p.2 ∧ p.2 ≤ p.1 ^ 2} ⊆
      {((0 : ℝ), (0 : ℝ)), (1, 1)} := by
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, h1, h2⟩
    simp only at ha hb h1 h2
    have h3 : a ≤ √a := Real.le_sqrt_of_sq_le (by nlinarith [ha.1, ha.2])
    have h4 : a ^ 2 ≤ a := by nlinarith [ha.1, ha.2]
    have h5 : b = a := le_antisymm (h2.trans h4) (h3.trans h1)
    subst h5
    have h6 : b * (b - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · left; rw [h7]
    · right; rw [Set.mem_singleton_iff, sub_eq_zero.1 h7]
  refine ⟨h, measure_mono_null h ?_⟩
  rw [Measure.volume_eq_prod]
  exact (Set.toFinite _).measure_zero _

/-- The set `S` of Problem 6.1 with the bounds in the right order, `x₁² ≤ x₂ ≤ √x₁`. -/
def parabolaSet : Set (ℝ × ℝ) := {p | p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ √p.1}

theorem mem_parabolaSet {a b : ℝ} : (a, b) ∈ parabolaSet ↔
    (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) ∧ a ^ 2 ≤ b ∧ b ^ 2 ≤ a := by
  constructor
  · rintro ⟨⟨ha, hb⟩, h1, h2⟩
    exact ⟨ha, hb, h1, (Real.le_sqrt hb.1 ha.1).1 h2⟩
  · rintro ⟨ha, hb, h1, h2⟩
    exact ⟨⟨ha, hb⟩, h1, (Real.le_sqrt hb.1 ha.1).2 h2⟩

theorem measurableSet_parabolaSet : MeasurableSet parabolaSet := by
  refine ((measurableSet_Icc.prod measurableSet_Icc)).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter (measurableSet_le measurable_snd ?_))
  exact Real.continuous_sqrt.measurable.comp measurable_fst

/-- The uniform density on `S`; the area of `S` is `1/3`. -/
noncomputable def parabolaDensity : ℝ × ℝ → ℝ := parabolaSet.indicator fun _ => 3

theorem measurable_parabolaDensity : Measurable parabolaDensity :=
  measurable_const.indicator measurableSet_parabolaSet

theorem parabolaDensity_nonneg (p : ℝ × ℝ) : 0 ≤ parabolaDensity p :=
  Set.indicator_nonneg (fun _ _ => by norm_num) p

theorem parabolaDensity_le (p : ℝ × ℝ) : parabolaDensity p ≤ 3 :=
  Set.indicator_le_self' (fun _ _ => by norm_num) p

/-- **`S` is a sublattice**, so the uniform density on it is affiliated. -/
theorem isSublattice_parabolaSet : IsSublattice parabolaSet := by
  constructor
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h'
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, e1, e2⟩ := mem_parabolaSet.1 h
    obtain ⟨⟨c0, c1⟩, ⟨d0, d1⟩, e3, e4⟩ := mem_parabolaSet.1 h'
    refine mem_parabolaSet.2 ⟨⟨a0.trans le_sup_left, sup_le a1 c1⟩,
      ⟨b0.trans le_sup_left, sup_le b1 d1⟩, ?_, ?_⟩
    · rcases le_total a c with h | h
      · rw [show a ⊔ c = c from sup_eq_right.2 h]; exact e3.trans le_sup_right
      · rw [show a ⊔ c = a from sup_eq_left.2 h]; exact e1.trans le_sup_left
    · rcases le_total b d with h | h
      · rw [show b ⊔ d = d from sup_eq_right.2 h]; exact e4.trans le_sup_right
      · rw [show b ⊔ d = b from sup_eq_left.2 h]; exact e2.trans le_sup_left
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h'
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, e1, e2⟩ := mem_parabolaSet.1 h
    obtain ⟨⟨c0, c1⟩, ⟨d0, d1⟩, e3, e4⟩ := mem_parabolaSet.1 h'
    refine mem_parabolaSet.2 ⟨⟨le_inf a0 c0, inf_le_left.trans a1⟩,
      ⟨le_inf b0 d0, inf_le_left.trans b1⟩, le_inf ?_ ?_, le_inf ?_ ?_⟩
    · exact (pow_le_pow_left₀ (le_inf a0 c0) inf_le_left 2).trans e1
    · exact (pow_le_pow_left₀ (le_inf a0 c0) inf_le_right 2).trans e3
    · exact (pow_le_pow_left₀ (le_inf b0 d0) inf_le_left 2).trans e2
    · exact (pow_le_pow_left₀ (le_inf b0 d0) inf_le_right 2).trans e4

theorem parabolaDensity_symm (a b : ℝ) : parabolaDensity (a, b) = parabolaDensity (b, a) := by
  have h : (a, b) ∈ parabolaSet ↔ (b, a) ∈ parabolaSet := by
    rw [mem_parabolaSet, mem_parabolaSet]; tauto
  unfold parabolaDensity
  by_cases h1 : (a, b) ∈ parabolaSet
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (h.1 h1)]
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (h.not.1 h1)]

/-- The slices of `S`: for `0 < x < 1` the density is `3` on `[x², √x]`. -/
theorem parabolaDensity_slice {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (y : ℝ) :
    parabolaDensity (x, y) = (Set.Icc (x ^ 2) (√x)).indicator (fun _ => 3) y := by
  have h : (x, y) ∈ parabolaSet ↔ y ∈ Set.Icc (x ^ 2) (√x) := by
    constructor
    · exact fun h => ⟨h.2.1, h.2.2⟩
    · intro h
      have : 0 ≤ y := (sq_nonneg x).trans h.1
      exact ⟨⟨⟨h0.le, h1.le⟩, this, h.2.trans (Real.sqrt_le_one.2 h1.le)⟩, h.1, h.2⟩
  unfold parabolaDensity
  by_cases h2 : (x, y) ∈ parabolaSet
  · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (h.1 h2)]
  · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem (h.not.1 h2)]

theorem parabolaDensity_out {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) : ∀ᵐ y, parabolaDensity (x, y) = 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : ℝ)),
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (1 : ℝ))] with y h2 h3
  refine Set.indicator_of_notMem (fun hc => ?_) _
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, e1, e2⟩ := mem_parabolaSet.1 hc
  rcases h with h | h
  · exact h2 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (e2.trans h) (sq_nonneg y)))
  · exact h3 (le_antisymm b1 (by nlinarith))

/-- Integrals below the diagonal. -/
theorem parabola_below {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (g : ℝ → ℝ) :
    ∫ y in Set.Iio x, g y * parabolaDensity (x, y) = 3 * ∫ y in x ^ 2..x, g y := by
  have h2 : x ^ 2 ≤ x := by nlinarith
  have h3 : x ≤ √x := Real.le_sqrt_of_sq_le h2
  have e : (fun y => g y * parabolaDensity (x, y)) =
      (Set.Icc (x ^ 2) (√x)).indicator fun y => 3 * g y := by
    funext y
    rw [parabolaDensity_slice h0 h1]
    by_cases h : y ∈ Set.Icc (x ^ 2) (√x)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_comm]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [e, setIntegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le h2,
    ← integral_Ico_eq_integral_Ioc, ← integral_const_mul]
  congr 1
  refine congrArg _ ?_
  ext y
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans h3⟩⟩

theorem parabolaDensity_integral : ∫ p, parabolaDensity p = 1 := by
  have hi : Integrable parabolaDensity := by
    refine (integrable_indicator_iff measurableSet_parabolaSet).2 ?_
    refine integrableOn_const ?_
    refine ne_top_of_le_ne_top ?_ (measure_mono fun p hp => hp.1)
    exact (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  rw [integral_triangle hi parabolaDensity_symm]
  have e : ∀ x, ∫ y in Set.Iio x, parabolaDensity (x, y) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun x => 3 * (x - x ^ 2)) x := fun x => by
    by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
    · have := parabola_below h.1 h.2 fun _ => 1
      simp only [one_mul] at this
      rw [this, Set.indicator_of_mem h]
      simp
    · rw [Set.indicator_of_notMem h]
      have h' : x ≤ 0 ∨ 1 ≤ x := by
        by_contra hc
        push Not at hc
        exact h hc
      exact integral_eq_zero_of_ae (ae_restrict_of_ae (parabolaDensity_out h'))
  simp only [e]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (by simp) (by simp), integral_id, integral_pow]
  norm_num

theorem parabolaData : PairData 1 parabolaDensity fun p => (p.1 + p.2) / 2 where
  pos := one_pos
  meas := measurable_parabolaDensity
  nonneg := parabolaDensity_nonneg
  one := parabolaDensity_integral
  symm := parabolaDensity_symm
  aff := AffiliatedOn.indicator (fun _ _ _ _ => le_rfl) isSublattice_parabolaSet fun _ _ => by
      norm_num
  zero a b h := Set.indicator_of_notMem (fun hc => h.elim (fun h => h hc.1.1) fun h => h hc.1.2) _
  q_meas := by fun_prop
  q_mono a a' b b' _ h1 _ _ h2 _ := by simp only; linarith
  q_zero := by simp

/-- **Problem 6.1 as a symmetric model.** -/
noncomputable def parabolaModel : SymmetricModel 0 := pairModel parabolaData

theorem parabola_mass {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∫ s in Set.Iic t, parabolaDensity (t, s) = 3 * (t - t ^ 2) := by
  have := parabola_below h0 h1 fun _ => 1
  simp only [one_mul] at this
  rw [integral_Iic_eq_integral_Iio, this]
  simp

/-- `g(t | t) / G(t | t) = 1 / (t (1 - t))`. The integral of this rate up to `1` is infinite, but
the signal `1` has marginal density zero. -/
theorem parabolaModel_regular : parabolaModel.FirstPriceRegular ∧
    ∀ t, 0 < t → t < 1 → t ∈ parabolaModel.types ∧ parabolaModel.hazard t = 1 / (t * (1 - t)) := by
  refine pairModel_regular parabolaData (parabolaData.integrable_slice parabolaDensity_le)
    (fun t h0 h1 => ?_) (fun t h0 h1 => ?_) fun a b ha hab hb1 hb => ?_
  · rw [parabola_mass h0 h1]; nlinarith
  · have hd : t ∈ Set.Icc (t ^ 2) (√t) :=
      ⟨by nlinarith, Real.le_sqrt_of_sq_le (by nlinarith)⟩
    rw [parabola_mass h0 h1, parabolaDensity_slice h0 h1, Set.indicator_of_mem hd]
    have : 1 - t ≠ 0 := by linarith
    field_simp
  · have hb' : b < 1 := by
      refine lt_of_le_of_ne hb1 fun h => ?_
      subst h
      rw [integral_eq_zero_of_ae (parabolaDensity_out (Or.inr le_rfl))] at hb
      exact lt_irrefl _ hb
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop) fun s hs => ?_)
    rw [Set.uIcc_of_le hab] at hs
    exact (mul_pos (ha.trans_le hs.1) (by linarith [hs.2])).ne'

theorem parabolaModel_strictOwn : parabolaModel.StrictOwn := fun t t' w h _ _ => by
  change (t + w 0) / 2 < (t' + w 0) / 2
  linarith

/-- The strategy `1 + (1 - x) log (1 - x) / x`. -/
noncomputable def parabolaBid (x : ℝ) : ℝ := 1 + (1 - x) * Real.log (1 - x) / x

theorem parabolaBid_bounds {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 ≤ parabolaBid x ∧ parabolaBid x ≤ x := by
  have hx : 0 < 1 - x := by linarith
  have h2 := Real.log_le_sub_one_of_pos hx
  have h3 := Real.one_sub_inv_le_log_of_pos hx
  have h4 : (1 - x) * (1 - (1 - x)⁻¹) = -x := by field_simp; ring
  have h5 := mul_le_mul_of_nonneg_left h3 hx.le
  have h6 := mul_le_mul_of_nonneg_left h2 hx.le
  rw [h4] at h5
  unfold parabolaBid
  constructor
  · have : -1 ≤ (1 - x) * Real.log (1 - x) / x := by rw [le_div_iff₀ h0]; linarith
    linarith
  · have : (1 - x) * Real.log (1 - x) / x ≤ x - 1 := by rw [div_le_iff₀ h0]; nlinarith
    linarith

/-- **Problem 6.1 (a)** (Krishna, p. 103), for the uniform density on `x₁² ≤ x₂ ≤ √x₁`: the
second-price auction has the symmetric equilibrium `β^II(x) = x`, and the first-price auction the
symmetric equilibrium `β^I`, with `β^I(x) = 1 + (1 - x) log (1 - x) / x` for `0 < x < 1`. -/
theorem problem_6_1_a :
    parabolaModel.IsSymmetricEq (secondPrice _ 0) (fun x => x) ∧
      parabolaModel.IsSymmetricEq (firstPrice _ 0)
        (parabolaModel.firstPriceBid fun x y => (x + y) / 2) ∧
      ∀ x, 0 < x → x < 1 → parabolaModel.firstPriceBid (fun x y => (x + y) / 2) x =
        1 + (1 - x) * Real.log (1 - x) / x := by
  have hv : parabolaModel.IsReducedValue fun x y => (x + y) / 2 := pairModel_value parabolaData
  obtain ⟨hR, hz⟩ := parabolaModel_regular
  have hs := hv.strictMonoOn_diag parabolaModel_strictOwn.strictTogether hR.hasPosDiag
  refine ⟨?_, SymmetricModel.proposition_6_3 hv hR hs, fun x h0 h1 => ?_⟩
  · have := SymmetricModel.proposition_6_1 hv hs
    simpa only [show ∀ x : ℝ, (x + x) / 2 = x from fun x => by ring] using this
  have hd : ∀ t : ℝ, 0 < t → t < 1 →
      HasDerivAt parabolaBid ((-t - Real.log (1 - t)) / t ^ 2) t := fun t t0 t1 => by
    have ht : 1 - t ≠ 0 := by linarith
    have a1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    refine (((a1.mul (a1.log ht)).div (hasDerivAt_id t) t0.ne').const_add 1).congr_deriv ?_
    simp only [id, Pi.mul_apply]
    field_simp
    ring
  refine (SymmetricModel.firstPriceBid_eq_of_hasDerivAt (β := parabolaBid)
    (β' := fun t => (-t - Real.log (1 - t)) / t ^ 2) hv hR
    (SymmetricModel.mem_bidDomain_of_types hR (hz x h0 h1).1) h0
    (fun t ht => (hd t ht.1 (ht.2.trans_lt h1)).continuousAt.continuousWithinAt)
    (fun t ht => ⟨hd t ht.1 (ht.2.trans h1), ?_⟩) (fun a ha => ?_) one_pos (C := 1)
    fun y h3 h4 => ?_).symm
  · rw [(hz t ht.1 (ht.2.trans h1)).2, parabolaBid]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have h3 := ht.1.ne'
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.div (ContinuousOn.sub (by fun_prop)
      (ContinuousOn.log (by fun_prop) fun s hs => ?_)) (by fun_prop) fun s hs => ?_)
    · rw [Set.uIcc_of_le ha.2.le] at hs
      linarith [hs.2]
    · rw [Set.uIcc_of_le ha.2.le] at hs
      exact pow_ne_zero 2 (ha.1.trans_le hs.1).ne'
  · obtain ⟨h5, h6⟩ := parabolaBid_bounds h3 h4
    rw [abs_of_nonneg h5]; exact h6.trans h4.le

/-- An expectation of a symmetric function as an integral over the triangle. -/
theorem parabola_expectation {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hgs : ∀ a b, g (a, b) = g (b, a)) {C : ℝ} (hC : ∀ p ∈ parabolaSet, |g p| ≤ C) :
    ∫ p, g p * parabolaDensity p =
      2 * ∫ x in (0 : ℝ)..1, 3 * ∫ y in x ^ 2..x, g (x, y) := by
  have hi : Integrable parabolaDensity := by
    refine not_imp_comm.1 integral_undef ?_
    rw [parabolaDensity_integral]; exact one_ne_zero
  have hgi : Integrable fun p => g p * parabolaDensity p := by
    refine (hi.const_mul C).mono (hg.mul measurable_parabolaDensity).aestronglyMeasurable
      (.of_forall fun p => ?_)
    by_cases h : p ∈ parabolaSet
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC p h).trans (le_abs_self C)) (norm_nonneg _)
    · rw [show parabolaDensity p = 0 from Set.indicator_of_notMem h _, mul_zero, mul_zero]
  rw [integral_triangle hgi fun a b => by rw [hgs a b, parabolaDensity_symm a b],
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem h]
    exact parabola_below h.1 h.2 fun y => g (x, y)
  · rw [Set.indicator_of_notMem h]
    have h' : x ≤ 0 ∨ 1 ≤ x := by
      by_contra hc
      push Not at hc
      exact h hc
    exact integral_eq_zero_of_ae (ae_restrict_of_ae ((parabolaDensity_out h').mono fun y hy => by
      simp only [hy, mul_zero, Pi.zero_apply]))

theorem integral_sq_log : ∫ x in (0 : ℝ)..1, (1 - x) ^ 2 * Real.log (1 - x) = -(1 / 9) := by
  have h1 : ∫ x in (0 : ℝ)..1, (1 - x) ^ 2 * Real.log (1 - x) =
      ∫ x in (0 : ℝ)..1, x ^ 2 * Real.log x := by
    have := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun x => x ^ 2 * Real.log x) 1
    simpa using this
  have hc : Continuous fun x : ℝ => x ^ 2 * Real.log x := by
    have : (fun x : ℝ => x ^ 2 * Real.log x) = fun x => x * (x * Real.log x) := by
      funext x; ring
    rw [this]; exact continuous_id.mul Real.continuous_mul_log
  have hc3 : Continuous fun x : ℝ => x ^ 3 / 3 * Real.log x - x ^ 3 / 9 := by
    have : (fun x : ℝ => x ^ 3 / 3 * Real.log x - x ^ 3 / 9) =
        fun x => x ^ 2 / 3 * (x * Real.log x) - x ^ 3 / 9 := by funext x; ring
    rw [this]
    exact ((by fun_prop : Continuous fun x : ℝ => x ^ 2 / 3).mul Real.continuous_mul_log).sub
      (by fun_prop)
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc3.continuousOn
    (fun x hx => ?_) (hc.intervalIntegrable _ _)]
  · norm_num
  · have hx0 := hx.1.ne'
    refine ((((hasDerivAt_pow 3 x).div_const 3).mul (Real.hasDerivAt_log hx0)).sub
      ((hasDerivAt_pow 3 x).div_const 9)).congr_deriv ?_
    field_simp
    ring

/-- **Problem 6.1 (b)** (Krishna, p. 103): the expected revenue is `2/5` in the second-price auction
and `1/3` in the first-price auction. -/
theorem problem_6_1_b :
    parabolaModel.secondPriceRevenue (fun x y => (x + y) / 2) = 2 / 5 ∧
      parabolaModel.firstPriceRevenue (fun x y => (x + y) / 2) = 1 / 3 ∧
      parabolaModel.firstPriceRevenue (fun x y => (x + y) / 2) <
        parabolaModel.secondPriceRevenue fun x y => (x + y) / 2 := by
  have h2 : parabolaModel.secondPriceRevenue (fun x y => (x + y) / 2) = 2 / 5 := by
    have hd : (fun x : ℝ => (x + x) / 2) = fun x => x := by funext x; ring
    rw [SymmetricModel.secondPriceRevenue, hd]
    refine ((pairModel_revenue parabolaData (β := fun x => x) fun x h _ => h).2).trans ?_
    rw [parabola_expectation (g := fun p => min p.1 p.2) (by fun_prop)
      (fun a b => min_comm a b) (C := 1) fun p hp => ?_]
    · have e : ∀ x ∈ Set.uIcc (0 : ℝ) 1, 3 * ∫ y in x ^ 2..x, min x y =
          3 / 2 * (x ^ 2 - x ^ 4) := fun x hx => by
        rw [Set.uIcc_of_le zero_le_one] at hx
        have h3 : x ^ 2 ≤ x := by nlinarith [hx.1, hx.2]
        have h4 : ∫ y in x ^ 2..x, min x y = ∫ y in x ^ 2..x, y := by
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [Set.uIcc_of_le h3] at hy
          exact min_eq_right hy.2
        rw [h4, integral_id]; ring
      rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (by simp) (by simp), integral_pow, integral_pow]
      norm_num
    · rw [abs_of_nonneg (le_min hp.1.1.1 hp.1.2.1)]
      exact (min_le_left _ _).trans hp.1.1.2
  have h1 : parabolaModel.firstPriceRevenue (fun x y => (x + y) / 2) = 1 / 3 := by
    have hv : parabolaModel.IsReducedValue fun x y => (x + y) / 2 := pairModel_value parabolaData
    obtain ⟨hR, hz⟩ := parabolaModel_regular
    have hs := hv.strictMonoOn_diag parabolaModel_strictOwn.strictTogether hR.hasPosDiag
    obtain ⟨-, p1, p2, -⟩ := SymmetricModel.firstPriceBid_properties hv hR
    have hb := problem_6_1_a.2.2
    set b : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator parabolaBid
    have hbm : Measurable b := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      unfold parabolaBid
      fun_prop
    have hb01 : ∀ x, 0 ≤ b x ∧ b x ≤ 1 := fun x => by
      by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
      · simp only [b, Set.indicator_of_mem h]
        obtain ⟨h3, h4⟩ := parabolaBid_bounds h.1 h.2
        exact ⟨h3, h4.trans h.2.le⟩
      · simp only [b, Set.indicator_of_notMem h]
        exact ⟨le_rfl, zero_le_one⟩
    refine ((pairModel_revenue parabolaData fun x h h' =>
      (p1 x ((pairModel_closed parabolaData).2 ⟨h, h'⟩)).1).1).trans ?_
    have hae : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 := by
      have hf : ∀ c : ℝ, ∀ᵐ p : ℝ × ℝ, p.1 ≠ c := fun c =>
        Measure.quasiMeasurePreserving_fst.ae
          (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) c))
      have hg : ∀ c : ℝ, ∀ᵐ p : ℝ × ℝ, p.2 ≠ c := fun c =>
        Measure.quasiMeasurePreserving_snd.ae
          (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) c))
      filter_upwards [hf 0, hf 1, hg 0, hg 1] with p a b c d using ⟨a, b, c, d⟩
    have hbe : ∀ x : ℝ, 0 < x → x < 1 →
        parabolaModel.firstPriceBid (fun x y => (x + y) / 2) x = b x := fun x h0 h1 => by
      simp only [b, Set.indicator_of_mem (show x ∈ Set.Ioo (0 : ℝ) 1 from ⟨h0, h1⟩)]
      exact hb x h0 h1
    rw [integral_congr_ae (g := fun p => max (b p.1) (b p.2) * parabolaDensity p)
      (hae.mono fun p hp => ?_), parabola_expectation (g := fun p => max (b p.1) (b p.2))
        (by fun_prop) (fun x y => max_comm _ _) (C := 1) fun p _ => ?_]
    · have e : ∀ x ∈ Set.uIoc (0 : ℝ) 1, 3 * ∫ y in x ^ 2..x, max (b x) (b y) =
          3 * (x - x ^ 2) + 3 * ((1 - x) ^ 2 * Real.log (1 - x)) := fun x hx => by
        rw [Set.uIoc_of_le zero_le_one] at hx
        rcases hx.2.eq_or_lt with rfl | hx1
        · simp
        have h3 : x ^ 2 ≤ x := by nlinarith [hx.1]
        have h4 : ∫ y in x ^ 2..x, max (b x) (b y) = ∫ y in x ^ 2..x, b x := by
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [Set.uIcc_of_le h3] at hy
          have hy0 : 0 < y := (pow_pos hx.1 2).trans_le hy.1
          refine max_eq_left ?_
          rw [← hbe x hx.1 hx1, ← hbe y hy0 (hy.2.trans_lt hx1)]
          exact p2 ((pairModel_closed parabolaData).2 ⟨hy0.le, (hy.2.trans_lt hx1).le⟩)
            ((pairModel_closed parabolaData).2 ⟨hx.1.le, hx1.le⟩) hy.2
        rw [h4, intervalIntegral.integral_const, smul_eq_mul]
        simp only [b, Set.indicator_of_mem (show x ∈ Set.Ioo (0 : ℝ) 1 from ⟨hx.1, hx1⟩),
          parabolaBid]
        have := hx.1.ne'
        field_simp
      have hci : IntervalIntegrable (fun x : ℝ => (1 - x) ^ 2 * Real.log (1 - x)) volume 0 1 := by
        refine Continuous.intervalIntegrable ?_ _ _
        have : (fun x : ℝ => (1 - x) ^ 2 * Real.log (1 - x)) =
            fun x => (1 - x) * ((1 - x) * Real.log (1 - x)) := by funext x; ring
        rw [this]
        exact (by fun_prop : Continuous fun x : ℝ => 1 - x).mul
          (Real.continuous_mul_log.comp (by fun_prop))
      rw [intervalIntegral.integral_congr_ae (.of_forall e), intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _) (hci.const_mul 3),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sq_log,
        intervalIntegral.integral_sub (by simp) (by simp), integral_id, integral_pow]
      norm_num
    · rw [abs_of_nonneg ((hb01 _).1.trans (le_max_left _ _))]
      exact max_le (hb01 _).2 (hb01 _).2
    · by_cases h : p ∈ parabolaSet
      · obtain ⟨a0, a1, b0, b1⟩ := hp
        simp only
        rw [hbe p.1 (lt_of_le_of_ne h.1.1.1 a0.symm) (lt_of_le_of_ne h.1.1.2 a1),
          hbe p.2 (lt_of_le_of_ne h.1.2.1 b0.symm) (lt_of_le_of_ne h.1.2.2 b1)]
      · simp only [show parabolaDensity p = 0 from Set.indicator_of_notMem h _, mul_zero]
  exact ⟨h2, h1, by rw [h1, h2]; norm_num⟩

end Krishna.InterdependentValues
