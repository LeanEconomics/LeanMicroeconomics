/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.JointDistributions
import KrishnaFoundations.SecondOrderDominance

/-!
# Examples for the stochastic orders and for joint densities

None of the implications of Figure B.2 (Krishna, *Auction Theory*, p. 278) can be reversed, and
neither of hazard rate and reverse hazard rate dominance implies the other. Both examples are
compared with the uniform distribution on `[0, 1]`:

* `F(z) = z - z (1 - z)² / 2` dominates it in terms of the reverse hazard rate, hence
  stochastically, but not in terms of the hazard rate, hence not of the likelihood ratio;
* `F(z) = 1 - (1 - z)(1 + z² / 2)` dominates it in terms of the hazard rate, hence
  stochastically, but not in terms of the reverse hazard rate, hence not of the likelihood ratio.

The power distributions `z ^ a` with `a ≥ 1` dominate it in every one of the four orders, the
distribution `3 z² - 2 z³` second-order dominates it, and `x + y` is a joint density on the unit
square under which the two variables are dependent.
-/

namespace Krishna.Foundations

open MeasureTheory ProbabilityTheory Filter Topology

namespace ValueDist

/-- A distribution on `[0, 1]` from a function with a positive continuous derivative on `(0, 1)`
and the values `0` at `0` and `1` at `1`. -/
noncomputable def ofUnitCDF (Φ φ : ℝ → ℝ) (hΦ : Continuous Φ)
    (hd : ∀ x, HasDerivAt Φ (φ x) x) (hφ : Continuous φ) (hpos : ∀ x ∈ Set.Ioo 0 1, 0 < φ x)
    (h0 : Φ 0 = 0) (h1 : Φ 1 = 1) : ValueDist :=
  ofCDF ((1 : ℝ) : EReal) (by exact_mod_cast one_pos) Φ φ (fun x _ => hd x)
    (fun x hx => hpos x (by rwa [openSupport_coe] at hx)) hφ.continuousOn
    (by have h := hΦ.tendsto 0; rw [h0] at h; exact h.mono_left nhdsWithin_le_nhds)
    (by have h := hΦ.tendsto 1; rw [h1] at h; rw [upperEnd_coe]
        exact h.mono_left nhdsWithin_le_nhds)

variable {Φ φ : ℝ → ℝ} {hΦ : Continuous Φ} {hd : ∀ x, HasDerivAt Φ (φ x) x} {hφ : Continuous φ}
  {hpos : ∀ x ∈ Set.Ioo 0 1, 0 < φ x} {h0 : Φ 0 = 0} {h1 : Φ 1 = 1}

theorem ofUnitCDF_ω : (ofUnitCDF Φ φ hΦ hd hφ hpos h0 h1).ω = ((1 : ℝ) : EReal) := rfl

theorem ofUnitCDF_f {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    (ofUnitCDF Φ φ hΦ hd hφ hpos h0 h1).f x = φ x := by
  unfold ofUnitCDF
  exact ofCDF_f _ _ _ _ _ (by rwa [openSupport_coe])

theorem ofUnitCDF_F {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (ofUnitCDF Φ φ hΦ hd hφ hpos h0 h1).F x = Φ x := by
  rcases hx.1.eq_or_lt with h | h2
  · rw [← h, F_zero, h0]
  rcases hx.2.eq_or_lt with h | h3
  · rw [h, F_eq_one _ le_rfl, h1]
  · unfold ofUnitCDF
    exact ofCDF_F _ _ _ _ _ (by rw [openSupport_coe]; exact ⟨h2, h3⟩)

/-- `F(z) = z - z (1 - z)² / 2` on `[0, 1]`. -/
noncomputable def reverseOnlyDist : ValueDist :=
  ofUnitCDF (fun z => z - z * (1 - z) ^ 2 / 2) (fun z => 1 - (1 - z) ^ 2 / 2 + z * (1 - z))
    (by fun_prop)
    (fun z => by
      have h := (hasDerivAt_id z).sub
        (((hasDerivAt_id z).mul (((hasDerivAt_id z).const_sub 1).pow 2)).div_const 2)
      exact h.congr_deriv (by simp; ring))
    (by fun_prop) (fun z hz => by nlinarith [hz.1, hz.2, mul_pos hz.1 (sub_pos.mpr hz.2)])
    (by norm_num) (by norm_num)

/-- `F(z) = 1 - (1 - z)(1 + z² / 2)` on `[0, 1]`. -/
noncomputable def hazardOnlyDist : ValueDist :=
  ofUnitCDF (fun z => 1 - (1 - z) * (1 + z ^ 2 / 2)) (fun z => 1 - z + 3 * z ^ 2 / 2)
    (by fun_prop)
    (fun z => by
      have h := (((hasDerivAt_id z).const_sub 1).mul
        ((((hasDerivAt_id z).pow 2).div_const 2).const_add 1)).const_sub 1
      exact h.congr_deriv (by simp; ring))
    (by fun_prop) (fun z hz => by nlinarith [hz.1, hz.2, mul_pos hz.1 hz.1])
    (by norm_num) (by norm_num)

/-- **Figure B.2** (Krishna, p. 278), strictness on the right. Reverse hazard rate dominance, and
hence first-order dominance, implies neither hazard rate nor likelihood ratio dominance. -/
theorem figure_B_2_strict_reverse :
    reverseOnlyDist.ω = (uniformDist 1 one_pos).ω ∧
      reverseOnlyDist.ReverseHazardRateDominates (uniformDist 1 one_pos) ∧
      reverseOnlyDist.FirstOrderDominates (uniformDist 1 one_pos) ∧
      ¬ reverseOnlyDist.HazardRateDominates (uniformDist 1 one_pos) ∧
      ¬ reverseOnlyDist.LikelihoodRatioDominates (uniformDist 1 one_pos) := by
  have hω : reverseOnlyDist.ω = (uniformDist 1 one_pos).ω := rfl
  have hr : reverseOnlyDist.ReverseHazardRateDominates (uniformDist 1 one_pos) := by
    intro z hz
    replace hz : z ∈ Set.Ioo 0 1 := by rwa [← openSupport_coe]
    have hF := reverseOnlyDist.F_pos hz.1
    have hF1 : reverseOnlyDist.F z = z - z * (1 - z) ^ 2 / 2 :=
      ofUnitCDF_F (Set.Ioo_subset_Icc_self hz)
    have hf1 : reverseOnlyDist.f z = 1 - (1 - z) ^ 2 / 2 + z * (1 - z) := ofUnitCDF_f hz
    rw [reverseHazardRate, reverseHazardRate, uniformDist_f one_pos hz,
      uniformDist_F one_pos (Set.Ioo_subset_Icc_self hz), div_le_div_iff₀ (by simpa using hz.1) hF,
      hF1, hf1]
    nlinarith [mul_pos (mul_pos hz.1 hz.1) (sub_pos.mpr hz.2)]
  have hn : ¬ reverseOnlyDist.HazardRateDominates (uniformDist 1 one_pos) := by
    intro h
    have hz : (3 / 4 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
    have h2 := h (3 / 4) (by change (3 / 4 : ℝ) ∈ openSupport ((1 : ℝ) : EReal)
                             rwa [openSupport_coe])
    have hF1 : reverseOnlyDist.F (3 / 4) = 3 / 4 - 3 / 4 * (1 - 3 / 4) ^ 2 / 2 :=
      ofUnitCDF_F (Set.Ioo_subset_Icc_self hz)
    have hf1 : reverseOnlyDist.f (3 / 4) = 1 - (1 - 3 / 4) ^ 2 / 2 + 3 / 4 * (1 - 3 / 4) :=
      ofUnitCDF_f hz
    rw [hazardRate, hazardRate, uniformDist_f one_pos hz,
      uniformDist_F one_pos (Set.Ioo_subset_Icc_self hz), hF1, hf1] at h2
    norm_num at h2
  exact ⟨hω, hr, hr.firstOrderDominates hω, hn, fun h => hn (h.hazardRateDominates hω)⟩

/-- **Figure B.2** (Krishna, p. 278), strictness on the left. Hazard rate dominance, and hence
first-order dominance, implies neither reverse hazard rate nor likelihood ratio dominance. -/
theorem figure_B_2_strict_hazard :
    hazardOnlyDist.ω = (uniformDist 1 one_pos).ω ∧
      hazardOnlyDist.HazardRateDominates (uniformDist 1 one_pos) ∧
      hazardOnlyDist.FirstOrderDominates (uniformDist 1 one_pos) ∧
      ¬ hazardOnlyDist.ReverseHazardRateDominates (uniformDist 1 one_pos) ∧
      ¬ hazardOnlyDist.LikelihoodRatioDominates (uniformDist 1 one_pos) := by
  have hω : hazardOnlyDist.ω = (uniformDist 1 one_pos).ω := rfl
  have hr : hazardOnlyDist.HazardRateDominates (uniformDist 1 one_pos) := by
    intro z hz
    have hS := hazardOnlyDist.one_sub_F_pos hz.2
    replace hz : z ∈ Set.Ioo 0 1 := by rwa [← openSupport_coe]
    have hF1 : hazardOnlyDist.F z = 1 - (1 - z) * (1 + z ^ 2 / 2) :=
      ofUnitCDF_F (Set.Ioo_subset_Icc_self hz)
    have hf1 : hazardOnlyDist.f z = 1 - z + 3 * z ^ 2 / 2 := ofUnitCDF_f hz
    have h2 := sub_pos.mpr hz.2
    rw [hazardRate, hazardRate, uniformDist_f one_pos hz,
      uniformDist_F one_pos (Set.Ioo_subset_Icc_self hz), div_le_div_iff₀ hS (by simpa using h2),
      hF1, hf1]
    nlinarith [mul_pos (mul_pos hz.1 h2) h2]
  have hn : ¬ hazardOnlyDist.ReverseHazardRateDominates (uniformDist 1 one_pos) := by
    intro h
    have hz : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
    have h2 := h (1 / 4) (by change (1 / 4 : ℝ) ∈ openSupport ((1 : ℝ) : EReal)
                             rwa [openSupport_coe])
    have hF1 : hazardOnlyDist.F (1 / 4) = 1 - (1 - 1 / 4) * (1 + (1 / 4) ^ 2 / 2) :=
      ofUnitCDF_F (Set.Ioo_subset_Icc_self hz)
    have hf1 : hazardOnlyDist.f (1 / 4) = 1 - 1 / 4 + 3 * (1 / 4) ^ 2 / 2 := ofUnitCDF_f hz
    rw [reverseHazardRate, reverseHazardRate, uniformDist_f one_pos hz,
      uniformDist_F one_pos (Set.Ioo_subset_Icc_self hz), hF1, hf1] at h2
    norm_num at h2
  exact ⟨hω, hr, hr.firstOrderDominates hω, hn, fun h => hn (h.reverseHazardRateDominates hω)⟩

/-- For `a ≥ b > 0` the distribution `z ^ a` dominates `z ^ b` in terms of the likelihood ratio,
hence in all four orders. -/
theorem powerDist_likelihoodRatioDominates {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    (powerDist a (hb.trans_le hab)).LikelihoodRatioDominates (powerDist b hb) := by
  have ha := hb.trans_le hab
  intro x hx y hy hxy
  rw [powerDist_ω, openSupport_coe] at hx hy
  have key (z : ℝ) (hz : z ∈ Set.Ioo 0 1) :
      (powerDist a ha).f z / (powerDist b hb).f z = a / b * z ^ (a - b) := by
    rw [powerDist_f ha hz, powerDist_f hb hz, mul_div_mul_comm, ← Real.rpow_sub hz.1]
    congr 2; ring
  rw [key x hx, key y hy]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hxy.le (sub_nonneg.mpr hab))
    (div_nonneg ha.le hb.le)

/-- `F(z) = 3 z² - 2 z³` on `[0, 1]`, with density `6 z (1 - z)`. -/
noncomputable def peakedDist : ValueDist :=
  ofUnitCDF (fun z => 3 * z ^ 2 - 2 * z ^ 3) (fun z => 6 * z * (1 - z)) (by fun_prop)
    (fun z => by
      have h := (((hasDerivAt_id z).pow 2).const_mul 3).sub
        (((hasDerivAt_id z).pow 3).const_mul 2)
      exact h.congr_deriv (by simp; ring))
    (by fun_prop)
    (fun z hz => mul_pos (mul_pos (by norm_num) hz.1) (sub_pos.mpr hz.2))
    (by norm_num) (by norm_num)

/-- **p. 279** (Krishna), an instance: the density `6 z (1 - z)` second-order stochastically
dominates the uniform one, which is therefore a mean-preserving spread of it; neither
stochastically dominates the other. -/
theorem peakedDist_secondOrderDominates :
    peakedDist.SecondOrderDominates (uniformDist 1 one_pos) ∧
      (uniformDist 1 one_pos).IsSpreadOf peakedDist ∧
      ¬ peakedDist.FirstOrderDominates (uniformDist 1 one_pos) ∧
      ¬ (uniformDist 1 one_pos).FirstOrderDominates peakedDist := by
  have hF {z : ℝ} (hz : z ∈ Set.Icc 0 1) : peakedDist.F z = 3 * z ^ 2 - 2 * z ^ 3 :=
    ofUnitCDF_F hz
  have hI {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
      ∫ t in (0 : ℝ)..x, peakedDist.F t = x ^ 3 - x ^ 4 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun t => 3 * t ^ 2 - 2 * t ^ 3) fun t ht => by
        rw [Set.uIcc_of_le hx.1] at ht
        exact hF ⟨ht.1, ht.2.trans hx.2⟩,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_pow]
    norm_num
    ring
  have hU {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
      ∫ t in (0 : ℝ)..x, (uniformDist 1 one_pos).F t = x ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun t => t) fun t ht => by
        rw [Set.uIcc_of_le hx.1] at ht
        simp only
        rw [uniformDist_F one_pos ⟨ht.1, ht.2.trans hx.2⟩, div_one], integral_id]
    ring
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hs : peakedDist.SecondOrderDominates (uniformDist 1 one_pos) := by
    refine (secondOrderDominates_iff_of_finite (w := 1) rfl rfl).mpr ⟨fun x hx => ?_, ?_⟩
    · rw [hI hx, hU hx]
      nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (1 - x))]
    · rw [hI h1, hU h1]; norm_num
  have iU := (uniformDist 1 one_pos).integrable_id_of_finite (EReal.coe_lt_top 1)
  have iP := peakedDist.integrable_id_of_finite (EReal.coe_lt_top 1)
  refine ⟨hs, (secondOrderDominates_iff_isSpreadOf (D := peakedDist)
    (E := uniformDist 1 one_pos) rfl iP iU (hs.mean_eq iU)).mp hs,
    fun h => ?_, fun h => ?_⟩
  · have h2 := h (3 / 4)
    rw [hF (by norm_num), uniformDist_F one_pos (by norm_num)] at h2
    norm_num at h2
  · have h2 := h (1 / 4)
    rw [hF (by norm_num), uniformDist_F one_pos (by norm_num)] at h2
    norm_num at h2

end ValueDist

/-! ## A joint density with dependent variables -/

namespace JointDist

/-- The function `x + y` on the unit square, zero elsewhere. -/
noncomputable def sumDensity (x y : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (fun p => p.1 + p.2) (x, y)

theorem integral_sumDensity_section {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, sumDensity x y = x + 1 / 2 := by
  have h : (fun y => sumDensity x y) = (Set.Icc (0 : ℝ) 1).indicator fun y => x + y := by
    ext y
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy, sumDensity, Set.indicator_of_mem (Set.mk_mem_prod hx hy)]
    · rw [Set.indicator_of_notMem hy, sumDensity, Set.indicator_of_notMem fun h => hy h.2]
  rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id]
  simp

theorem integrable_sumDensity :
    Integrable (Function.uncurry sumDensity) (volume.prod volume) := by
  have h : Continuous fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  exact (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
    (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))

/-- The joint density `f(x, y) = x + y` on the unit square. -/
noncomputable def sumDist : JointDist where
  ωX := ((1 : ℝ) : EReal)
  ωY := ((1 : ℝ) : EReal)
  f := sumDensity
  ωX_pos := by exact_mod_cast one_pos
  ωY_pos := by exact_mod_cast one_pos
  f_nonneg := fun x y => Set.indicator_nonneg (fun p hp => add_nonneg hp.1.1 hp.2.1) _
  f_pos := fun x y hx hy => by
    rw [openSupport_coe] at hx hy
    rw [sumDensity, Set.indicator_of_mem
      (Set.mk_mem_prod (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy))]
    exact add_pos hx.1 hy.1
  f_zero := fun x y h => by
    rw [closedSupport_coe] at h
    exact Set.indicator_of_notMem (fun h' => h.elim (fun h1 => h1 h'.1) fun h1 => h1 h'.2) _
  f_cont := by
    rw [openSupport_coe]
    have h : Continuous fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
    refine h.continuousOn.congr fun p hp => ?_
    rw [Function.uncurry, sumDensity, Set.indicator_of_mem
      (Set.mk_mem_prod (Set.Ioo_subset_Icc_self hp.1) (Set.Ioo_subset_Icc_self hp.2))]
  f_int := integrable_sumDensity
  f_one := by
    have hs : (fun x => ∫ y, sumDensity x y) =
        (Set.Icc (0 : ℝ) 1).indicator fun x => x + 1 / 2 := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx, integral_sumDensity_section hx]
      · rw [Set.indicator_of_notMem hx]
        have h0 : ∀ y, sumDensity x y = 0 := fun y => Set.indicator_of_notMem (fun h => hx h.1) _
        simp [h0]
    rw [integral_prod _ integrable_sumDensity]
    change ∫ x, ∫ y, sumDensity x y = 1
    rw [hs, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add intervalIntegral.intervalIntegrable_id
        intervalIntegrable_const, integral_id]
    norm_num

/-- **p. 272** (Krishna), an instance with dependence: under the joint density `x + y` on the unit
square the marginal density of `X` is `x + 1/2`, and `X` and `Y` are not independent. -/
theorem sumDist_not_indep :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, sumDist.margX x = x + 1 / 2) ∧
      ¬ IndepFun Prod.fst Prod.snd sumDist.law := by
  have hX : ∀ x ∈ Set.Icc (0 : ℝ) 1, sumDist.margX x = x + 1 / 2 := fun x hx =>
    integral_sumDensity_section hx
  refine ⟨hX, fun h => ?_⟩
  have hz : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hS : (1 / 4 : ℝ) ∈ openSupport ((1 : ℝ) : EReal) := by rwa [openSupport_coe]
  have h1 := sumDist.indepFun_iff.mp h _ hS _ hS
  have hY : sumDist.margY (1 / 4) = 1 / 4 + 1 / 2 := by
    rw [← integral_sumDensity_section (Set.Ioo_subset_Icc_self hz)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change sumDensity x (1 / 4) = sumDensity (1 / 4) x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [sumDensity, sumDensity,
        Set.indicator_of_mem (Set.mk_mem_prod hx (Set.Ioo_subset_Icc_self hz)),
        Set.indicator_of_mem (Set.mk_mem_prod (Set.Ioo_subset_Icc_self hz) hx),
        add_comm]
    · rw [sumDensity, sumDensity, Set.indicator_of_notMem fun h => hx h.1,
        Set.indicator_of_notMem fun h => hx h.2]
  have hf : sumDist.f (1 / 4) (1 / 4) = 1 / 4 + 1 / 4 := by
    change sumDensity (1 / 4) (1 / 4) = _
    rw [sumDensity, Set.indicator_of_mem
      (Set.mk_mem_prod (Set.Ioo_subset_Icc_self hz) (Set.Ioo_subset_Icc_self hz))]
  rw [hf, hX _ (Set.Ioo_subset_Icc_self hz), hY] at h1
  norm_num at h1

end JointDist

end Krishna.Foundations
