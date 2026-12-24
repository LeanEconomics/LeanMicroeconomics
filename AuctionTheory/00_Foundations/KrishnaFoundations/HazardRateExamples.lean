/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.HazardRates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A hazard rate that does not tend to infinity at a finite upper end

Krishna, *Auction Theory*, p. 271, remarks that the hazard rate tends to infinity at `ω`. The
exponential distribution refutes this for `ω = ∞` (`hazardRate_tendsto_printed_false`). Here
`ω = 1` and the density extends to a continuous function on `[0, 1]`, as the book assumes: with
`u = 1 / (1 - x)`, the hazard rate is `1 + u² (1 + sin u)`, which equals `1` whenever
`sin u = -1`, hence arbitrarily close to `x = 1`.
-/

namespace Krishna.Foundations

open MeasureTheory Filter Topology

/-- The hazard rate `1 + u² (1 + sin u)`, `u = 1 / (1 - x)`. -/
noncomputable def oscHazard (x : ℝ) : ℝ :=
  1 + ((1 - x)⁻¹) ^ 2 * (1 + Real.sin (1 - x)⁻¹)

/-- An antiderivative of `oscHazard`. -/
noncomputable def oscPrimitive (x : ℝ) : ℝ := x + (1 - x)⁻¹ - Real.cos (1 - x)⁻¹

theorem oscHazard_ge_one (x : ℝ) : 1 ≤ oscHazard x := by
  have h1 := Real.neg_one_le_sin (1 - x)⁻¹
  have h2 : 0 ≤ ((1 - x)⁻¹) ^ 2 * (1 + Real.sin (1 - x)⁻¹) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  unfold oscHazard; linarith

theorem oscHazard_continuousOn : ContinuousOn oscHazard (Set.Iio 1) := by
  have h : ContinuousOn (fun x : ℝ => (1 - x)⁻¹) (Set.Iio 1) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun x hx => (sub_pos.mpr hx).ne'
  exact continuousOn_const.add ((h.pow 2).mul
    (continuousOn_const.add (Real.continuous_sin.comp_continuousOn h)))

theorem hasDerivAt_oscPrimitive {x : ℝ} (hx : x < 1) :
    HasDerivAt oscPrimitive (oscHazard x) x := by
  have h0 : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  have h1 : HasDerivAt (fun x : ℝ => (1 - x)⁻¹) (((1 - x)⁻¹) ^ 2) x :=
    (((hasDerivAt_id x).const_sub 1).fun_inv h0).congr_deriv (by simp [inv_pow])
  exact (((hasDerivAt_id x).add h1).sub h1.cos).congr_deriv (by unfold oscHazard; ring)

theorem oscHazard_integral {x : ℝ} (h0 : 0 ≤ x) (hx : x < 1) :
    IntervalIntegrable oscHazard volume 0 x ∧
      ∫ t in (0 : ℝ)..x, oscHazard t = oscPrimitive x - oscPrimitive 0 := by
  have hsub : Set.uIcc 0 x ⊆ Set.Iio 1 := by
    rw [Set.uIcc_of_le h0]; exact fun t ht => ht.2.trans_lt hx
  have hi : IntervalIntegrable oscHazard volume 0 x :=
    (oscHazard_continuousOn.mono hsub).intervalIntegrable
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_oscPrimitive (hsub ht)) hi⟩

theorem tendsto_inv_one_sub : Tendsto (fun x : ℝ => (1 - x)⁻¹) (𝓝[<] 1) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have h : Continuous fun x : ℝ => 1 - x := by fun_prop
    simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr (Set.mem_Iio.mp hx)

theorem oscPrimitive_ge {x : ℝ} (h0 : 0 ≤ x) : (1 - x)⁻¹ - 3 ≤ oscPrimitive x - oscPrimitive 0 := by
  have h1 := Real.cos_le_one (1 - x)⁻¹
  have h2 := Real.neg_one_le_cos (1 - (0 : ℝ))⁻¹
  unfold oscPrimitive
  norm_num at h2 ⊢
  linarith

/-- **p. 271** (Krishna). The printed remark "as `x → ω`, `λ(x) → ∞`" is false also for a finite
upper end and a density that extends continuously to the closed support `[0, 1]`: the hazard
rate of this distribution equals `1` arbitrarily close to `1`. -/
theorem hazardRate_tendsto_printed_false_finite :
    ∃ D : ValueDist, D.ω = ((1 : ℝ) : EReal) ∧
      (∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) ∧ ∀ x ∈ Set.Ioo 0 1, D.f x = g x) ∧
      (∃ᶠ x in 𝓝[<] (1 : ℝ), D.hazardRate x = 1) ∧
      ¬ Tendsto D.hazardRate (upperEnd D.ω) atTop := by
  have hS : openSupport ((1 : ℝ) : EReal) = Set.Ioo 0 1 := openSupport_coe 1
  have hdiv : Tendsto (fun x => ∫ t in (0 : ℝ)..x, oscHazard t) (𝓝[<] 1) atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-3) tendsto_inv_one_sub)
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    rw [(oscHazard_integral hx.1.le hx.2).2]
    exact oscPrimitive_ge hx.1.le
  obtain ⟨D, hω, hD⟩ := ValueDist.exists_dist_of_hazardRate (ω := ((1 : ℝ) : EReal))
    (by exact_mod_cast one_pos) (lam := oscHazard)
    (by rw [hS]; exact oscHazard_continuousOn.mono fun x hx => hx.2)
    (fun x _ => zero_lt_one.trans_le (oscHazard_ge_one x))
    (fun x hx => by rw [hS] at hx; exact (oscHazard_integral hx.1.le hx.2).1)
    (by rw [upperEnd_coe]; exact hdiv)
  rw [hS] at hD
  have hfreq : ∃ᶠ x in 𝓝[<] (1 : ℝ), D.hazardRate x = 1 := by
    set y : ℕ → ℝ := fun n => 3 * Real.pi / 2 + (n + 1 : ℕ) * (2 * Real.pi) with hy
    have hy1 : ∀ n, 1 < y n := fun n => by
      have := Real.two_le_pi
      have h2 : 0 ≤ ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by positivity
      simp only [hy]; linarith
    have hyt : Tendsto y atTop atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat 1)).atTop_mul_const (by positivity))
    have hx : Tendsto (fun n => 1 - (y n)⁻¹) atTop (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa using (tendsto_inv_atTop_zero.comp hyt).const_sub 1
      · exact sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans (hy1 n)))
    refine hx.frequently (Eventually.of_forall fun n => ?_).frequently
    have hy0 := zero_lt_one.trans (hy1 n)
    rw [(hD _ ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ (hy1 n)), sub_lt_self _ (inv_pos.mpr hy0)⟩).1]
    have hsin : Real.sin (y n) = -1 := by
      simp only [hy]
      rw [Real.sin_add_nat_mul_two_pi, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    unfold oscHazard
    rw [sub_sub_cancel, inv_inv, hsin]
    norm_num
  refine ⟨D, hω, ?_, hfreq, fun h => ?_⟩
  · -- the continuous extension of the density, with value `0` at `1`
    set g : ℝ → ℝ := fun x => oscHazard x * Real.exp (-(oscPrimitive x - oscPrimitive 0)) with hg
    have hg1 : Tendsto g (𝓝[<] 1) (𝓝 0) := by
      have hb : Tendsto (fun u : ℝ => (Real.exp 3) * (Real.exp (-u) + 2 * (u ^ 2 * Real.exp (-u))))
          atTop (𝓝 0) := by
        have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.add (h2.const_mul 2)).const_mul
          (Real.exp 3)
      refine squeeze_zero' ?_ ?_ (hb.comp tendsto_inv_one_sub)
      · exact Eventually.of_forall fun x =>
          mul_nonneg (zero_le_one.trans (oscHazard_ge_one x)) (Real.exp_pos _).le
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
        have h1 := Real.exp_le_exp.mpr (neg_le_neg (oscPrimitive_ge hx.1.le))
        have h2 : oscHazard x ≤ 1 + 2 * ((1 - x)⁻¹) ^ 2 := by
          have := Real.sin_le_one (1 - x)⁻¹
          unfold oscHazard
          nlinarith [sq_nonneg (1 - x)⁻¹]
        calc g x ≤ (1 + 2 * ((1 - x)⁻¹) ^ 2) * Real.exp (-((1 - x)⁻¹ - 3)) :=
              mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
          _ = _ := by
              rw [show -((1 - x)⁻¹ - 3) = 3 + -(1 - x)⁻¹ by ring, Real.exp_add]
              simp only [Function.comp]; ring
    have hgc : ContinuousOn g (Set.Iio 1) := by
      have hp : ContinuousOn oscPrimitive (Set.Iio 1) := fun x hx =>
        (hasDerivAt_oscPrimitive hx).continuousAt.continuousWithinAt
      exact oscHazard_continuousOn.mul
        (Real.continuous_exp.comp_continuousOn (hp.sub continuousOn_const).neg)
    refine ⟨Function.update g 1 0, ?_, fun x hx => ?_⟩
    · intro x hx
      rcases hx.2.eq_or_lt with h1 | h1
      · subst h1
        rw [continuousWithinAt_update_same]
        refine hg1.mono_left (nhdsWithin_mono _ fun t ht => ?_)
        exact lt_of_le_of_ne ht.1.2 ht.2
      · have h2 : ContinuousAt g x := hgc.continuousAt (Iio_mem_nhds h1)
        refine (h2.congr ?_).continuousWithinAt
        filter_upwards [Iio_mem_nhds h1] with t ht
        exact (Function.update_of_ne (ne_of_lt ht) _ _).symm
    · rw [Function.update_of_ne (ne_of_lt hx.2)]
      obtain ⟨h1, h2⟩ := hD x hx
      have h3 := D.one_sub_F_pos (x := x) (by rw [hω]; exact_mod_cast hx.2)
      rw [ValueDist.hazardRate, div_eq_iff h3.ne'] at h1
      rw [h1, h2, sub_sub_cancel, (oscHazard_integral hx.1.le hx.2).2]
  · rw [hω, upperEnd_coe] at h
    obtain ⟨x, h1, h2⟩ := (hfreq.and_eventually (h.eventually_gt_atTop 1)).exists
    rw [h1] at h2
    exact lt_irrefl _ h2

end Krishna.Foundations
