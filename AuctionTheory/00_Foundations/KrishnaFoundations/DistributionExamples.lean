/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.Distributions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform, power and exponential distributions

The distributions used in the examples of Krishna, *Auction Theory*: the uniform distribution on
`[0, w]`, the power distribution `F(x) = x ^ a` on `[0, 1]` for every `a > 0`, and the exponential
distribution on `[0, ∞)` (p. 271), with their densities, distribution functions and means.
-/

namespace Krishna.Foundations

open MeasureTheory Filter Topology

namespace ValueDist

/-! ## The uniform distribution -/

/-- The uniform distribution on `[0, w]`. -/
noncomputable def uniformDist (w : ℝ) (hw : 0 < w) : ValueDist :=
  ofCDF (w : EReal) (by exact_mod_cast hw) (fun x => x / w) (fun _ => 1 / w)
    (fun x _ => (hasDerivAt_id x).div_const w) (fun _ _ => one_div_pos.mpr hw)
    continuousOn_const
    (by
      have h : Continuous fun x : ℝ => x / w := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by
      have h : Continuous fun x : ℝ => x / w := by fun_prop
      rw [upperEnd_coe]
      simpa [hw.ne'] using (h.tendsto w).mono_left nhdsWithin_le_nhds)

@[simp] theorem uniformDist_ω (w : ℝ) (hw : 0 < w) : (uniformDist w hw).ω = w := rfl

theorem uniformDist_f {w : ℝ} (hw : 0 < w) {x : ℝ} (hx : x ∈ Set.Ioo 0 w) :
    (uniformDist w hw).f x = 1 / w := by
  change (openSupport (w : EReal)).indicator (fun _ => 1 / w) x = 1 / w
  rw [openSupport_coe, Set.indicator_of_mem hx]

theorem uniformDist_F {w : ℝ} (hw : 0 < w) {x : ℝ} (hx : x ∈ Set.Icc 0 w) :
    (uniformDist w hw).F x = x / w := by
  rcases hx.1.eq_or_lt with h | h0
  · rw [← h, F_zero, zero_div]
  rcases hx.2.eq_or_lt with h | h1
  · rw [h, F_eq_one _ le_rfl, div_self hw.ne']
  · refine F_eq_of_hasDerivAt (uniformDist w hw) (Φ := fun x => x / w) (fun y hy => ?_) ?_
      ⟨h0, EReal.coe_lt_coe_iff.mpr h1⟩
    · rw [uniformDist_ω, openSupport_coe] at hy
      rw [uniformDist_f hw hy]
      exact (hasDerivAt_id y).div_const w
    · have h : Continuous fun x : ℝ => x / w := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

theorem uniformDist_mean {w : ℝ} (hw : 0 < w) : (uniformDist w hw).mean = w / 2 := by
  rw [mean_eq, uniformDist_ω, openSupport_coe,
    setIntegral_congr_fun measurableSet_Ioo (g := fun x => x * (1 / w))
      (fun x hx => by simp only [uniformDist_f hw hx]),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw.le,
    intervalIntegral.integral_mul_const, integral_id]
  field_simp
  ring

/-- `E[X | X < x] = x / 2` for the uniform distribution. -/
theorem uniformDist_condMeanBelow {w : ℝ} (hw : 0 < w) {x : ℝ} (hx : x ∈ Set.Ioc 0 w) :
    (uniformDist w hw).condMeanBelow x = x / 2 := by
  have h : ∫ t in (0 : ℝ)..x, (uniformDist w hw).F t = ∫ t in (0 : ℝ)..x, t / w :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hx.1.le] at ht
      exact uniformDist_F hw ⟨ht.1, ht.2.trans hx.2⟩
  have h2 := (equation_A_2 (uniformDist w hw) hx.1).2
  rw [h, uniformDist_F hw ⟨hx.1.le, hx.2⟩, intervalIntegral.integral_div, integral_id] at h2
  have := hx.1.ne'
  field_simp at h2
  apply mul_left_cancel₀ this
  linarith

/-! ## The power distributions -/

/-- The distribution `F(x) = x ^ a` on `[0, 1]`, for any `a > 0`. -/
noncomputable def powerDist (a : ℝ) (ha : 0 < a) : ValueDist :=
  ofCDF ((1 : ℝ) : EReal) (by exact_mod_cast one_pos) (fun x => x ^ a)
    (fun x => a * x ^ (a - 1))
    (fun _ hx => Real.hasDerivAt_rpow_const (Or.inl hx.1.ne'))
    (fun _ hx => mul_pos ha (Real.rpow_pos_of_pos hx.1 _))
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx => Or.inl hx.1.ne'))
    (by
      have h := (Real.continuous_rpow_const ha.le).tendsto 0
      rw [Real.zero_rpow ha.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds)
    (by
      have h := (Real.continuous_rpow_const ha.le).tendsto 1
      rw [Real.one_rpow] at h
      rw [upperEnd_coe]
      exact h.mono_left nhdsWithin_le_nhds)

@[simp] theorem powerDist_ω (a : ℝ) (ha : 0 < a) : (powerDist a ha).ω = ((1 : ℝ) : EReal) := rfl

theorem powerDist_f {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    (powerDist a ha).f x = a * x ^ (a - 1) := by
  change (openSupport ((1 : ℝ) : EReal)).indicator (fun x => a * x ^ (a - 1)) x = _
  rw [openSupport_coe, Set.indicator_of_mem hx]

theorem powerDist_F {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (powerDist a ha).F x = x ^ a := by
  rcases hx.1.eq_or_lt with h | h0
  · rw [← h, F_zero, Real.zero_rpow ha.ne']
  rcases hx.2.eq_or_lt with h | h1
  · rw [h, F_eq_one _ le_rfl, Real.one_rpow]
  · refine F_eq_of_hasDerivAt (powerDist a ha) (Φ := fun x => x ^ a) (fun y hy => ?_) ?_
      ⟨h0, EReal.coe_lt_coe_iff.mpr h1⟩
    · rw [powerDist_ω, openSupport_coe] at hy
      rw [powerDist_f ha hy]
      exact Real.hasDerivAt_rpow_const (Or.inl hy.1.ne')
    · have h := (Real.continuous_rpow_const ha.le).tendsto 0
      rw [Real.zero_rpow ha.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds

theorem powerDist_mean {a : ℝ} (ha : 0 < a) : (powerDist a ha).mean = a / (a + 1) := by
  rw [mean_eq, powerDist_ω, openSupport_coe,
    setIntegral_congr_fun measurableSet_Ioo (g := fun x => a * x ^ a) (fun x hx => ?_),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.one_rpow, Real.zero_rpow (by linarith)]
  · ring
  · simp only [powerDist_f ha hx]
    rw [Real.rpow_sub_one hx.1.ne']
    have := hx.1.ne'
    field_simp

/-- `E[X | X < x] = a x / (a + 1)` for `F(x) = x ^ a`. -/
theorem powerDist_condMeanBelow {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    (powerDist a ha).condMeanBelow x = a / (a + 1) * x := by
  have h : ∫ t in (0 : ℝ)..x, (powerDist a ha).F t = ∫ t in (0 : ℝ)..x, t ^ a :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hx.1.le] at ht
      exact powerDist_F ha ⟨ht.1, ht.2.trans hx.2⟩
  have h2 := (equation_A_2 (powerDist a ha) hx.1).2
  rw [h, powerDist_F ha ⟨hx.1.le, hx.2⟩, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), Real.rpow_add_one hx.1.ne'] at h2
  have h3 := (Real.rpow_pos_of_pos hx.1 a).ne'
  have h4 : a + 1 ≠ 0 := by linarith
  apply mul_left_cancel₀ h3
  rw [h2]
  field_simp
  ring

/-! ## The exponential distribution -/

/-- **p. 271** (Krishna). The exponential distribution with parameter `r > 0`. -/
noncomputable def expDist (r : ℝ) (hr : 0 < r) : ValueDist :=
  ofCDF ⊤ (by simp) (fun x => 1 - Real.exp (-(r * x))) (fun x => r * Real.exp (-(r * x)))
    (fun x _ => (((hasDerivAt_id x).const_mul r).fun_neg.exp.const_sub 1).congr_deriv (by
      simp only [id_eq]; ring))
    (fun _ _ => mul_pos hr (Real.exp_pos _)) (by fun_prop)
    (by
      have h : Continuous fun x : ℝ => 1 - Real.exp (-(r * x)) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by
      rw [upperEnd_top]
      have h : Tendsto (fun x : ℝ => Real.exp (-(r * x))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
      simpa using h.const_sub 1)

@[simp] theorem expDist_ω (r : ℝ) (hr : 0 < r) : (expDist r hr).ω = ⊤ := rfl

theorem expDist_f {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    (expDist r hr).f x = r * Real.exp (-(r * x)) := by
  change (openSupport ⊤).indicator (fun x => r * Real.exp (-(r * x))) x = _
  rw [openSupport_top, Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]

/-- **p. 271** (Krishna). `F(x) = 1 - exp(-r x)` for the exponential distribution. -/
theorem expDist_F {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expDist r hr).F x = 1 - Real.exp (-(r * x)) := by
  rcases hx.eq_or_lt with h | h0
  · rw [← h, F_zero]; simp
  · refine F_eq_of_hasDerivAt _ (Φ := fun x => 1 - Real.exp (-(r * x))) (fun y hy => ?_) ?_
      ⟨h0, EReal.coe_lt_top x⟩
    · rw [expDist_f hr hy.1]
      exact (((hasDerivAt_id y).const_mul r).fun_neg.exp.const_sub 1).congr_deriv (by
        simp only [id_eq]; ring)
    · have h : Continuous fun x : ℝ => 1 - Real.exp (-(r * x)) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

end ValueDist

end Krishna.Foundations
