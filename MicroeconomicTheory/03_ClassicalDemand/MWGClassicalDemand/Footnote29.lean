/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGClassicalDemand.Footnote29Dual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LeftRightNhds

/-! Equal-revenue tax misranking for MWG Footnote 29. -/

namespace MWG.ClassicalDemand

open MWG.ConsumerChoice Kreps.PreferenceProperties Filter Topology Asymptotics MeasureTheory

/-! ## The rational witness and its elementary arithmetic -/

/-- Exponent `α = 1/10`. -/
noncomputable def fn29α : ℝ := 1 / 10

/-- Parameter `β = 1`. -/
noncomputable def fn29β : ℝ := 1

/-- Base prices `p⁰ = (1, 1, 1)`. -/
noncomputable def fn29p0 : Fin 3 → ℝ := ![1, 1, 1]

/-- Initial wealth `w = 15/4` (full income `W = w + 1 = 19/4`). -/
noncomputable def fn29w : ℝ := 15 / 4

/-- Price path for tax 1 on good 1: `p¹(t) = (1 + t, 1, 1)`. -/
noncomputable def fn29p1 (t : ℝ) : Fin 3 → ℝ := priceLine fn29p0 0 (1 + t)

/-- Price path for tax 2 on good 2: `p²(s) = (1, 1 + s, 1)`. -/
noncomputable def fn29p2 (s : ℝ) : Fin 3 → ℝ := priceLine fn29p0 1 (1 + s)

/-- Equal-revenue tax rate on good 1 for revenue `T`. -/
noncomputable def fn29τ1 (T : ℝ) : ℝ := 40 * T / (19 - 40 * T)

/-- Equal-revenue tax rate on good 2 (small-tax branch) for revenue `T`. -/
noncomputable def fn29τ2 (T : ℝ) : ℝ := 2 * T / (1 - 2 * T + Real.sqrt (1 - 4 * T))

theorem fn29α_pos : 0 < fn29α := by norm_num [fn29α]
theorem fn29α_lt : fn29α < 1 := by norm_num [fn29α]
theorem fn29β_pos : 0 < fn29β := by norm_num [fn29β]
theorem fn29w_pos : 0 < fn29w := by norm_num [fn29w]

theorem fn29p0_one : fn29p0 1 = 1 := by simp [fn29p0]
theorem fn29p0_two : fn29p0 2 = 1 := by simp [fn29p0]

theorem fn29p0_pos : StrictlyPositive fn29p0 := by
  intro l
  fin_cases l <;> norm_num [fn29p0]

theorem fn29p1_pos {t : ℝ} (ht : 0 ≤ t) : StrictlyPositive (fn29p1 t) := by
  intro l
  fin_cases l <;> simp [fn29p1, fn29p0, priceLine]
  linarith

theorem fn29p2_pos {s : ℝ} (hs : 0 ≤ s) : StrictlyPositive (fn29p2 s) := by
  intro l
  fin_cases l <;> simp [fn29p2, fn29p0, priceLine]
  linarith

theorem fn29_fullIncome_p0 : fn29FullIncome fn29β fn29p0 fn29w = 19 / 4 := by
  norm_num [fn29FullIncome, fn29β, fn29p0, fn29w]

theorem fn29_critWealth_p0 : fn29CritWealth fn29α fn29β fn29p0 = 11 / 9 := by
  norm_num [fn29CritWealth, fn29α, fn29β, fn29p0]

theorem fn29_w_gt_crit : fn29CritWealth fn29α fn29β fn29p0 < fn29w := by
  rw [fn29_critWealth_p0, fn29w]
  norm_num

/-- For `0 < T ≤ 1/8`, the tax rate on good 1 is positive. -/
theorem fn29τ1_pos {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) : 0 < fn29τ1 T := by
  unfold fn29τ1
  exact div_pos (by linarith) (by linarith)

/-- For `0 < T ≤ 1/8`, the tax rate on good 1 is at most `1`. -/
theorem fn29τ1_le {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) : fn29τ1 T ≤ 1 := by
  unfold fn29τ1
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 19 - 40 * T)]
  linarith

/-- For `0 < T ≤ 1/8`, the tax rate on good 2 is positive. -/
theorem fn29τ2_pos {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) : 0 < fn29τ2 T := by
  unfold fn29τ2
  have hs : 0 ≤ Real.sqrt (1 - 4 * T) := Real.sqrt_nonneg _
  exact div_pos (by linarith) (by linarith)

/-- For `0 < T ≤ 1/8`, the tax rate on good 2 is at most `1/3`. -/
theorem fn29τ2_le {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) : fn29τ2 T ≤ 1 / 3 := by
  unfold fn29τ2
  have hs : 0 ≤ Real.sqrt (1 - 4 * T) := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - 2 * T + Real.sqrt (1 - 4 * T))]
  linarith

/-- Rationalized form of `fn29τ2`. -/
theorem fn29τ2_rationalized {T : ℝ} (hT : T ≠ 0) (hT' : T ≤ 1 / 4) :
    fn29τ2 T = (1 - 2 * T - Real.sqrt (1 - 4 * T)) / (2 * T) := by
  have hnn : 0 ≤ 1 - 4 * T := by linarith
  have hs : Real.sqrt (1 - 4 * T) ^ 2 = 1 - 4 * T := Real.sq_sqrt hnn
  have hden : 1 - 2 * T + Real.sqrt (1 - 4 * T) ≠ 0 := by
    intro h
    have h' : Real.sqrt (1 - 4 * T) = 2 * T - 1 := by linarith
    nlinarith [Real.sqrt_nonneg (1 - 4 * T)]
  unfold fn29τ2
  rw [div_eq_div_iff hden (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hT)]
  nlinarith [hs]

/-- `1 + τ₁(T) = 19/(19 - 40T)`. -/
theorem fn29_one_add_τ1 {T : ℝ} (hT' : T ≤ 1 / 8) :
    1 + fn29τ1 T = 19 / (19 - 40 * T) := by
  have hd : (19 - 40 * T) ≠ 0 := by linarith
  unfold fn29τ1
  field_simp [hd]
  ring

/-- `1/(1 + τ₂(T)) = (1 + √(1 - 4T))/2`. -/
theorem fn29_one_add_τ2_inv {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    1 / (1 + fn29τ2 T) = (1 + Real.sqrt (1 - 4 * T)) / 2 := by
  have hs : Real.sqrt (1 - 4 * T) ^ 2 = 1 - 4 * T := Real.sq_sqrt (by linarith)
  have hS : 0 ≤ Real.sqrt (1 - 4 * T) := Real.sqrt_nonneg _
  have hden : 0 < 1 - 2 * T + Real.sqrt (1 - 4 * T) := by linarith
  have hnum : 0 < 1 + Real.sqrt (1 - 4 * T) := by linarith
  have hstep : 1 + fn29τ2 T =
      (1 + Real.sqrt (1 - 4 * T)) / (1 - 2 * T + Real.sqrt (1 - 4 * T)) := by
    unfold fn29τ2
    calc
      1 + 2 * T / (1 - 2 * T + Real.sqrt (1 - 4 * T)) =
          (1 - 2 * T + Real.sqrt (1 - 4 * T)) /
              (1 - 2 * T + Real.sqrt (1 - 4 * T)) +
            2 * T / (1 - 2 * T + Real.sqrt (1 - 4 * T)) := by
        rw [div_self hden.ne']
      _ = ((1 - 2 * T + Real.sqrt (1 - 4 * T)) + 2 * T) /
            (1 - 2 * T + Real.sqrt (1 - 4 * T)) := by
        rw [← add_div]
      _ = (1 + Real.sqrt (1 - 4 * T)) /
            (1 - 2 * T + Real.sqrt (1 - 4 * T)) := by
        congr 1
        ring
  rw [hstep, one_div_div, div_eq_iff hnum.ne']
  nlinarith [hs]

/-! ## The two interior-regime checks along the price paths -/

/-- Interior-regime check along tax 1's price path. -/
theorem fn29_crit_p1 (t : ℝ) : fn29CritWealth fn29α fn29β (fn29p1 t) = 11 / 9 := by
  norm_num [fn29CritWealth, fn29α, fn29β, fn29p1, fn29p0, priceLine]

/-- Critical wealth along tax 2's price path. -/
theorem fn29_crit_p2_eq (s : ℝ) :
    fn29CritWealth fn29α fn29β (fn29p2 s) = (11 / 9) * (1 / (1 + s)) := by
  norm_num [fn29CritWealth, fn29α, fn29β, fn29p2, fn29p0, priceLine]

/-- Interior-regime check along tax 2's price path for `0 < T ≤ 1/8`. -/
theorem fn29_crit_p2 {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29CritWealth fn29α fn29β (fn29p2 (fn29τ2 T)) < fn29w := by
  have hτ0 := fn29τ2_pos hT hT'
  have hx : (0 : ℝ) < 1 + fn29τ2 T := by linarith
  rw [fn29_crit_p2_eq (fn29τ2 T), fn29w]
  have hle : 1 / (1 + fn29τ2 T) ≤ 1 := by
    rw [div_le_iff₀ hx]
    linarith
  linarith

/-- Along tax 1's line, the demand for good 1 is `19/(40 s)`. -/
theorem fn29_demand1_line {s : ℝ} (hs : 0 < s) :
    fn29Demand fn29α fn29β (priceLine fn29p0 0 s) fn29w 0 = 19 / (40 * s) := by
  have hcrit : fn29CritWealth fn29α fn29β (priceLine fn29p0 0 s) = 11 / 9 := by
    norm_num [fn29CritWealth, fn29α, fn29β, fn29p0, priceLine]
  have hc : fn29CritWealth fn29α fn29β (priceLine fn29p0 0 s) ≤ fn29w := by
    rw [hcrit, fn29w]
    norm_num
  have hW : fn29FullIncome fn29β (priceLine fn29p0 0 s) fn29w = 19 / 4 := by
    norm_num [fn29FullIncome, fn29β, fn29p0, priceLine, fn29w]
  rw [fn29Demand_interior fn29α_pos fn29α_lt fn29β_pos (priceLine_pos fn29p0_pos 0 hs) hc, hW]
  have h0 : (priceLine fn29p0 0 s) 0 = s := by simp [priceLine]
  rw [h0]
  simp only [fn29_vec3_zero, fn29α]
  field_simp
  ring

/-- Along tax 2's line, the demand for good 2 is `1/s²`. -/
theorem fn29_demand2_line {s : ℝ} (hs1 : 1 ≤ s) :
    fn29Demand fn29α fn29β (priceLine fn29p0 1 s) fn29w 1 = 1 / s ^ 2 := by
  have hs : (0 : ℝ) < s := by linarith
  have hcrit : fn29CritWealth fn29α fn29β (priceLine fn29p0 1 s) = (11 / 9) * (1 / s) := by
    norm_num [fn29CritWealth, fn29α, fn29β, fn29p0, priceLine]
  have hc : fn29CritWealth fn29α fn29β (priceLine fn29p0 1 s) ≤ fn29w := by
    rw [hcrit, fn29w]
    have hle : 1 / s ≤ 1 := by
      rw [div_le_iff₀ hs]
      linarith
    linarith
  rw [fn29Demand_interior fn29α_pos fn29α_lt fn29β_pos (priceLine_pos fn29p0_pos 1 hs) hc]
  have h1 : (priceLine fn29p0 1 s) 1 = s := by simp [priceLine]
  have h2 : (priceLine fn29p0 1 s) 2 = 1 := by simp [fn29p0, priceLine]
  have hb : fn29β = 1 := rfl
  simp only [fn29_vec3_one]
  rw [h1, h2, hb]
  norm_num

/-- The demand vector along tax 1's price path. -/
theorem fn29_demand1 {t : ℝ} (ht : 0 ≤ t) :
    fn29Demand fn29α fn29β (fn29p1 t) fn29w = ![19 / (40 * (1 + t)), 1, 91 / 40] := by
  have hc : fn29CritWealth fn29α fn29β (fn29p1 t) ≤ fn29w := by
    rw [fn29_crit_p1 t, fn29w]
    norm_num
  have hW : fn29FullIncome fn29β (fn29p1 t) fn29w = 19 / 4 := by
    norm_num [fn29FullIncome, fn29β, fn29p1, fn29p0, priceLine, fn29w]
  rw [fn29Demand_interior fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht) hc, hW]
  simp only [fn29α, fn29β, fn29p1, fn29p0, priceLine]
  funext l
  fin_cases l
  · simp
    field_simp
    ring_nf
  · simp
  · simp [fn29_vec3_two]
    norm_num

/-- Demand on good 1 along tax 1's price path. -/
theorem fn29_demand1_zero {t : ℝ} (ht : 0 ≤ t) :
    fn29Demand fn29α fn29β (fn29p1 t) fn29w 0 = 19 / (40 * (1 + t)) :=
  fn29_demand1_line (s := 1 + t) (by linarith)

/-- Demand on good 2 along tax 2's price path. -/
theorem fn29_demand2_one {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 = 1 / (1 + fn29τ2 T) ^ 2 :=
  fn29_demand2_line (s := 1 + fn29τ2 T) (by have := fn29τ2_pos hT hT'; linarith)

/-- Equal-revenue identity for tax 1: `τ₁(T) x₁(p¹(τ₁(T)), w) = T`. -/
theorem fn29_revenue1 {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29τ1 T * fn29Demand fn29α fn29β (fn29p1 (fn29τ1 T)) fn29w 0 = T := by
  have hτ := fn29τ1_pos hT hT'
  rw [fn29_demand1_zero hτ.le, fn29_one_add_τ1 hT']
  have hd : (19 - 40 * T) ≠ 0 := by linarith
  unfold fn29τ1
  field_simp [hd]

/-- Equal-revenue identity for tax 2: `τ₂(T) x₂(p²(τ₂(T)), w) = T`. -/
theorem fn29_revenue2 {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 = T := by
  have hs : Real.sqrt (1 - 4 * T) ^ 2 = 1 - 4 * T := Real.sq_sqrt (by linarith)
  have hinv := fn29_one_add_τ2_inv hT hT'
  have hden : (0 : ℝ) < 1 - 2 * T + Real.sqrt (1 - 4 * T) := by
    have hS : 0 ≤ Real.sqrt (1 - 4 * T) := Real.sqrt_nonneg _
    linarith
  rw [fn29_demand2_one hT hT']
  have hnum : 1 + Real.sqrt (1 - 4 * T) ≠ 0 := by
    have hS : 0 ≤ Real.sqrt (1 - 4 * T) := Real.sqrt_nonneg _
    linarith
  have hkey : fn29τ2 T * (1 / (1 + fn29τ2 T)) ^ 2 = T := by
    have hstep := fn29_one_add_τ2_inv hT hT'
    have hsquare : (1 + Real.sqrt (1 - 4 * T)) ^ 2 =
        2 * (1 - 2 * T + Real.sqrt (1 - 4 * T)) := by
      calc
        (1 + Real.sqrt (1 - 4 * T)) ^ 2 =
            1 + 2 * Real.sqrt (1 - 4 * T) + Real.sqrt (1 - 4 * T) ^ 2 := by ring
        _ = 1 + 2 * Real.sqrt (1 - 4 * T) + (1 - 4 * T) := by rw [hs]
        _ = 2 * (1 - 2 * T + Real.sqrt (1 - 4 * T)) := by ring
    have hrecip : 1 / (1 + fn29τ2 T) =
        (1 - 2 * T + Real.sqrt (1 - 4 * T)) / (1 + Real.sqrt (1 - 4 * T)) := by
      rw [hstep]
      field_simp [hnum, hden.ne']
      simpa only [mul_comm T 2] using hsquare
    calc
      fn29τ2 T * (1 / (1 + fn29τ2 T)) ^ 2 =
          (2 * T / (1 - 2 * T + Real.sqrt (1 - 4 * T))) *
            ((1 - 2 * T + Real.sqrt (1 - 4 * T)) /
              (1 + Real.sqrt (1 - 4 * T))) ^ 2 := by
        rw [hrecip, fn29τ2]
      _ = 2 * T * (1 - 2 * T + Real.sqrt (1 - 4 * T)) /
          (1 + Real.sqrt (1 - 4 * T)) ^ 2 := by
        field_simp [hnum, hden.ne']
      _ = T := by
        rw [hsquare]
        rw [mul_div_mul_right (2 * T) 2 hden.ne']
        norm_num
  have hsq : (1 / (1 + fn29τ2 T)) ^ 2 = 1 / (1 + fn29τ2 T) ^ 2 := by
    rw [div_pow, one_pow]
  rw [← hsq]
  exact hkey

/-! ## Closed forms of the three deadweight losses in the tax rate -/

/-- `DWL₁^{EV}(t) = -t x₁(p¹, w) - EV(p⁰, p¹, w)`. -/
noncomputable def fn29DwlEV1 (t : ℝ) : ℝ :=
  19 / 4 * (1 - t / (10 * (1 + t)) - (1 + t) ^ (-(1 / 10 : ℝ)))

/-- `DWL₁^{CV}(t) = -CV(p⁰, p¹, w) - t h₁(p¹, u⁰)`. -/
noncomputable def fn29DwlCV1 (t : ℝ) : ℝ :=
  19 / 4 * ((1 + t) ^ (1 / 10 : ℝ) - 1) - 19 * t / 40 * (1 + t) ^ (-(9 / 10 : ℝ))

/-- `DWL₁^{AV}(t) = -AV(p⁰, p¹, w) - t x₁(p¹, w)`. -/
noncomputable def fn29DwlAV1 (t : ℝ) : ℝ :=
  19 / 40 * Real.log (1 + t) - 19 * t / (40 * (1 + t))

/-- `DWL₂^{EV}(s) = -s x₂(p², w) - EV(p⁰, p², w)`. -/
noncomputable def fn29DwlEV2 (s : ℝ) : ℝ := (s / (1 + s)) ^ 2

/-- `DWL₂^{CV}(s) = -CV(p⁰, p², w) - s h₂(p², u⁰)`. -/
noncomputable def fn29DwlCV2 (s : ℝ) : ℝ := (s / (1 + s)) ^ 2

/-- `DWL₂^{AV}(s) = -AV(p⁰, p², w) - s x₂(p², w)`. -/
noncomputable def fn29DwlAV2 (s : ℝ) : ℝ := (s / (1 + s)) ^ 2

/-! ## The closed-form indirect utility and expenditure along the two price paths -/

/-- Self-expenditure at `p⁰` is `w` (equation (3.E.1)). -/
theorem fn29_exp_self_p0 :
    expenditure (fn29Utility fn29α fn29β) fn29p0
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) = fn29w :=
  equation_3_E_1_left (representsOn_utilityPref _ _)
    (fn29Utility_continuousOn fn29α_pos.le fn29α_lt.le)
    (fn29Utility_lns fn29α_pos fn29α_lt fn29β_pos) fn29p0_pos fn29w_pos.le

/-- The interior constant along tax 1's price path. -/
theorem fn29_const_p1 {t : ℝ} (ht : 0 ≤ t) :
    fn29Const fn29α (fn29p1 t) = fn29Const fn29α fn29p0 * (1 + t) ^ (-(1 / 10 : ℝ)) := by
  have hx : (0 : ℝ) < 1 + t := by linarith
  have hp0 : fn29p1 t 0 = 1 + t := by simp [fn29p1, priceLine]
  have hp2 : fn29p1 t 2 = 1 := by simp [fn29p1, fn29p0, priceLine]
  have hq0 : fn29p0 0 = 1 := by simp [fn29p0]
  have hq2 : fn29p0 2 = 1 := fn29p0_two
  unfold fn29Const
  unfold fn29α
  rw [hp0, hp2, hq0, hq2]
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1 / 10) (by linarith : (0 : ℝ) ≤ 1 + t),
    Real.rpow_neg hx.le]
  simp only [div_one]
  ring

/-- Indirect utility at `p⁰` (interior regime). -/
theorem fn29_indirect_p0 :
    fn29Indirect fn29α fn29β fn29p0 fn29w = fn29Const fn29α fn29p0 * (19 / 4) := by
  rw [fn29Indirect, ite_eq_right (not_le.mpr fn29_w_gt_crit), fn29_fullIncome_p0]

/-- Indirect utility along tax 1's price path. -/
theorem fn29_indirect_p1 {t : ℝ} (ht : 0 ≤ t) :
    fn29Indirect fn29α fn29β (fn29p1 t) fn29w =
      fn29Const fn29α fn29p0 * (19 / 4) * (1 + t) ^ (-(1 / 10 : ℝ)) := by
  have hc : ¬ fn29w ≤ fn29CritWealth fn29α fn29β (fn29p1 t) := by
    rw [fn29_crit_p1 t, fn29w]
    norm_num
  have hW : fn29FullIncome fn29β (fn29p1 t) fn29w = 19 / 4 := by
    norm_num [fn29FullIncome, fn29β, fn29p1, fn29p0, priceLine, fn29w]
  rw [fn29Indirect, ite_eq_right hc, fn29_const_p1 ht, hW]
  ring

/-- Indirect utility along tax 2's price path. -/
theorem fn29_indirect_p2 {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29Indirect fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w =
      fn29Const fn29α fn29p0 * (fn29w + 1 / (1 + fn29τ2 T)) := by
  have hc : ¬ fn29w ≤ fn29CritWealth fn29α fn29β (fn29p2 (fn29τ2 T)) :=
    not_le.mpr (fn29_crit_p2 hT hT')
  have hC : fn29Const fn29α (fn29p2 (fn29τ2 T)) = fn29Const fn29α fn29p0 := by
    norm_num [fn29Const, fn29α, fn29p2, fn29p0, priceLine]
  have hF : fn29FullIncome fn29β (fn29p2 (fn29τ2 T)) fn29w = fn29w + 1 / (1 + fn29τ2 T) := by
    have hp1 : (fn29p2 (fn29τ2 T)) 1 = 1 + fn29τ2 T := by simp [fn29p2, priceLine]
    have hp2 : (fn29p2 (fn29τ2 T)) 2 = 1 := by simp [fn29p2, fn29p0, priceLine]
    have hb : fn29β = 1 := rfl
    unfold fn29FullIncome
    rw [hp1, hp2, hb]
    ring
  rw [fn29Indirect, ite_eq_right hc, hC, hF]

/-- Expenditure at `p⁰` for utility levels attained along tax 2's path. -/
theorem fn29_exp_p0_of_p2 {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    expenditure (fn29Utility fn29α fn29β) fn29p0
      (indirectUtility (fn29Utility fn29α fn29β) (fn29p2 (fn29τ2 T)) fn29w) =
      fn29w - 1 + 1 / (1 + fn29τ2 T) := by
  have hτ := fn29τ2_pos hT hT'
  have hx : (0 : ℝ) < 1 + fn29τ2 T := by linarith
  have hw0 : (0 : ℝ) < fn29w := fn29w_pos
  have hC := fn29Const_pos fn29α_pos fn29α_lt fn29p0_pos
  rw [fn29_indirectUtility_eq fn29α_pos fn29α_lt fn29β_pos (fn29p2_pos hτ.le) fn29w_pos.le,
    fn29_indirect_p2 hT hT', fn29_expenditure_eq fn29α_pos fn29α_lt fn29β_pos fn29p0_pos]
  have hpos : (0 : ℝ) < fn29Const fn29α fn29p0 * (fn29w + 1 / (1 + fn29τ2 T)) := by positivity
  have hcrit : fn29CritUtil fn29α fn29β fn29p0 <
      fn29Const fn29α fn29p0 * (fn29w + 1 / (1 + fn29τ2 T)) := by
    have hU : fn29CritUtil fn29α fn29β fn29p0 = (20 / 9) * fn29Const fn29α fn29p0 := by
      norm_num [fn29CritUtil, fn29α, fn29β, fn29p0]
    have hinv : (0 : ℝ) < 1 / (1 + fn29τ2 T) := by positivity
    rw [hU, fn29w]
    nlinarith [hC]
  rw [fn29Exp, ite_eq_right (not_le.mpr hpos), ite_eq_right (not_le.mpr hcrit)]
  have hp1 : fn29p0 1 = 1 := fn29p0_one
  have hp2 : fn29p0 2 = 1 := fn29p0_two
  have hb : fn29β = 1 := rfl
  rw [hp1, hp2, hb, fn29w]
  field_simp
  ring

/-- Expenditure at `p⁰` for utility levels attained along tax 1's path. -/
theorem fn29_exp_p0_of_p1 {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    expenditure (fn29Utility fn29α fn29β) fn29p0
      (indirectUtility (fn29Utility fn29α fn29β) (fn29p1 t) fn29w) =
      19 / 4 * (1 + t) ^ (-(1 / 10 : ℝ)) - 1 := by
  have hx : (0 : ℝ) < 1 + t := by linarith
  have hpow_pos : (0 : ℝ) < (1 + t) ^ (-(1 / 10 : ℝ)) := Real.rpow_pos_of_pos hx _
  have hC := fn29Const_pos fn29α_pos fn29α_lt fn29p0_pos
  rw [fn29_indirectUtility_eq fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht) fn29w_pos.le,
    fn29_indirect_p1 ht, fn29_expenditure_eq fn29α_pos fn29α_lt fn29β_pos fn29p0_pos]
  have hpos : (0 : ℝ) < fn29Const fn29α fn29p0 * (19 / 4) * (1 + t) ^ (-(1 / 10 : ℝ)) := by
    positivity
  have hcrit : fn29CritUtil fn29α fn29β fn29p0 <
      fn29Const fn29α fn29p0 * (19 / 4) * (1 + t) ^ (-(1 / 10 : ℝ)) := by
    have hU : fn29CritUtil fn29α fn29β fn29p0 = (20 / 9) * fn29Const fn29α fn29p0 := by
      norm_num [fn29CritUtil, fn29α, fn29β, fn29p0]
    have hge : (1 / 2 : ℝ) ≤ (1 + t) ^ (-(1 / 10 : ℝ)) := by
      have hA : (1 + t) ^ (1 / 10 : ℝ) ≤ 2 := by
        have h1 : (1 + t) ^ (1 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 1 + t) (by linarith) (by norm_num)
        have h2 : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_one] at h2
        linarith
      have hApos : (0 : ℝ) < (1 + t) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hx _
      rw [Real.rpow_neg hx.le, inv_eq_one_div, le_div_iff₀ hApos]
      linarith
    rw [hU]
    have hmul := mul_le_mul_of_nonneg_left hge
      (show (0 : ℝ) ≤ fn29Const fn29α fn29p0 * (19 / 4) by positivity)
    nlinarith [hmul, hC]
  rw [fn29Exp, ite_eq_right (not_le.mpr hpos), ite_eq_right (not_le.mpr hcrit)]
  have hp1 : fn29p0 1 = 1 := fn29p0_one
  have hp2 : fn29p0 2 = 1 := fn29p0_two
  have hb : fn29β = 1 := rfl
  rw [hp1, hp2, hb]
  field_simp

/-- Expenditure at `p¹(t)` for `u⁰ = v(p⁰, w)`. -/
theorem fn29_exp_p1_u0 {t : ℝ} (ht : 0 ≤ t) :
    expenditure (fn29Utility fn29α fn29β) (fn29p1 t)
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) =
      19 / 4 * (1 + t) ^ (1 / 10 : ℝ) - 1 := by
  have hx : (0 : ℝ) < 1 + t := by linarith
  have hC := fn29Const_pos fn29α_pos fn29α_lt fn29p0_pos
  have hp1' : fn29p1 t 1 = 1 := by simp [fn29p1, fn29p0, priceLine]
  have hp2' : fn29p1 t 2 = 1 := by simp [fn29p1, fn29p0, priceLine]
  rw [fn29_indirectUtility_eq fn29α_pos fn29α_lt fn29β_pos fn29p0_pos fn29w_pos.le,
    fn29_indirect_p0, fn29_expenditure_eq fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht)]
  have hCne : fn29Const fn29α fn29p0 ≠ 0 := hC.ne'
  have hpos : (0 : ℝ) < fn29Const fn29α fn29p0 * (19 / 4) := by positivity
  have hcrit : fn29CritUtil fn29α fn29β (fn29p1 t) <
      fn29Const fn29α fn29p0 * (19 / 4) := by
    have hbase : fn29CritUtil fn29α fn29β (fn29p1 t) =
        (20 / 9) * fn29Const fn29α (fn29p1 t) := by
      norm_num [fn29CritUtil, fn29α, fn29β, fn29p1, fn29p0, priceLine]
    have hpow_le : (1 + t) ^ (-(1 / 10 : ℝ)) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (1 + t) ^ (1 / 10 : ℝ) := by
        simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
          (by linarith : (1 : ℝ) ≤ 1 + t) (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [Real.rpow_neg hx.le, inv_eq_one_div, div_le_one (Real.rpow_pos_of_pos hx _)]
      exact h1
    rw [hbase, fn29_const_p1 ht]
    have hmul := mul_le_mul_of_nonneg_left hpow_le
      (show (0 : ℝ) ≤ (20 / 9) * fn29Const fn29α fn29p0 by positivity)
    nlinarith [hmul, hC]
  rw [fn29Exp, ite_eq_right (not_le.mpr hpos), ite_eq_right (not_le.mpr hcrit),
    fn29_const_p1 ht]
  have hb : fn29β = 1 := rfl
  rw [hp1', hp2', hb]
  have hinv : ((1 + t) ^ (-(1 / 10 : ℝ)))⁻¹ = (1 + t) ^ (1 / 10 : ℝ) := by
    rw [Real.rpow_neg hx.le, inv_inv]
  rw [← hinv]
  field_simp

/-- The `fn29Exp` form of the expenditure at `p¹(t)` for `u⁰ = v(p⁰, w)`. -/
theorem fn29_exp_p1_u0_exp {t : ℝ} (ht : 0 ≤ t) :
    fn29Exp fn29α fn29β (fn29p1 t)
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) =
      19 / 4 * (1 + t) ^ (1 / 10 : ℝ) - 1 := by
  rw [← fn29_expenditure_eq fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht)]
  exact fn29_exp_p1_u0 ht

/-- Equation (3.I.5) for tax 1: `-t x₁(p¹, w) - EV(p⁰, p¹, w) = fn29DwlEV1 t`. -/
theorem fn29_dwl_ev1_eq {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    -(t * fn29Demand fn29α fn29β (fn29p1 t) fn29w 0) -
      equivalentVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p1 t) fn29w =
      fn29DwlEV1 t := by
  rw [equivalentVariation, fn29_exp_p0_of_p1 ht ht1, fn29_exp_self_p0,
    fn29_demand1_zero ht, fn29DwlEV1, fn29w]
  have h10 : 10 + t * 10 ≠ 0 := by positivity
  have h40 : 40 + t * 40 ≠ 0 := by positivity
  field_simp [h10, h40]
  ring

/-- Hicksian demand on good 1 at `p¹(t)`, `u⁰`. -/
theorem fn29_hicks1_zero {t : ℝ} (ht : 0 ≤ t) :
    fn29Hicks fn29α fn29β (fn29p1 t)
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 0 =
      19 / 40 * (1 + t) ^ (-(9 / 10 : ℝ)) := by
  have hx : (0 : ℝ) < 1 + t := by linarith
  have hW' : fn29Exp fn29α fn29β (fn29p1 t)
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) =
      19 / 4 * (1 + t) ^ (1 / 10 : ℝ) - 1 := fn29_exp_p1_u0_exp ht
  have hle : fn29CritWealth fn29α fn29β (fn29p1 t) ≤
      fn29Exp fn29α fn29β (fn29p1 t)
        (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) := by
    rw [fn29_crit_p1 t, hW']
    have h1 : (1 : ℝ) ≤ (1 + t) ^ (1 / 10 : ℝ) := by
      simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
        (by linarith : (1 : ℝ) ≤ 1 + t) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    linarith
  unfold fn29Hicks
  rw [fn29Demand_interior fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht) hle, hW']
  have hfull : fn29FullIncome fn29β (fn29p1 t)
      (19 / 4 * (1 + t) ^ (1 / 10 : ℝ) - 1) = 19 / 4 * (1 + t) ^ (1 / 10 : ℝ) := by
    have h1 : fn29p1 t 1 = 1 := by simp [fn29p1, fn29p0, priceLine]
    have h2 : fn29p1 t 2 = 1 := by simp [fn29p1, fn29p0, priceLine]
    have hb : fn29β = 1 := rfl
    unfold fn29FullIncome
    rw [h1, h2, hb]
    ring
  rw [hfull]
  have h0 : fn29p1 t 0 = 1 + t := by simp [fn29p1, priceLine]
  rw [h0]
  simp only [fn29_vec3_zero, fn29α]
  have hpow : (1 + t) ^ (1 / 10 : ℝ) / (1 + t) = (1 + t) ^ (-(9 / 10 : ℝ)) := by
    have hexp : -(9 / 10 : ℝ) = (1 / 10 : ℝ) - 1 := by norm_num
    rw [hexp, Real.rpow_sub hx, Real.rpow_one]
  calc (1 / 10 : ℝ) * (19 / 4 * (1 + t) ^ (1 / 10 : ℝ)) / (1 + t)
      = 19 / 40 * ((1 + t) ^ (1 / 10 : ℝ) / (1 + t)) := by ring
    _ = 19 / 40 * (1 + t) ^ (-(9 / 10 : ℝ)) := by rw [hpow]

/-- Equation (3.I.6) for tax 1: `-CV(p⁰, p¹, w) - t h₁(p¹, u⁰) = fn29DwlCV1 t`. -/
theorem fn29_dwl_cv1_eq {t : ℝ} (ht : 0 ≤ t) :
    -compensatingVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p1 t) fn29w -
      t * hicksianOf (fn29Utility fn29α fn29β) (fn29Demand fn29α fn29β) (fn29p1 t)
        (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 0 =
      fn29DwlCV1 t := by
  have hself : expenditure (fn29Utility fn29α fn29β) (fn29p1 t)
      (indirectUtility (fn29Utility fn29α fn29β) (fn29p1 t) fn29w) = fn29w :=
    equation_3_E_1_left (representsOn_utilityPref _ _)
      (fn29Utility_continuousOn fn29α_pos.le fn29α_lt.le)
      (fn29Utility_lns fn29α_pos fn29α_lt fn29β_pos) (fn29p1_pos ht) fn29w_pos.le
  rw [compensatingVariation, hself, fn29_exp_p1_u0 ht,
    fn29_hicksianOf_eq fn29α_pos fn29α_lt fn29β_pos (fn29p1_pos ht),
    fn29_hicks1_zero ht, fn29DwlCV1, fn29w]
  ring

/-- Area variation along tax 1's price path: `AV = -19/40 log(1 + t)`. -/
theorem fn29_av1_eq {t : ℝ} (ht : 0 ≤ t) :
    areaVariation (fn29Demand fn29α fn29β) fn29p0 0 1 (1 + t) fn29w =
      -19 / 40 * Real.log (1 + t) := by
  have hx : (0 : ℝ) < 1 + t := by linarith
  unfold areaVariation
  have hcongr : ∀ s ∈ Set.uIcc (1 + t) 1,
      fn29Demand fn29α fn29β (priceLine fn29p0 0 s) fn29w 0 = (19 / 40 : ℝ) * s⁻¹ := by
    intro s hs
    have hs0 : 0 < s := by
      rcases le_total (1 + t) 1 with h | h
      · rw [Set.uIcc_of_le h] at hs
        linarith [hs.1]
      · rw [Set.uIcc_of_ge h] at hs
        linarith [hs.1]
    rw [fn29_demand1_line hs0]
    have hdiv : (19 : ℝ) / (40 * s) = (19 / 40) * s⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← mul_assoc]
    exact hdiv
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hinv := integral_inv_of_pos hx (by norm_num : (0 : ℝ) < 1)
  rw [hinv, Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hx.ne', Real.log_one]
  ring

/-- AV-based deadweight loss for tax 1. -/
theorem fn29_dwl_av1_eq {t : ℝ} (ht : 0 ≤ t) :
    -areaVariation (fn29Demand fn29α fn29β) fn29p0 0 1 (1 + t) fn29w -
      t * fn29Demand fn29α fn29β (fn29p1 t) fn29w 0 = fn29DwlAV1 t := by
  rw [fn29_av1_eq ht, fn29_demand1_zero ht, fn29DwlAV1]
  ring

/-- Equation (3.I.5) for tax 2: `-s x₂(p², w) - EV(p⁰, p², w) = fn29DwlEV2 s`. -/
theorem fn29_dwl_ev2_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    -(fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1) -
      equivalentVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p2 (fn29τ2 T)) fn29w =
      fn29DwlEV2 (fn29τ2 T) := by
  have hτ := fn29τ2_pos hT hT'
  have hτ1 : (1 : ℝ) + fn29τ2 T ≠ 0 := by linarith
  rw [equivalentVariation, fn29_exp_p0_of_p2 hT hT', fn29_exp_self_p0,
    fn29_demand2_one hT hT', fn29DwlEV2]
  field_simp [hτ1]
  ring

/-- Expenditure at `p²(s)` for `u⁰ = v(p⁰, w)`. -/
theorem fn29_exp_p2_u0 {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    expenditure (fn29Utility fn29α fn29β) (fn29p2 (fn29τ2 T))
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) =
      19 / 4 - 1 / (1 + fn29τ2 T) := by
  have hτ := fn29τ2_pos hT hT'
  have hx : (0 : ℝ) < 1 + fn29τ2 T := by linarith
  have hC := fn29Const_pos fn29α_pos fn29α_lt fn29p0_pos
  rw [fn29_indirectUtility_eq fn29α_pos fn29α_lt fn29β_pos fn29p0_pos fn29w_pos.le,
    fn29_indirect_p0, fn29_expenditure_eq fn29α_pos fn29α_lt fn29β_pos (fn29p2_pos hτ.le)]
  have hCeq : fn29Const fn29α (fn29p2 (fn29τ2 T)) = fn29Const fn29α fn29p0 := by
    norm_num [fn29Const, fn29α, fn29p2, fn29p0, priceLine]
  have hCne : fn29Const fn29α fn29p0 ≠ 0 := hC.ne'
  have hpos : (0 : ℝ) < fn29Const fn29α fn29p0 * (19 / 4) := by positivity
  have hcrit : fn29CritUtil fn29α fn29β (fn29p2 (fn29τ2 T)) <
      fn29Const fn29α fn29p0 * (19 / 4) := by
    have hbase : fn29CritUtil fn29α fn29β (fn29p2 (fn29τ2 T)) =
        (20 / 9) * (1 / (1 + fn29τ2 T)) * fn29Const fn29α (fn29p2 (fn29τ2 T)) := by
      rw [fn29CritUtil, fn29α, fn29β]
      rw [show (fn29p2 (fn29τ2 T)) 1 = 1 + fn29τ2 T by simp [fn29p2, priceLine],
        show (fn29p2 (fn29τ2 T)) 2 = 1 by simp [fn29p2, fn29p0, priceLine]]
      field_simp
      ring
    have hinv : 1 / (1 + fn29τ2 T) ≤ 1 := by
      rw [div_le_iff₀ hx]
      linarith
    rw [hbase, hCeq]
    have hC' := fn29Const_pos fn29α_pos fn29α_lt fn29p0_pos
    have hmul := mul_le_mul_of_nonneg_left hinv
      (show (0 : ℝ) ≤ (20 / 9) * fn29Const fn29α fn29p0 by positivity)
    nlinarith [hmul, hC']
  rw [fn29Exp, ite_eq_right (not_le.mpr hpos), ite_eq_right (not_le.mpr hcrit), hCeq]
  have hp1 : fn29p2 (fn29τ2 T) 1 = 1 + fn29τ2 T := by simp [fn29p2, priceLine]
  have hp2 : fn29p2 (fn29τ2 T) 2 = 1 := by simp [fn29p2, fn29p0, priceLine]
  have hb : fn29β = 1 := rfl
  rw [hp1, hp2, hb]
  field_simp [hCne, hx.ne']

/-- Hicksian demand on good 2 at `p²(s)`, `u⁰`. -/
theorem fn29_hicks2_one {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29Hicks fn29α fn29β (fn29p2 (fn29τ2 T))
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 1 =
      1 / (1 + fn29τ2 T) ^ 2 := by
  have hτ := fn29τ2_pos hT hT'
  have hx : (0 : ℝ) < 1 + fn29τ2 T := by linarith
  have hW' : fn29Exp fn29α fn29β (fn29p2 (fn29τ2 T))
      (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) =
      19 / 4 - 1 / (1 + fn29τ2 T) := by
    rw [← fn29_expenditure_eq fn29α_pos fn29α_lt fn29β_pos (fn29p2_pos hτ.le)]
    exact fn29_exp_p2_u0 hT hT'
  have hle : fn29CritWealth fn29α fn29β (fn29p2 (fn29τ2 T)) ≤
      fn29Exp fn29α fn29β (fn29p2 (fn29τ2 T))
        (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) := by
    rw [fn29_crit_p2_eq (fn29τ2 T), hW']
    have hinv : 1 / (1 + fn29τ2 T) ≤ 1 := by
      rw [div_le_iff₀ hx]
      linarith
    linarith
  unfold fn29Hicks
  rw [fn29Demand_interior fn29α_pos fn29α_lt fn29β_pos (fn29p2_pos hτ.le) hle, hW']
  have hp1 : (fn29p2 (fn29τ2 T)) 1 = 1 + fn29τ2 T := by simp [fn29p2, priceLine]
  have hp2 : (fn29p2 (fn29τ2 T)) 2 = 1 := by simp [fn29p2, fn29p0, priceLine]
  have hb : fn29β = 1 := rfl
  simp only [fn29_vec3_one]
  rw [hp1, hp2, hb]
  norm_num

/-- Equation (3.I.6) for tax 2: `-CV(p⁰, p², w) - s h₂(p², u⁰) = fn29DwlCV2 s`. -/
theorem fn29_dwl_cv2_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    -compensatingVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p2 (fn29τ2 T)) fn29w -
      fn29τ2 T * hicksianOf (fn29Utility fn29α fn29β) (fn29Demand fn29α fn29β)
        (fn29p2 (fn29τ2 T)) (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 1 =
      fn29DwlCV2 (fn29τ2 T) := by
  have hτ := fn29τ2_pos hT hT'
  have hτ1 : (1 : ℝ) + fn29τ2 T ≠ 0 := by linarith
  have hself : expenditure (fn29Utility fn29α fn29β) (fn29p2 (fn29τ2 T))
      (indirectUtility (fn29Utility fn29α fn29β) (fn29p2 (fn29τ2 T)) fn29w) = fn29w :=
    equation_3_E_1_left (representsOn_utilityPref _ _)
      (fn29Utility_continuousOn fn29α_pos.le fn29α_lt.le)
      (fn29Utility_lns fn29α_pos fn29α_lt fn29β_pos) (fn29p2_pos hτ.le) fn29w_pos.le
  rw [compensatingVariation, hself, fn29_exp_p2_u0 hT hT',
    fn29_hicksianOf_eq fn29α_pos fn29α_lt fn29β_pos (fn29p2_pos hτ.le),
    fn29_hicks2_one hT hT', fn29DwlCV2, fn29w]
  field_simp [hτ1]
  ring

/-- Area variation along tax 2's price path: `AV = -s/(1 + s)`. -/
theorem fn29_av2_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    areaVariation (fn29Demand fn29α fn29β) fn29p0 1 1 (1 + fn29τ2 T) fn29w =
      -(fn29τ2 T / (1 + fn29τ2 T)) := by
  have hτ := fn29τ2_pos hT hT'
  have hpos : (0 : ℝ) < 1 + fn29τ2 T := by linarith
  unfold areaVariation
  have hmem : ∀ s ∈ Set.uIcc (1 + fn29τ2 T) 1, (1 : ℝ) ≤ s := by
    intro s hs
    rcases le_total (1 + fn29τ2 T) 1 with h | h
    · linarith
    · rw [Set.uIcc_of_ge h] at hs
      linarith [hs.1]
  have hcongr : ∀ s ∈ Set.uIcc (1 + fn29τ2 T) 1,
      fn29Demand fn29α fn29β (priceLine fn29p0 1 s) fn29w 1 = s ^ (-2 : ℤ) := by
    intro s hs
    rw [fn29_demand2_line (hmem s hs)]
    have hneg : s ^ (-2 : ℤ) = (s ^ 2)⁻¹ := by
      rw [zpow_neg]
      rfl
    rw [hneg, one_div]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ s ∈ Set.uIcc (1 + fn29τ2 T) 1,
      HasDerivAt (fun x : ℝ => -x⁻¹) (s ^ (-2 : ℤ)) s := by
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hmem s hs]
    have hd1 : HasDerivAt (fun x : ℝ => -x⁻¹) (-(-(s ^ 2)⁻¹)) s :=
      (hasDerivAt_inv hs0).neg
    refine hd1.congr_deriv ?_
    have hval : s ^ (-2 : ℤ) = (s ^ 2)⁻¹ := by
      rw [zpow_neg]
      rfl
    rw [hval]
    ring
  have hint : IntervalIntegrable (fun s : ℝ => s ^ (-2 : ℤ)) volume (1 + fn29τ2 T) 1 := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.zpow₀ continuousOn_id (-2) ?_
    intro s hs
    exact Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (hmem s hs)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp
  ring

/-- AV-based deadweight loss for tax 2. -/
theorem fn29_dwl_av2_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    -areaVariation (fn29Demand fn29α fn29β) fn29p0 1 1 (1 + fn29τ2 T) fn29w -
      fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 =
      fn29DwlAV2 (fn29τ2 T) := by
  have hτ := fn29τ2_pos hT hT'
  have hτ1 : (1 : ℝ) + fn29τ2 T ≠ 0 := by linarith
  rw [fn29_av2_eq hT hT', fn29_demand2_one hT hT', fn29DwlAV2]
  field_simp [hτ1]
  ring

/-! ## Closed forms in the revenue `T` -/

/-- `DWL₁^{EV}` as a function of revenue `T`. -/
noncomputable def fn29DwlEV1T (T : ℝ) : ℝ :=
  19 / 4 * (1 - (40 * T / 19) / 10 - (1 - 40 * T / 19) ^ (1 / 10 : ℝ))

/-- `DWL₁^{CV}` as a function of revenue `T`. -/
noncomputable def fn29DwlCV1T (T : ℝ) : ℝ :=
  (19 / 4 - T) * (1 - 40 * T / 19) ^ (-(1 / 10 : ℝ)) - 19 / 4

/-- `DWL₁^{AV}` as a function of revenue `T`. -/
noncomputable def fn29DwlAV1T (T : ℝ) : ℝ :=
  -19 / 40 * Real.log (1 - 40 * T / 19) - T

/-- `DWL₂^{CV}` as a function of revenue `T`. -/
noncomputable def fn29DwlCV2T (T : ℝ) : ℝ := (1 - 2 * T - Real.sqrt (1 - 4 * T)) / 2

/-- `DWL₂^{EV}` as a function of revenue `T`; equal to the CV measure here. -/
noncomputable def fn29DwlEV2T (T : ℝ) : ℝ := fn29DwlCV2T T

/-- `DWL₂^{AV}` as a function of revenue `T`; equal to the CV measure here. -/
noncomputable def fn29DwlAV2T (T : ℝ) : ℝ := fn29DwlCV2T T

theorem fn29_one_sub_z_pos {T : ℝ} (hT' : T ≤ 1 / 8) : 0 < 1 - 40 * T / 19 := by linarith

theorem fn29DwlEV1T_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29DwlEV1 (fn29τ1 T) = fn29DwlEV1T T := by
  have hz : 0 < 1 - 40 * T / 19 := fn29_one_sub_z_pos hT'
  have hd : (19 - 40 * T) ≠ 0 := by linarith
  have h1 := fn29_one_add_τ1 hT'
  have hpow : (1 + fn29τ1 T) ^ (-(1 / 10 : ℝ)) = (1 - 40 * T / 19) ^ (1 / 10 : ℝ) := by
    have h4 : (0 : ℝ) ≤ 19 - 40 * T := by linarith
    have h3 : (0 : ℝ) ≤ 19 / (19 - 40 * T) := by positivity
    rw [h1, show (1 : ℝ) - 40 * T / 19 = (19 - 40 * T) / 19 by ring,
      Real.rpow_neg h3, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 19) h4,
      Real.div_rpow h4 (by norm_num : (0 : ℝ) ≤ 19), inv_div]
  have hcoef : (40 * T / (19 - 40 * T)) / (10 * (19 / (19 - 40 * T))) = (40 * T / 19) / 10 := by
    field_simp [hd]
  rw [fn29DwlEV1, fn29DwlEV1T, hpow, h1]
  unfold fn29τ1
  rw [hcoef]

theorem fn29DwlCV1T_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29DwlCV1 (fn29τ1 T) = fn29DwlCV1T T := by
  have hz : 0 < 1 - 40 * T / 19 := fn29_one_sub_z_pos hT'
  have hd : (19 - 40 * T) ≠ 0 := by linarith
  have hz1 : 1 + fn29τ1 T = (1 - 40 * T / 19)⁻¹ := by
    rw [fn29_one_add_τ1 hT', show (1 : ℝ) - 40 * T / 19 = (19 - 40 * T) / 19 by ring,
      inv_div]
  have hA : (1 + fn29τ1 T) ^ (1 / 10 : ℝ) = (1 - 40 * T / 19) ^ (-(1 / 10 : ℝ)) := by
    rw [hz1, Real.inv_rpow hz.le, Real.rpow_neg hz.le]
  have hB : (1 + fn29τ1 T) ^ (-(9 / 10 : ℝ)) = (1 - 40 * T / 19) ^ (9 / 10 : ℝ) := by
    rw [hz1, Real.inv_rpow hz.le, Real.rpow_neg hz.le, inv_inv]
  have hτ : fn29τ1 T = (40 * T / 19) / (1 - 40 * T / 19) := by
    unfold fn29τ1
    rw [show (1 : ℝ) - 40 * T / 19 = (19 - 40 * T) / 19 by ring]
    field_simp [hd]
  have hdiv : (1 - 40 * T / 19) ^ (9 / 10 : ℝ) / (1 - 40 * T / 19) =
      (1 - 40 * T / 19) ^ (-(1 / 10 : ℝ)) := by
    have hexp : -(1 / 10 : ℝ) = (9 / 10 : ℝ) - 1 := by norm_num
    rw [hexp, Real.rpow_sub hz, Real.rpow_one]
  have hC : 19 * fn29τ1 T / 40 * (1 - 40 * T / 19) ^ (9 / 10 : ℝ) =
      T * (1 - 40 * T / 19) ^ (-(1 / 10 : ℝ)) := by
    rw [hτ]
    calc 19 * ((40 * T / 19) / (1 - 40 * T / 19)) / 40 * (1 - 40 * T / 19) ^ (9 / 10 : ℝ)
        = (19 / 40 * (40 * T / 19)) *
            ((1 - 40 * T / 19) ^ (9 / 10 : ℝ) / (1 - 40 * T / 19)) := by ring
      _ = (19 / 40 * (40 * T / 19)) * (1 - 40 * T / 19) ^ (-(1 / 10 : ℝ)) := by rw [hdiv]
      _ = T * (1 - 40 * T / 19) ^ (-(1 / 10 : ℝ)) := by
        rw [show (19 / 40 : ℝ) * (40 * T / 19) = T by ring]
  rw [fn29DwlCV1, fn29DwlCV1T, hA, hB, hC]
  ring

theorem fn29DwlAV1T_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29DwlAV1 (fn29τ1 T) = fn29DwlAV1T T := by
  have hz : 0 < 1 - 40 * T / 19 := fn29_one_sub_z_pos hT'
  have hd : (19 - 40 * T) ≠ 0 := by linarith
  have hz1 : 1 + fn29τ1 T = (1 - 40 * T / 19)⁻¹ := by
    rw [fn29_one_add_τ1 hT', show (1 : ℝ) - 40 * T / 19 = (19 - 40 * T) / 19 by ring,
      inv_div]
  have hlog : Real.log (1 + fn29τ1 T) = -Real.log (1 - 40 * T / 19) := by
    rw [hz1, Real.log_inv]
  have hfrac : 19 * fn29τ1 T / (40 * (1 + fn29τ1 T)) = T := by
    have hτ' : fn29τ1 T = 40 * T / (19 - 40 * T) := rfl
    have h1' : 1 + fn29τ1 T = 19 / (19 - 40 * T) := fn29_one_add_τ1 hT'
    rw [h1', hτ']
    field_simp [hd]
  rw [fn29DwlAV1, fn29DwlAV1T, hlog, hfrac]
  ring

theorem fn29DwlEV2T_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29DwlEV2 (fn29τ2 T) = fn29DwlEV2T T := by
  have hs : Real.sqrt (1 - 4 * T) ^ 2 = 1 - 4 * T := Real.sq_sqrt (by linarith)
  have hinv := fn29_one_add_τ2_inv hT hT'
  have hpos := fn29τ2_pos hT hT'
  have hτ1 : (1 : ℝ) + fn29τ2 T ≠ 0 := by linarith
  have hq : fn29τ2 T / (1 + fn29τ2 T) = 1 - 1 / (1 + fn29τ2 T) := by
    field_simp [hτ1]
    ring
  rw [fn29DwlEV2, fn29DwlEV2T, fn29DwlCV2T, hq, hinv]
  nlinarith [hs]

theorem fn29DwlCV2T_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29DwlCV2 (fn29τ2 T) = fn29DwlCV2T T := by
  have hs : Real.sqrt (1 - 4 * T) ^ 2 = 1 - 4 * T := Real.sq_sqrt (by linarith)
  have hinv := fn29_one_add_τ2_inv hT hT'
  have hpos := fn29τ2_pos hT hT'
  have hτ1 : (1 : ℝ) + fn29τ2 T ≠ 0 := by linarith
  have hq : fn29τ2 T / (1 + fn29τ2 T) = 1 - 1 / (1 + fn29τ2 T) := by
    field_simp [hτ1]
    ring
  rw [fn29DwlCV2, fn29DwlCV2T, hq, hinv]
  nlinarith [hs]

theorem fn29DwlAV2T_eq {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 8) :
    fn29DwlAV2 (fn29τ2 T) = fn29DwlAV2T T :=
  fn29DwlCV2T_eq hT hT'

/-! ## Second-order expansions in the revenue `T` -/

/-- Derivative of `u(T) = 1 - 40T/19`. -/
theorem fn29_u_hasDerivAt (T : ℝ) : HasDerivAt (fun T : ℝ => 1 - 40 * T / 19) (-(40 / 19)) T := by
  have h := ((hasDerivAt_id' T).const_mul (40 : ℝ)).div_const 19 |>.const_sub 1
  convert h using 1
  ring

/-- Derivative of `v(T) = 1 - 4T`. -/
theorem fn29_v_hasDerivAt (T : ℝ) : HasDerivAt (fun T : ℝ => 1 - 4 * T) (-4) T := by
  have h := ((hasDerivAt_id' T).const_mul (4 : ℝ)).const_sub 1
  convert h using 1
  ring

/-- Expansion of `DWL₁^{EV}(T)`: `(18/19) T² + o(T²)`. -/
theorem fn29DwlEV1T_expansion :
    (fun T => fn29DwlEV1T T - (18 / 19 : ℝ) * T ^ 2) =o[𝓝 0] fun T => T ^ 2 := by
  have hF : fn29DwlEV1T = fun T : ℝ =>
      19 / 4 - T - 19 / 4 * (1 - 40 * T / 19) ^ (1 / 10 : ℝ) := by
    funext T
    simp only [fn29DwlEV1T]
    ring
  set H : ℝ → ℝ := fun T => -1 + (1 - 40 * T / 19) ^ (-(9 / 10 : ℝ)) with hH
  have hD : ∀ᶠ T in 𝓝 (0 : ℝ), HasDerivAt fn29DwlEV1T (H T) T := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 19 / 40 by norm_num)] with T hT
    have hu : (0 : ℝ) < 1 - 40 * T / 19 := by linarith
    have h1 : HasDerivAt (fun s : ℝ => (1 - 40 * s / 19) ^ (1 / 10 : ℝ))
        (-(40 / 19) * (1 / 10 : ℝ) * (1 - 40 * T / 19) ^ (-(9 / 10 : ℝ))) T := by
      have h := (fn29_u_hasDerivAt T).rpow_const (p := (1 / 10 : ℝ)) (Or.inl hu.ne')
      refine h.congr_deriv ?_
      have hexp : (1 / 10 : ℝ) - 1 = -(9 / 10 : ℝ) := by norm_num
      rw [hexp]
    have h2 : HasDerivAt (fun s : ℝ => 19 / 4 - s - 19 / 4 * (1 - 40 * s / 19) ^ (1 / 10 : ℝ))
        (-1 - 19 / 4 * (-(40 / 19) * (1 / 10 : ℝ) * (1 - 40 * T / 19) ^ (-(9 / 10 : ℝ)))) T :=
      ((hasDerivAt_id' T).const_sub (19 / 4 : ℝ)).sub (h1.const_mul (19 / 4 : ℝ))
    rw [hF]
    refine h2.congr_deriv ?_
    simp only [hH]
    ring
  have hH' : HasDerivAt H ((36 / 19 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (1 - 40 * s / 19) ^ (-(9 / 10 : ℝ)))
        (-(40 / 19) * (-(9 / 10 : ℝ)) * (1 - 40 * 0 / 19) ^ ((-(9 / 10 : ℝ)) - 1)) 0 :=
      (fn29_u_hasDerivAt 0).rpow_const (p := -(9 / 10 : ℝ)) (Or.inl (by norm_num))
    have h2 := h1.const_add (-1)
    have hH0 : H = fun s : ℝ => -1 + (1 - 40 * s / 19) ^ (-(9 / 10 : ℝ)) := by
      simp only [hH]
    rw [hH0]
    refine h2.congr_deriv ?_
    have hbase : (1 : ℝ) - 40 * 0 / 19 = 1 := by norm_num
    rw [hbase, Real.one_rpow]
    norm_num
  have hF0 : fn29DwlEV1T 0 = 0 := by
    rw [hF]
    norm_num
  have hH0 : H 0 = 0 := by
    simp only [hH]
    have hbase : (1 : ℝ) - 40 * 0 / 19 = 1 := by norm_num
    rw [hbase, Real.one_rpow]
    norm_num
  have h := last_quadratic_of_deriv hD hH' hF0 hH0
  have hσ : (36 / 19 : ℝ) / 2 = 18 / 19 := by norm_num
  simpa [hσ] using h

/-- Expansion of `DWL₁^{CV}(T)`: `(18/19) T² + o(T²)`. -/
theorem fn29DwlCV1T_expansion :
    (fun T => fn29DwlCV1T T - (18 / 19 : ℝ) * T ^ 2) =o[𝓝 0] fun T => T ^ 2 := by
  have hF : fn29DwlCV1T = fun T : ℝ =>
      (19 / 4 - T) * (1 - 40 * T / 19) ^ (-(1 / 10 : ℝ)) - 19 / 4 := by
    funext T
    simp only [fn29DwlCV1T]
  set H : ℝ → ℝ := fun T => -(1 - 40 * T / 19) ^ (-(1 / 10 : ℝ)) +
    (1 - 4 * T / 19) * (1 - 40 * T / 19) ^ (-(11 / 10 : ℝ)) with hH
  have hD : ∀ᶠ T in 𝓝 (0 : ℝ), HasDerivAt fn29DwlCV1T (H T) T := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 19 / 40 by norm_num)] with T hT
    have hu : (0 : ℝ) < 1 - 40 * T / 19 := by linarith
    have h1 : HasDerivAt (fun s : ℝ => (1 - 40 * s / 19) ^ (-(1 / 10 : ℝ)))
        (-(40 / 19) * (-(1 / 10 : ℝ)) * (1 - 40 * T / 19) ^ (-(11 / 10 : ℝ))) T := by
      have h := (fn29_u_hasDerivAt T).rpow_const (p := -(1 / 10 : ℝ)) (Or.inl hu.ne')
      refine h.congr_deriv ?_
      have hexp : (-(1 / 10 : ℝ)) - 1 = -(11 / 10 : ℝ) := by norm_num
      rw [hexp]
    have h2 : HasDerivAt
        (fun s : ℝ => (19 / 4 - s) * (1 - 40 * s / 19) ^ (-(1 / 10 : ℝ)) - 19 / 4)
        (-1 * (1 - 40 * T / 19) ^ (-(1 / 10 : ℝ)) +
          (19 / 4 - T) * (-(40 / 19) * (-(1 / 10 : ℝ)) *
            (1 - 40 * T / 19) ^ (-(11 / 10 : ℝ)))) T :=
      (((hasDerivAt_id' T).const_sub (19 / 4 : ℝ)).mul h1).sub_const (19 / 4 : ℝ)
    rw [hF]
    refine h2.congr_deriv ?_
    simp only [hH]
    have hcoef : (19 / 4 - T) * (-(40 / 19) * (-(1 / 10 : ℝ))) = 1 - 4 * T / 19 := by ring
    rw [← mul_assoc, hcoef]
    ring
  have hH' : HasDerivAt H ((36 / 19 : ℝ)) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (1 - 40 * s / 19) ^ (-(1 / 10 : ℝ)))
        (-(40 / 19) * (-(1 / 10 : ℝ)) * (1 - 40 * 0 / 19) ^ (-(11 / 10 : ℝ))) 0 := by
      have h := (fn29_u_hasDerivAt 0).rpow_const (p := -(1 / 10 : ℝ)) (Or.inl (by norm_num))
      refine h.congr_deriv ?_
      have hexp : (-(1 / 10 : ℝ)) - 1 = -(11 / 10 : ℝ) := by norm_num
      rw [hexp]
    have h3 : HasDerivAt (fun s : ℝ => (1 - 40 * s / 19) ^ (-(11 / 10 : ℝ)))
        (-(40 / 19) * (-(11 / 10 : ℝ)) * (1 - 40 * 0 / 19) ^ (-(21 / 10 : ℝ))) 0 := by
      have h := (fn29_u_hasDerivAt 0).rpow_const (p := -(11 / 10 : ℝ)) (Or.inl (by norm_num))
      refine h.congr_deriv ?_
      have hexp : (-(11 / 10 : ℝ)) - 1 = -(21 / 10 : ℝ) := by norm_num
      rw [hexp]
    have h4 : HasDerivAt (fun s : ℝ => 1 - 4 * s / 19) (-(4 / 19)) 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).const_mul (4 : ℝ)).div_const 19 |>.const_sub 1
      convert h using 1
      ring
    have h5 := h4.mul h3
    have h6 := h2.neg.add h5
    have hH0 : H = fun s : ℝ => -(1 - 40 * s / 19) ^ (-(1 / 10 : ℝ)) +
        (1 - 4 * s / 19) * (1 - 40 * s / 19) ^ (-(11 / 10 : ℝ)) := by
      simp only [hH]
    rw [hH0]
    refine h6.congr_deriv ?_
    have hbase1 : (1 : ℝ) - 40 * 0 / 19 = 1 := by norm_num
    have hbase2 : (1 : ℝ) - 4 * 0 / 19 = 1 := by norm_num
    rw [hbase1, hbase2, Real.one_rpow, Real.one_rpow]
    norm_num
  have hF0 : fn29DwlCV1T 0 = 0 := by
    rw [hF]
    norm_num
  have hH0 : H 0 = 0 := by
    simp only [hH]
    have hbase1 : (1 : ℝ) - 40 * 0 / 19 = 1 := by norm_num
    have hbase2 : (1 : ℝ) - 4 * 0 / 19 = 1 := by norm_num
    rw [hbase1, hbase2, Real.one_rpow, Real.one_rpow]
    norm_num
  have h := last_quadratic_of_deriv hD hH' hF0 hH0
  have hσ : (36 / 19 : ℝ) / 2 = 18 / 19 := by norm_num
  simpa [hσ] using h

/-- Expansion of `DWL₁^{AV}(T)`: `(20/19) T² + o(T²)`. -/
theorem fn29DwlAV1T_expansion :
    (fun T => fn29DwlAV1T T - (20 / 19 : ℝ) * T ^ 2) =o[𝓝 0] fun T => T ^ 2 := by
  have hF : fn29DwlAV1T = fun T : ℝ => -(19 / 40) * Real.log (1 - 40 * T / 19) - T := by
    funext T
    simp only [fn29DwlAV1T]
    ring
  set H : ℝ → ℝ := fun T => (1 - 40 * T / 19)⁻¹ - 1 with hH
  have hD : ∀ᶠ T in 𝓝 (0 : ℝ), HasDerivAt fn29DwlAV1T (H T) T := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 19 / 40 by norm_num)] with T hT
    have hu : (0 : ℝ) < 1 - 40 * T / 19 := by linarith
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 - 40 * s / 19))
        (-(40 / 19) / (1 - 40 * T / 19)) T :=
      (fn29_u_hasDerivAt T).log hu.ne'
    have h2 : HasDerivAt (fun s : ℝ => -(19 / 40) * Real.log (1 - 40 * s / 19) - id s)
        (-(19 / 40) * (-(40 / 19) / (1 - 40 * T / 19)) - 1) T :=
      (h1.const_mul (-(19 / 40))).sub (hasDerivAt_id' T)
    rw [hF]
    refine h2.congr_deriv ?_
    simp only [hH]
    have hcoef : -(19 / 40 : ℝ) * (-(40 / 19) / (1 - 40 * T / 19)) =
        (1 - 40 * T / 19)⁻¹ := by
      field_simp [hu.ne']
    rw [hcoef]
  have hH' : HasDerivAt H ((40 / 19 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (1 - 40 * s / 19)⁻¹) (40 / 19) 0 := by
      have h := (fn29_u_hasDerivAt 0).inv (by norm_num : (1 : ℝ) - 40 * 0 / 19 ≠ 0)
      refine h.congr_deriv ?_
      have hbase : (1 : ℝ) - 40 * 0 / 19 = 1 := by norm_num
      rw [hbase]
      norm_num
    simpa only [hH] using h1.sub_const 1
  have hF0 : fn29DwlAV1T 0 = 0 := by
    rw [hF]
    norm_num
  have hH0 : H 0 = 0 := by
    simp only [hH]
    have hbase : (1 : ℝ) - 40 * 0 / 19 = 1 := by norm_num
    rw [hbase]
    norm_num
  have h := last_quadratic_of_deriv hD hH' hF0 hH0
  have hσ : (40 / 19 : ℝ) / 2 = 20 / 19 := by norm_num
  simpa [hσ] using h

/-- Expansion of `DWL₂^{CV}(T)`: `T² + o(T²)`. -/
theorem fn29DwlCV2T_expansion :
    (fun T => fn29DwlCV2T T - (1 : ℝ) * T ^ 2) =o[𝓝 0] fun T => T ^ 2 := by
  have hF : fn29DwlCV2T = fun T : ℝ =>
      (1 : ℝ) / 2 - T - Real.sqrt (1 - 4 * T) / 2 := by
    funext T
    simp only [fn29DwlCV2T]
    ring
  set H : ℝ → ℝ := fun T => -1 + (Real.sqrt (1 - 4 * T))⁻¹ with hH
  have hD : ∀ᶠ T in 𝓝 (0 : ℝ), HasDerivAt fn29DwlCV2T (H T) T := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with T hT
    have hvT : (0 : ℝ) < 1 - 4 * T := by linarith
    have hsq : (0 : ℝ) < Real.sqrt (1 - 4 * T) := Real.sqrt_pos.2 hvT
    have h1 : HasDerivAt (fun s : ℝ => Real.sqrt (1 - 4 * s))
        (-4 / (2 * Real.sqrt (1 - 4 * T))) T :=
      (fn29_v_hasDerivAt T).sqrt hvT.ne'
    have h2 : HasDerivAt (fun s : ℝ => (1 : ℝ) / 2 - id s - Real.sqrt (1 - 4 * s) / 2)
        (0 - 1 - (-4 / (2 * Real.sqrt (1 - 4 * T))) / 2) T :=
      ((hasDerivAt_const (x := T) (c := (1 / 2 : ℝ))).sub (hasDerivAt_id' T)).sub (h1.div_const 2)
    rw [hF]
    refine h2.congr_deriv ?_
    simp only [hH]
    field_simp [hsq.ne']
    ring
  have hH' : HasDerivAt H ((2 : ℝ)) 0 := by
    have hv0 : (1 : ℝ) - 4 * 0 = 1 := by norm_num
    have h1 : HasDerivAt (fun s : ℝ => Real.sqrt (1 - 4 * s)) (-4 / (2 * Real.sqrt 1)) 0 := by
      have h := (fn29_v_hasDerivAt 0).sqrt (by rw [hv0]; norm_num)
      rw [hv0] at h
      exact h
    have h2 : HasDerivAt (fun s : ℝ => (Real.sqrt (1 - 4 * s))⁻¹)
        (-(-4 / (2 * Real.sqrt 1)) / (Real.sqrt 1) ^ 2) 0 := by
      have hbase : (1 : ℝ) - 4 * 0 = 1 := by norm_num
      have hinvfun : (fun s : ℝ => Real.sqrt (1 - 4 * s))⁻¹ =
          fun s : ℝ => (Real.sqrt (1 - 4 * s))⁻¹ := by
        funext s
        rw [Pi.inv_apply]
      simpa only [hinvfun, hbase, Real.sqrt_one] using
        h1.inv (by rw [hbase, Real.sqrt_one]; norm_num)
    have h3 : HasDerivAt (fun s : ℝ => -1 + (Real.sqrt (1 - 4 * s))⁻¹)
        (-(-4 / (2 * Real.sqrt 1)) / (Real.sqrt 1) ^ 2) 0 := h2.const_add (-1)
    have hH0 : H = fun s : ℝ => -1 + (Real.sqrt (1 - 4 * s))⁻¹ := by
      simp only [hH]
    rw [hH0]
    refine h3.congr_deriv ?_
    rw [Real.sqrt_one]
    norm_num
  have hF0 : fn29DwlCV2T 0 = 0 := by
    rw [hF]
    norm_num
  have hH0 : H 0 = 0 := by
    simp only [hH]
    have hbase : (1 : ℝ) - 4 * 0 = 1 := by norm_num
    rw [hbase, Real.sqrt_one]
    norm_num
  have h := last_quadratic_of_deriv hD hH' hF0 hH0
  have hσ : (2 : ℝ) / 2 = 1 := by norm_num
  simpa [hσ] using h

/-- Expansion of `DWL₂^{EV}(T)`: `T² + o(T²)`. -/
theorem fn29DwlEV2T_expansion :
    (fun T => fn29DwlEV2T T - (1 : ℝ) * T ^ 2) =o[𝓝 0] fun T => T ^ 2 :=
  fn29DwlCV2T_expansion

/-- Expansion of `DWL₂^{AV}(T)`: `T² + o(T²)`. -/
theorem fn29DwlAV2T_expansion :
    (fun T => fn29DwlAV2T T - (1 : ℝ) * T ^ 2) =o[𝓝 0] fun T => T ^ 2 :=
  fn29DwlCV2T_expansion

/-! ## Asymptotic strict ranking and the Footnote 29 reversal -/

/-- If `F(T) = c₁ T + d₁ T² + o(T²)` and `G(T) = c₂ T + d₂ T² + o(T²)` at `0`, and either
`c₁ < c₂` or `c₁ = c₂` with `d₁ < d₂`, then `F(T) < G(T)` for all sufficiently small `T > 0`. -/
theorem eventually_lt_of_taylor2 {F G : ℝ → ℝ} {c₁ d₁ c₂ d₂ : ℝ}
    (hlt : c₁ < c₂ ∨ (c₁ = c₂ ∧ d₁ < d₂))
    (hF : (fun T => F T - c₁ * T - d₁ * T ^ 2) =o[𝓝 0] fun T => T ^ 2)
    (hG : (fun T => G T - c₂ * T - d₂ * T ^ 2) =o[𝓝 0] fun T => T ^ 2) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), F T < G T := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have hF' := hF.mono hle
  have hG' := hG.mono hle
  have hT1 : ∀ᶠ T in 𝓝[>] (0 : ℝ), T < 1 :=
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono hle
  rcases hlt with hc | ⟨hc, hd⟩
  · set ε := (c₂ - c₁) / 4 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hden : 0 < 4 * (|d₁ - d₂| + 1) := by positivity
    have hbound : 0 < (c₂ - c₁) / (4 * (|d₁ - d₂| + 1)) := div_pos (by linarith) hden
    have hgt : ∀ᶠ T in 𝓝[>] (0 : ℝ), T < (c₂ - c₁) / (4 * (|d₁ - d₂| + 1)) :=
      (gt_mem_nhds hbound).filter_mono hle
    filter_upwards [hF'.def hε0, hG'.def hε0, self_mem_nhdsWithin, hT1, hgt]
      with T hFT hGT hT0 hTlt hTb
    have hT : 0 < T := hT0
    have hTsq : T ^ 2 ≤ T := by nlinarith
    have hFabs : |F T - c₁ * T - d₁ * T ^ 2| ≤ ε * T := by
      have h := hFT
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hT] at h
      exact h.trans (mul_le_mul_of_nonneg_left hTsq hε0.le)
    have hGabs : |G T - c₂ * T - d₂ * T ^ 2| ≤ ε * T := by
      have h := hGT
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hT] at h
      exact h.trans (mul_le_mul_of_nonneg_left hTsq hε0.le)
    have hquad : |d₁ - d₂| * T ≤ (c₂ - c₁) / 4 := by
      have h1 : T * (4 * (|d₁ - d₂| + 1)) < (c₂ - c₁) := by
        rw [lt_div_iff₀ hden] at hTb
        linarith [hTb]
      have h2 : |d₁ - d₂| * T ≤ (|d₁ - d₂| + 1) * T := by
        nlinarith [abs_nonneg (d₁ - d₂), hT]
      nlinarith [h1, h2]
    have hFe := (abs_le.mp hFabs).2
    have hGe := (abs_le.mp hGabs).1
    have hD : d₁ * T ^ 2 - d₂ * T ^ 2 ≤ |d₁ - d₂| * T ^ 2 := by
      have := le_abs_self (d₁ - d₂)
      nlinarith [sq_nonneg T]
    have hD' : |d₁ - d₂| * T ^ 2 ≤ (c₂ - c₁) / 4 * T := by
      have := mul_le_mul_of_nonneg_right hquad hT.le
      nlinarith
    nlinarith
  · set ε := (d₂ - d₁) / 4 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    filter_upwards [hF'.def hε0, hG'.def hε0, self_mem_nhdsWithin] with T hFT hGT hT0
    have hT : 0 < T := hT0
    have hFabs : |F T - c₁ * T - d₁ * T ^ 2| ≤ ε * T ^ 2 := by
      have h := hFT
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hT] at h
      exact h
    have hGabs : |G T - c₂ * T - d₂ * T ^ 2| ≤ ε * T ^ 2 := by
      have h := hGT
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hT] at h
      exact h
    have hFe := (abs_le.mp hFabs).2
    have hGe := (abs_le.mp hGabs).1
    have hTsq : 0 < T ^ 2 := sq_pos_of_pos hT
    nlinarith

/-- Convert an eventual inequality on `𝓝[>] 0` into an explicit interval `(0, δ)`. -/
theorem exists_pos_forall_Ioo_of_eventually {P : ℝ → Prop}
    (h : ∀ᶠ T in 𝓝[>] (0 : ℝ), P T) :
    ∃ δ > 0, ∀ T ∈ Set.Ioo 0 δ, P T := by
  obtain ⟨δ, hδ, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp h
  exact ⟨δ, hδ, fun T hT => hsub hT⟩

/-- **Footnote 29** (MWG, p. 90), measure (3.I.5). For the three-good utility
`u(x) = x₁^(1/10) (x₃ + 2√x₂)^(9/10)` on `ℝ³_+`, base prices `p⁰ = (1, 1, 1)` and wealth
`w = 15/4` (full income `W = 19/4`), there is `δ > 0` such that for every revenue `0 < T < δ`,
the tax on good 1 at rate `t(T)` and the tax on good 2 at rate `s(T)` both raise revenue `T`,
the true deadweight loss (3.I.5) of tax 1 is strictly smaller than that of tax 2 (equivalently
the consumer strictly prefers tax 1), while the area-variation deadweight loss strictly ranks
tax 2 better than tax 1. -/
theorem footnote_3_I_29_ev :
    ∃ δ > 0, ∀ T ∈ Set.Ioo 0 δ,
      0 < fn29τ1 T ∧ 0 < fn29τ2 T ∧
      fn29τ1 T * fn29Demand fn29α fn29β (fn29p1 (fn29τ1 T)) fn29w 0 = T ∧
      fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 = T ∧
      (-T - equivalentVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p1 (fn29τ1 T)) fn29w <
        -T - equivalentVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p2 (fn29τ2 T)) fn29w) ∧
      (-areaVariation (fn29Demand fn29α fn29β) fn29p0 1 1 (1 + fn29τ2 T) fn29w -
          fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 <
        -areaVariation (fn29Demand fn29α fn29β) fn29p0 0 1 (1 + fn29τ1 T) fn29w -
          fn29τ1 T * fn29Demand fn29α fn29β (fn29p1 (fn29τ1 T)) fn29w 0) ∧
      indirectUtility (fn29Utility fn29α fn29β) (fn29p2 (fn29τ2 T)) fn29w <
        indirectUtility (fn29Utility fn29α fn29β) (fn29p1 (fn29τ1 T)) fn29w := by
  have hEV1 : (fun T => fn29DwlEV1T T - (0 : ℝ) * T - (18 / 19 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlEV1T_expansion
  have hEV2 : (fun T => fn29DwlEV2T T - (0 : ℝ) * T - (1 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlEV2T_expansion
  have hltEV := exists_pos_forall_Ioo_of_eventually
    (eventually_lt_of_taylor2 (Or.inr ⟨rfl, by norm_num⟩) hEV1 hEV2)
  have hAV1 : (fun T => fn29DwlAV1T T - (0 : ℝ) * T - (20 / 19 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlAV1T_expansion
  have hAV2 : (fun T => fn29DwlAV2T T - (0 : ℝ) * T - (1 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlAV2T_expansion
  have hltAV := exists_pos_forall_Ioo_of_eventually
    (eventually_lt_of_taylor2 (Or.inr ⟨rfl, by norm_num⟩) hAV2 hAV1)
  obtain ⟨δ₁, hδ₁, hEV⟩ := hltEV
  obtain ⟨δ₂, hδ₂, hAV⟩ := hltAV
  refine ⟨min (1 / 8) (min δ₁ δ₂), lt_min (by norm_num) (lt_min hδ₁ hδ₂), fun T hT => ?_⟩
  have hT0 : 0 < T := hT.1
  have hT8 : T ≤ 1 / 8 := le_of_lt (lt_of_lt_of_le hT.2 (min_le_left _ _))
  have hTδ₁ : T < δ₁ := lt_of_lt_of_le hT.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hTδ₂ : T < δ₂ := lt_of_lt_of_le hT.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hτ1 := fn29τ1_pos hT0 hT8
  have hτ1le := fn29τ1_le hT0 hT8
  have hτ2 := fn29τ2_pos hT0 hT8
  have hrev1 := fn29_revenue1 hT0 hT8
  have hrev2 := fn29_revenue2 hT0 hT8
  have hev1 : -T - equivalentVariation (fn29Utility fn29α fn29β) fn29p0
      (fn29p1 (fn29τ1 T)) fn29w = fn29DwlEV1T T := by
    rw [← fn29DwlEV1T_eq hT0 hT8, ← fn29_dwl_ev1_eq hτ1.le hτ1le]
    linarith [hrev1]
  have hev2 : -T - equivalentVariation (fn29Utility fn29α fn29β) fn29p0
      (fn29p2 (fn29τ2 T)) fn29w = fn29DwlEV2T T := by
    rw [← fn29DwlEV2T_eq hT0 hT8, ← fn29_dwl_ev2_eq hT0 hT8]
    linarith [hrev2]
  have hav1 : -areaVariation (fn29Demand fn29α fn29β) fn29p0 0 1 (1 + fn29τ1 T) fn29w -
      fn29τ1 T * fn29Demand fn29α fn29β (fn29p1 (fn29τ1 T)) fn29w 0 = fn29DwlAV1T T := by
    rw [← fn29DwlAV1T_eq hT0 hT8, ← fn29_dwl_av1_eq hτ1.le]
  have hav2 : -areaVariation (fn29Demand fn29α fn29β) fn29p0 1 1 (1 + fn29τ2 T) fn29w -
      fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 = fn29DwlAV2T T := by
    rw [← fn29DwlAV2T_eq hT0 hT8, ← fn29_dwl_av2_eq hT0 hT8]
  have hdwl : -T - equivalentVariation (fn29Utility fn29α fn29β) fn29p0
      (fn29p1 (fn29τ1 T)) fn29w < -T - equivalentVariation (fn29Utility fn29α fn29β) fn29p0
      (fn29p2 (fn29τ2 T)) fn29w := by
    rw [hev1, hev2]
    exact hEV T ⟨hT0, hTδ₁⟩
  have hcmp := two_taxes_compare (representsOn_utilityPref (nonnegOrthant 3) _)
    (fn29Utility_continuousOn fn29α_pos.le fn29α_lt.le)
    (fn29Utility_lns fn29α_pos fn29α_lt fn29β_pos) fn29p0_pos
    (fn29p1_pos hτ1.le) (fn29p2_pos hτ2.le) fn29w_pos T
  refine ⟨hτ1, hτ2, hrev1, hrev2, hdwl, ?_, hcmp.mpr hdwl⟩
  rw [hav1, hav2]
  exact hAV T ⟨hT0, hTδ₂⟩

/-- **Footnote 29** (MWG, p. 90), measure (3.I.6). The same strict reversal holds for the
deadweight loss measured at the pretax utility `u⁰`: `-CV - τ h_l(p^l, u⁰)`, with `h` given by
the project's `hicksianOf`. -/
theorem footnote_3_I_29_cv :
    ∃ δ > 0, ∀ T ∈ Set.Ioo 0 δ,
      0 < fn29τ1 T ∧ 0 < fn29τ2 T ∧
      fn29τ1 T * fn29Demand fn29α fn29β (fn29p1 (fn29τ1 T)) fn29w 0 = T ∧
      fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 = T ∧
      (-compensatingVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p1 (fn29τ1 T)) fn29w -
          fn29τ1 T * hicksianOf (fn29Utility fn29α fn29β) (fn29Demand fn29α fn29β)
            (fn29p1 (fn29τ1 T)) (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 0 <
        -compensatingVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p2 (fn29τ2 T)) fn29w -
          fn29τ2 T * hicksianOf (fn29Utility fn29α fn29β) (fn29Demand fn29α fn29β)
            (fn29p2 (fn29τ2 T)) (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 1) ∧
      (-areaVariation (fn29Demand fn29α fn29β) fn29p0 1 1 (1 + fn29τ2 T) fn29w -
          fn29τ2 T * fn29Demand fn29α fn29β (fn29p2 (fn29τ2 T)) fn29w 1 <
        -areaVariation (fn29Demand fn29α fn29β) fn29p0 0 1 (1 + fn29τ1 T) fn29w -
          fn29τ1 T * fn29Demand fn29α fn29β (fn29p1 (fn29τ1 T)) fn29w 0) := by
  have hCV1 : (fun T => fn29DwlCV1T T - (0 : ℝ) * T - (18 / 19 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlCV1T_expansion
  have hCV2 : (fun T => fn29DwlCV2T T - (0 : ℝ) * T - (1 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlCV2T_expansion
  have hltCV := exists_pos_forall_Ioo_of_eventually
    (eventually_lt_of_taylor2 (Or.inr ⟨rfl, by norm_num⟩) hCV1 hCV2)
  have hAV1 : (fun T => fn29DwlAV1T T - (0 : ℝ) * T - (20 / 19 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlAV1T_expansion
  have hAV2 : (fun T => fn29DwlAV2T T - (0 : ℝ) * T - (1 : ℝ) * T ^ 2) =o[𝓝 0]
      fun T => T ^ 2 := by
    simpa using fn29DwlAV2T_expansion
  have hltAV := exists_pos_forall_Ioo_of_eventually
    (eventually_lt_of_taylor2 (Or.inr ⟨rfl, by norm_num⟩) hAV2 hAV1)
  obtain ⟨δ₁, hδ₁, hCV⟩ := hltCV
  obtain ⟨δ₂, hδ₂, hAV⟩ := hltAV
  refine ⟨min (1 / 8) (min δ₁ δ₂), lt_min (by norm_num) (lt_min hδ₁ hδ₂), fun T hT => ?_⟩
  have hT0 : 0 < T := hT.1
  have hT8 : T ≤ 1 / 8 := le_of_lt (lt_of_lt_of_le hT.2 (min_le_left _ _))
  have hTδ₁ : T < δ₁ := lt_of_lt_of_le hT.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hTδ₂ : T < δ₂ := lt_of_lt_of_le hT.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hτ1 := fn29τ1_pos hT0 hT8
  have hτ2 := fn29τ2_pos hT0 hT8
  have hrev1 := fn29_revenue1 hT0 hT8
  have hrev2 := fn29_revenue2 hT0 hT8
  have hdcv : -compensatingVariation (fn29Utility fn29α fn29β) fn29p0
      (fn29p1 (fn29τ1 T)) fn29w -
      fn29τ1 T * hicksianOf (fn29Utility fn29α fn29β) (fn29Demand fn29α fn29β)
        (fn29p1 (fn29τ1 T)) (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 0 <
      -compensatingVariation (fn29Utility fn29α fn29β) fn29p0 (fn29p2 (fn29τ2 T)) fn29w -
      fn29τ2 T * hicksianOf (fn29Utility fn29α fn29β) (fn29Demand fn29α fn29β)
        (fn29p2 (fn29τ2 T)) (indirectUtility (fn29Utility fn29α fn29β) fn29p0 fn29w) 1 := by
    rw [fn29_dwl_cv1_eq hτ1.le, fn29_dwl_cv2_eq hT0 hT8, fn29DwlCV1T_eq hT0 hT8,
      fn29DwlCV2T_eq hT0 hT8]
    exact hCV T ⟨hT0, hTδ₁⟩
  refine ⟨hτ1, hτ2, hrev1, hrev2, hdcv, ?_⟩
  rw [fn29_dwl_av1_eq hτ1.le, fn29_dwl_av2_eq hT0 hT8, fn29DwlAV1T_eq hT0 hT8,
    fn29DwlAV2T_eq hT0 hT8]
  exact hAV T ⟨hT0, hTδ₂⟩

end MWG.ClassicalDemand
