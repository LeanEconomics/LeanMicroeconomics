/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.SquareRootAllocation
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Square-root savings: exact Bellman coefficients

Kreps I, Chapter 7, pp. 150–151, and Appendix 6, pp. 521–523. This module proves
the global one-period maximum and the exact convergence of the scalar value iteration
for discount 0.9 and equiprobable returns 1.05 and 1.12. `ContingentSavings` supplies
the full contingent-strategy comparison and `BinaryPathLaw` its infinite path-law bridge.
-/

namespace Kreps.DynamicChoice

open Filter
open scoped Topology BigOperators

/-- Cauchy's inequality bounds the square-root Bellman objective on the entire feasible interval. -/
theorem sqrtSavings_upper_bound {b wealth consume : ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ consume) (hcw : consume ≤ wealth) :
    Real.sqrt consume + b * Real.sqrt (wealth - consume) ≤
      Real.sqrt (1 + b ^ 2) * Real.sqrt wealth := by
  have hw : 0 ≤ wealth := hc.trans hcw
  have hs : 0 ≤ wealth - consume := sub_nonneg.mpr hcw
  have hx := Real.sq_sqrt hc
  have hy := Real.sq_sqrt hs
  have hz := Real.sq_sqrt hw
  have hq := Real.sq_sqrt (by positivity : 0 ≤ 1 + b ^ 2)
  have hvar := sq_nonneg (b * Real.sqrt consume - Real.sqrt (wealth - consume))
  have ht : 0 ≤ Real.sqrt (1 + b ^ 2) * Real.sqrt wealth := by positivity
  have ho : 0 ≤ Real.sqrt consume + b * Real.sqrt (wealth - consume) := by positivity
  have he : (Real.sqrt (1 + b ^ 2) * Real.sqrt wealth) ^ 2 = (1 + b ^ 2) * wealth := by
    rw [mul_pow, hq, hz]
  nlinarith

/-- The candidate saving fraction is the squared continuation weight times consumption. -/
theorem sqrtSavings_saving_identity (b wealth : ℝ) :
    wealth - wealth / (1 + b ^ 2) = b ^ 2 * (wealth / (1 + b ^ 2)) := by
  have hd : 1 + b ^ 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

/-- The global square-root bound is attained at the exact printed consumption fraction. -/
theorem sqrtSavings_attained {b wealth : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ wealth) :
    Real.sqrt (wealth / (1 + b ^ 2)) + b * Real.sqrt (wealth - wealth / (1 + b ^ 2)) =
      Real.sqrt (1 + b ^ 2) * Real.sqrt wealth := by
  have hd : 0 < 1 + b ^ 2 := by positivity
  have hc : 0 ≤ wealth / (1 + b ^ 2) := div_nonneg hw hd.le
  have hs : 0 ≤ wealth - wealth / (1 + b ^ 2) := by
    rw [sqrtSavings_saving_identity]; positivity
  have he : Real.sqrt (wealth - wealth / (1 + b ^ 2)) =
      b * Real.sqrt (wealth / (1 + b ^ 2)) := by
    rw [sqrtSavings_saving_identity, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
  have hx := Real.sq_sqrt hc
  have hy := Real.sq_sqrt hs
  have hz := Real.sq_sqrt hw
  have hq := Real.sq_sqrt hd.le
  have ht : 0 ≤ Real.sqrt (1 + b ^ 2) * Real.sqrt wealth := by positivity
  have ho : 0 ≤ Real.sqrt (wealth / (1 + b ^ 2)) +
      b * Real.sqrt (wealth - wealth / (1 + b ^ 2)) := by positivity
  have hsquare : (Real.sqrt (1 + b ^ 2) * Real.sqrt wealth) ^ 2 =
      (1 + b ^ 2) * wealth := by rw [mul_pow, hq, hz]
  nlinarith

/-- The exact fair-coin discounted mean square-root return. -/
noncomputable def sqrtReturnCoefficient : ℝ :=
  (9 / 20) * (Real.sqrt (21 / 20) + Real.sqrt (28 / 25))

/-- Both literal interest realizations give a strictly positive coefficient below one. -/
theorem sqrtReturnCoefficient_bounds : 0 < sqrtReturnCoefficient ∧ sqrtReturnCoefficient < 1 := by
  have h₁ : 0 < Real.sqrt (21 / 20 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h₂ : 0 < Real.sqrt (28 / 25 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have u₁ : Real.sqrt (21 / 20 : ℝ) ≤ 21 / 20 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  have u₂ : Real.sqrt (28 / 25 : ℝ) ≤ 28 / 25 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  unfold sqrtReturnCoefficient
  constructor <;> nlinarith

/-- Literal next-period values reduce to the scalar square-root Bellman objective. -/
theorem sqrtSavings_fair_return (C wealth consume : ℝ) :
    Real.sqrt consume + (9 / 10) *
      ((1 / 2) * (C * Real.sqrt ((21 / 20) * (wealth - consume))) +
        (1 / 2) * (C * Real.sqrt ((28 / 25) * (wealth - consume)))) =
      Real.sqrt consume + (sqrtReturnCoefficient * C) * Real.sqrt (wealth - consume) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 21 / 20),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 28 / 25)]
  unfold sqrtReturnCoefficient
  ring

/-- Scalar coefficients obtained by the book's finite-horizon value iteration from zero. -/
noncomputable def sqrtSavingsCoefficient : ℕ → ℝ
  | 0 => 0
  | n + 1 => Real.sqrt (1 + sqrtReturnCoefficient ^ 2 * sqrtSavingsCoefficient n ^ 2)

/-- Every finite-horizon scalar coefficient is nonnegative. -/
theorem sqrtSavingsCoefficient_nonneg (n : ℕ) : 0 ≤ sqrtSavingsCoefficient n := by
  cases n with
  | zero => simp [sqrtSavingsCoefficient]
  | succ n => exact Real.sqrt_nonneg _

/-- Squared Bellman coefficients equal a finite geometric sum exactly. -/
theorem sqrtSavingsCoefficient_sq (n : ℕ) :
    sqrtSavingsCoefficient n ^ 2 = ∑ i ∈ Finset.range n, (sqrtReturnCoefficient ^ 2) ^ i := by
  induction n with
  | zero => simp [sqrtSavingsCoefficient]
  | succ n ih =>
      rw [sqrtSavingsCoefficient, Real.sq_sqrt (by positivity), ih]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, pow_succ', ← Finset.mul_sum]
      ring

/-- The exact finite limit of the value coefficients. -/
noncomputable def sqrtSavingsLimit : ℝ := Real.sqrt (1 / (1 - sqrtReturnCoefficient ^ 2))

/-- The scalar value iteration converges to the exact finite square-root constant. -/
theorem sqrtSavingsCoefficient_converges :
    Tendsto sqrtSavingsCoefficient atTop (𝓝 sqrtSavingsLimit) := by
  have hk := sqrtReturnCoefficient_bounds
  have hq : sqrtReturnCoefficient ^ 2 < 1 := by nlinarith
  have hs := (hasSum_geometric_of_lt_one (sq_nonneg sqrtReturnCoefficient) hq).tendsto_sum_nat
  have he : sqrtSavingsCoefficient = fun n =>
      Real.sqrt (∑ i ∈ Finset.range n, (sqrtReturnCoefficient ^ 2) ^ i) := by
    funext n
    rw [← sqrtSavingsCoefficient_sq, Real.sqrt_sq (sqrtSavingsCoefficient_nonneg n)]
  rw [he]
  simpa only [sqrtSavingsLimit, one_div, Function.comp_def] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hs

/-- The exact constant fraction of wealth prescribed for current consumption. -/
noncomputable def sqrtSavingsFraction : ℝ := 1 - sqrtReturnCoefficient ^ 2

/-- The exact consumption fraction lies strictly between zero and one. -/
theorem sqrtSavingsFraction_bounds : 0 < sqrtSavingsFraction ∧ sqrtSavingsFraction < 1 := by
  have hk := sqrtReturnCoefficient_bounds
  unfold sqrtSavingsFraction
  constructor <;> nlinarith

/-- The limiting value coefficient is positive and its squared reciprocal is the fraction. -/
theorem sqrtSavingsLimit_characterization : 0 < sqrtSavingsLimit ∧
    sqrtSavingsLimit ^ 2 * sqrtSavingsFraction = 1 := by
  have hf := sqrtSavingsFraction_bounds.1
  constructor
  · exact Real.sqrt_pos.mpr (div_pos (by norm_num) hf)
  · change Real.sqrt (1 / sqrtSavingsFraction) ^ 2 * sqrtSavingsFraction = 1
    rw [Real.sq_sqrt (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 1) hf))]
    field_simp

/-- The exact limiting coefficient solves the scalar Bellman fixed-point equation. -/
theorem sqrtSavingsLimit_fixed :
    Real.sqrt (1 + (sqrtReturnCoefficient * sqrtSavingsLimit) ^ 2) = sqrtSavingsLimit := by
  have hc := sqrtSavingsLimit_characterization
  have he : 1 + (sqrtReturnCoefficient * sqrtSavingsLimit) ^ 2 = sqrtSavingsLimit ^ 2 := by
    have h := hc.2
    unfold sqrtSavingsFraction at h
    nlinarith
  rw [he, Real.sqrt_sq hc.1.le]

/-- The limiting Bellman maximizer consumes the exact fixed fraction of current wealth. -/
theorem sqrtSavings_fraction_identity (wealth : ℝ) :
    wealth / (1 + (sqrtReturnCoefficient * sqrtSavingsLimit) ^ 2) =
      sqrtSavingsFraction * wealth := by
  have hc := sqrtSavingsLimit_characterization
  have hd : 1 + (sqrtReturnCoefficient * sqrtSavingsLimit) ^ 2 ≠ 0 := by positivity
  apply (div_eq_iff hd).mpr
  have he : sqrtSavingsFraction * (1 + (sqrtReturnCoefficient * sqrtSavingsLimit) ^ 2) = 1 := by
    have hs : 1 + (sqrtReturnCoefficient * sqrtSavingsLimit) ^ 2 = sqrtSavingsLimit ^ 2 := by
      have h := hc.2
      unfold sqrtSavingsFraction at h
      nlinarith
    rw [hs, mul_comm, hc.2]
  calc
    wealth = wealth * 1 := by ring
    _ = wealth * (sqrtSavingsFraction *
        (1 + (sqrtReturnCoefficient * sqrtSavingsLimit) ^ 2)) := by rw [he]
    _ = _ := by ring

/-- The candidate value globally dominates every feasible one-period consumption choice. -/
theorem sqrtSavings_bellman_bound {wealth consume : ℝ} (hc : 0 ≤ consume)
    (hcw : consume ≤ wealth) :
    Real.sqrt consume + (9 / 10) *
      ((1 / 2) * (sqrtSavingsLimit * Real.sqrt ((21 / 20) * (wealth - consume))) +
        (1 / 2) * (sqrtSavingsLimit * Real.sqrt ((28 / 25) * (wealth - consume)))) ≤
      sqrtSavingsLimit * Real.sqrt wealth := by
  rw [sqrtSavings_fair_return]
  simpa only [sqrtSavingsLimit_fixed] using sqrtSavings_upper_bound
    (mul_nonneg sqrtReturnCoefficient_bounds.1.le sqrtSavingsLimit_characterization.1.le) hc hcw

/-- The fixed-fraction action attains the limiting Bellman bound, including zero wealth. -/
theorem sqrtSavings_bellman_attained {wealth : ℝ} (hw : 0 ≤ wealth) :
    Real.sqrt (sqrtSavingsFraction * wealth) + (9 / 10) *
      ((1 / 2) * (sqrtSavingsLimit *
        Real.sqrt ((21 / 20) * (wealth - sqrtSavingsFraction * wealth))) +
      (1 / 2) * (sqrtSavingsLimit *
        Real.sqrt ((28 / 25) * (wealth - sqrtSavingsFraction * wealth)))) =
      sqrtSavingsLimit * Real.sqrt wealth := by
  rw [sqrtSavings_fair_return, ← sqrtSavings_fraction_identity]
  simpa only [sqrtSavingsLimit_fixed] using sqrtSavings_attained
    (mul_nonneg sqrtReturnCoefficient_bounds.1.le sqrtSavingsLimit_characterization.1.le) hw

/-- Rational bounds certify the square-root return coefficient used in the printed decimals. -/
theorem sqrtReturnCoefficient_decimal_bounds :
    (9373480204597 / 10000000000000 : ℝ) < sqrtReturnCoefficient ∧
      sqrtReturnCoefficient < 9373480204599 / 10000000000000 := by
  have hs₁ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21 / 20)
  have hs₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 28 / 25)
  have hn₁ := Real.sqrt_nonneg (21 / 20 : ℝ)
  have hn₂ := Real.sqrt_nonneg (28 / 25 : ℝ)
  have hl₁ : (10246950765959 / 10000000000000 : ℝ) < Real.sqrt (21 / 20) := by nlinarith
  have hu₁ : Real.sqrt (21 / 20 : ℝ) < 10246950765960 / 10000000000000 := by nlinarith
  have hl₂ : (10583005244258 / 10000000000000 : ℝ) < Real.sqrt (28 / 25) := by nlinarith
  have hu₂ : Real.sqrt (28 / 25 : ℝ) < 10583005244259 / 10000000000000 := by nlinarith
  unfold sqrtReturnCoefficient
  constructor <;> linarith

/-- The printed 12.137869 percent consumption share is certified by rational bounds. -/
theorem sqrtSavingsFraction_decimal_bounds :
    (121378685 / 1000000000 : ℝ) < sqrtSavingsFraction ∧
      sqrtSavingsFraction < 121378695 / 1000000000 := by
  have hk := sqrtReturnCoefficient_decimal_bounds
  unfold sqrtSavingsFraction
  constructor <;> nlinarith

/-- The printed value coefficient 2.87030984 is certified to its displayed precision. -/
theorem sqrtSavingsLimit_decimal_bounds :
    (2870309835 / 1000000000 : ℝ) < sqrtSavingsLimit ∧
      sqrtSavingsLimit < 2870309845 / 1000000000 := by
  have hk := sqrtReturnCoefficient_decimal_bounds
  have hc := sqrtSavingsLimit_characterization
  have hf : (121378688539 / 1000000000000 : ℝ) < sqrtSavingsFraction ∧
      sqrtSavingsFraction < 121378688541 / 1000000000000 := by
    unfold sqrtSavingsFraction
    constructor <;> nlinarith
  have h₁ := mul_nonneg (sq_nonneg sqrtSavingsLimit) (sub_nonneg.mpr hf.1.le)
  have h₂ := mul_nonneg (sq_nonneg sqrtSavingsLimit) (sub_nonneg.mpr hf.2.le)
  constructor <;> nlinarith

/-- The literal finite-horizon Bellman iteration has the claimed square-root value function. -/
theorem sqrtSavings_finite_bellman (n : ℕ) {wealth : ℝ} (hw : 0 ≤ wealth) :
    ((sqrtSavingsCoefficient (n + 1) * Real.sqrt wealth : ℝ) : EReal) =
      ⨆ consume : ℝ, ⨆ (_ : 0 ≤ consume ∧ consume ≤ wealth),
        ((Real.sqrt consume + (9 / 10) *
          ((1 / 2) * (sqrtSavingsCoefficient n * Real.sqrt ((21 / 20) * (wealth - consume))) +
            (1 / 2) * (sqrtSavingsCoefficient n *
              Real.sqrt ((28 / 25) * (wealth - consume)))) : ℝ) : EReal) := by
  let b := sqrtReturnCoefficient * sqrtSavingsCoefficient n
  have hb : 0 ≤ b := mul_nonneg sqrtReturnCoefficient_bounds.1.le
    (sqrtSavingsCoefficient_nonneg n)
  have he : Real.sqrt (1 + b ^ 2) = sqrtSavingsCoefficient (n + 1) := by
    simp only [b, mul_pow, sqrtSavingsCoefficient]
  apply le_antisymm
  · have hd : 0 < 1 + b ^ 2 := by positivity
    have hc : 0 ≤ wealth / (1 + b ^ 2) := div_nonneg hw hd.le
    have hcw : wealth / (1 + b ^ 2) ≤ wealth := by
      apply (div_le_iff₀ hd).mpr
      nlinarith [mul_nonneg hw (sq_nonneg b)]
    apply le_iSup_of_le (wealth / (1 + b ^ 2))
    apply le_iSup_of_le ⟨hc, hcw⟩
    rw [sqrtSavings_fair_return]
    change ((sqrtSavingsCoefficient (n + 1) * Real.sqrt wealth : ℝ) : EReal) ≤
      ((Real.sqrt (wealth / (1 + b ^ 2)) + b *
        Real.sqrt (wealth - wealth / (1 + b ^ 2)) : ℝ) : EReal)
    rw [sqrtSavings_attained hb hw, he]
  · apply iSup_le
    intro consume
    apply iSup_le
    rintro ⟨hc, hcw⟩
    rw [sqrtSavings_fair_return]
    exact EReal.coe_le_coe (by simpa only [he] using sqrtSavings_upper_bound hb hc hcw)

end Kreps.DynamicChoice
