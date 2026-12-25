/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import BorgersScreening.NonlinearPricing

/-!
# Nonlinear pricing: Example 2.1

Börgers, pp. 25-26, equations (2.34)-(2.40): `c = 1`, `ν(q) = √q`, types uniform on `[0, 1]`. The
optimal schedule, the transfers, the tariff `t(q) = q/2 + √q/2` that implements them, and the
quantity discount.

`√q` has an infinite slope at zero, so the example does not satisfy the assumptions stated on p. 18
(`example_2_1_outside_assumptions`); Proposition 2.6 is applied in its general form.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The square root has the properties of `ν` used in Section 2.3. -/
theorem nonlinearUtility_sqrt : NonlinearUtility Real.sqrt where
  zero := Real.sqrt_zero
  cont := Real.continuous_sqrt.continuousOn
  strictMono := Real.strictMonoOn_sqrt
  strictConcave := Real.strictConcaveOn_sqrt
  diff _ hq := (Real.hasDerivAt_sqrt hq.ne').differentiableAt

/-- The slope of `√` at a positive quantity. -/
theorem nonlinear_deriv_sqrt {q : ℝ} (hq : 0 < q) : deriv Real.sqrt q = 1 / (2 * √q) :=
  (Real.hasDerivAt_sqrt hq.ne').deriv

/-- `ν(q) = √q` is not differentiable at zero, so Example 2.1 is outside the assumptions of p. 18
(`ν` twice differentiable at every `q ≥ 0`), whatever functions are taken as derivatives. -/
theorem example_2_1_outside_assumptions : ¬ ∃ ν₁ ν₂, NonlinearSmoothUtility Real.sqrt ν₁ ν₂ := by
  rintro ⟨ν₁, ν₂, h⟩
  have h0 := h.pos 0 le_rfl
  have hy : 0 < 1 / (2 * (ν₁ 0 + 1)) := by positivity
  have hx : 0 < (1 / (2 * (ν₁ 0 + 1))) ^ 2 := by positivity
  have h1 := h.strictAntiOn₁ (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx
  rw [← (h.hasDerivAt hx).deriv, nonlinear_deriv_sqrt hx, Real.sqrt_sq hy.le] at h1
  have h2 : 1 / (2 * (1 / (2 * (ν₁ 0 + 1)))) = ν₁ 0 + 1 := by field_simp
  linarith

/-- The data of Example 2.1 satisfy the assumptions of the general model. -/
theorem nonlinearModel_sqrt : NonlinearModel Real.sqrt (fun _ => 1) 1 0 1 where
  cost_pos := one_pos
  lo_lt_hi := one_pos
  utility := nonlinearUtility_sqrt
  density := nonlinearDensity_uniform
  top_trades := by
    refine ⟨(1 / 4) ^ 2, by norm_num, ?_⟩
    rw [nonlinear_deriv_sqrt (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  top_finite := by
    refine ⟨1, one_pos, ?_⟩
    rw [nonlinear_deriv_sqrt one_pos, Real.sqrt_one]
    norm_num

/-- The mechanism of Example 2.1: types up to `1/2` buy nothing and pay nothing; a type `θ > 1/2`
buys `(θ - 1/2)²` and pays `θ²/2 - 1/8`. -/
noncomputable def nonlinearSqrtMechanism : NonlinearMechanism (Set.Icc 0 1) where
  q θ := if θ ≤ 1 / 2 then 0 else (θ - 1 / 2) ^ 2
  t θ := if θ ≤ 1 / 2 then 0 else 1 / 2 * θ ^ 2 - 1 / 8
  q_nonneg θ _ := by split_ifs <;> positivity

/-- Types up to `1/2` buy nothing. -/
theorem nonlinearSqrt_low {θ : ℝ} (h : θ ≤ 1 / 2) : nonlinearSqrtMechanism.q θ = 0 := by
  simp only [nonlinearSqrtMechanism, h, ↓reduceIte]

/-- Types above `1/2` buy `(θ - 1/2)²`. -/
theorem nonlinearSqrt_high {θ : ℝ} (h : 1 / 2 < θ) :
    nonlinearSqrtMechanism.q θ = (θ - 1 / 2) ^ 2 := by
  simp only [nonlinearSqrtMechanism, not_le.2 h, ↓reduceIte]

/-- The utility from the quantity: `√(q(θ)) = max(θ - 1/2, 0)`. -/
theorem nonlinearSqrt_utility (θ : ℝ) :
    √(nonlinearSqrtMechanism.q θ) = max (θ - 1 / 2) 0 := by
  simp only [nonlinearSqrtMechanism]
  split_ifs with h
  · rw [Real.sqrt_zero, max_eq_right (by linarith)]
  · push Not at h
    rw [Real.sqrt_sq (by linarith), max_eq_left (by linarith)]

/-- The integral in (2.37). -/
theorem nonlinearSqrt_integral {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ x in (0 : ℝ)..θ, √(nonlinearSqrtMechanism.q x) =
      if θ ≤ 1 / 2 then 0 else (θ - 1 / 2) ^ 2 / 2 := by
  simp only [nonlinearSqrt_utility]
  have hz : ∀ b, 0 ≤ b → b ≤ 1 / 2 → ∫ x in (0 : ℝ)..b, max (x - 1 / 2) 0 = 0 := by
    intro b hb0 hb
    have h0 : ∫ x in (0 : ℝ)..b, max (x - 1 / 2) 0 = ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hb0] at hx
      exact max_eq_right (by linarith [hx.2])
    rw [h0, intervalIntegral.integral_zero]
  split_ifs with h
  · exact hz θ hθ h
  · push Not at h
    have hc : Continuous fun x : ℝ => max (x - 1 / 2) 0 := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
      (hc.intervalIntegrable (1 / 2) θ), hz _ (by norm_num) le_rfl, zero_add]
    have : ∫ x in (1 / 2 : ℝ)..θ, max (x - 1 / 2) 0 = ∫ x in (1 / 2 : ℝ)..θ, (x - 1 / 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h.le] at hx
      exact max_eq_left (by linarith [hx.1])
    rw [this, intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]
    ring

/-- The conditions of Proposition 2.6 hold for the mechanism of Example 2.1 ((2.35)-(2.37),
pp. 25-26). -/
theorem example_2_1_conditions :
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, NonlinearFOC Real.sqrt 1
      (θ - (1 - ∫ _ in (0 : ℝ)..θ, (1 : ℝ)) / 1) (nonlinearSqrtMechanism.q θ)) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, nonlinearSqrtMechanism.t θ =
      θ * √(nonlinearSqrtMechanism.q θ) - ∫ x in (0 : ℝ)..θ, √(nonlinearSqrtMechanism.q x) := by
  refine ⟨fun θ _ => ?_, fun θ hθ => ?_⟩
  · rw [equation_2_34]
    rcases le_or_gt θ (1 / 2) with h | h
    · refine Or.inl ⟨nonlinearSqrt_low h, fun x hx => ?_⟩
      have := mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * θ - 1 ≤ 0)
        (nonlinear_deriv_nonneg nonlinearUtility_sqrt hx)
      linarith
    · have h0 : 0 < θ - 1 / 2 := by linarith
      rw [nonlinearSqrt_high h]
      refine Or.inr ⟨by positivity, ?_⟩
      rw [nonlinear_deriv_sqrt (by positivity), Real.sqrt_sq h0.le]
      rw [mul_one_div, div_eq_one_iff_eq (by linarith)]
      ring
  · rw [nonlinearSqrt_integral hθ.1, nonlinearSqrt_utility]
    simp only [nonlinearSqrtMechanism]
    split_ifs with h
    · rw [max_eq_right (by linarith)]
      ring
    · push Not at h
      rw [max_eq_left (by linarith)]
      ring

/-- **Example 2.1** (Börgers, pp. 25-26). The mechanism with `q(θ) = 0`, `t(θ) = 0` for `θ ≤ 1/2`
and `q(θ) = (θ - 1/2)²`, `t(θ) = θ²/2 - 1/8` for `θ > 1/2` is incentive compatible and individually
rational, maximises expected profit among all such direct mechanisms, and every maximiser agrees
with it for almost every type. -/
theorem example_2_1 :
    NonlinearIC Real.sqrt nonlinearSqrtMechanism ∧ NonlinearIR Real.sqrt nonlinearSqrtMechanism ∧
    ∀ m : NonlinearMechanism (Set.Icc 0 1), NonlinearIC Real.sqrt m → NonlinearIR Real.sqrt m →
      nonlinearProfit (fun _ => 1) 1 m ≤ nonlinearProfit (fun _ => 1) 1 nonlinearSqrtMechanism ∧
      (nonlinearProfit (fun _ => 1) 1 m = nonlinearProfit (fun _ => 1) 1 nonlinearSqrtMechanism →
        ∀ᵐ θ ∂(volume.restrict (Set.Icc 0 1)),
          m.q θ = nonlinearSqrtMechanism.q θ ∧ m.t θ = nonlinearSqrtMechanism.t θ) :=
  (proposition_2_6_general nonlinearModel_sqrt nonlinearRegular_uniform nonlinearSqrtMechanism
    example_2_1_conditions.1 example_2_1_conditions.2).2

/-- **Equation (2.35)** (Börgers, p. 25): exactly the types `θ ≤ 1/2` buy nothing. -/
theorem equation_2_35 (θ : ℝ) : nonlinearSqrtMechanism.q θ = 0 ↔ θ ≤ 1 / 2 := by
  rcases le_or_gt θ (1 / 2) with h | h
  · exact ⟨fun _ => h, fun _ => nonlinearSqrt_low h⟩
  · rw [nonlinearSqrt_high h]
    refine ⟨fun h1 => ?_, fun h1 => absurd h1 (not_le.2 h)⟩
    have : 0 < (θ - 1 / 2) ^ 2 := pow_pos (by linarith) 2
    linarith

/-- The optimal expected profit in Example 2.1 is `1/24` (not stated in the book). -/
theorem example_2_1_profit :
    nonlinearProfit (fun _ => 1) 1 nonlinearSqrtMechanism = 1 / 24 := by
  let g : ℝ → ℝ := fun θ => if θ ≤ 1 / 2 then 0 else 1 / 2 * θ ^ 2 - 1 / 8 - (θ - 1 / 2) ^ 2
  have hg : Continuous g := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    rintro x rfl
    norm_num
  have h1 : nonlinearProfit (fun _ => 1) 1 nonlinearSqrtMechanism = ∫ θ in (0 : ℝ)..1, g θ := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
    simp only [nonlinearSqrtMechanism, g]
    split_ifs <;> ring
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (1 / 2))
      (hg.intervalIntegrable (1 / 2) 1)]
  have h2 : ∫ θ in (0 : ℝ)..(1 / 2), g θ = ∫ _ in (0 : ℝ)..(1 / 2), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [g, hx.2, ↓reduceIte]
  have h3 : ∫ θ in (1 / 2 : ℝ)..1, g θ =
      ∫ θ in (1 / 2 : ℝ)..1, (1 / 2 * θ - 1 / 2 * θ ^ 2 + (1 / 2 * θ - 3 / 8)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [g]
    split_ifs with h
    · have : x = 1 / 2 := le_antisymm h hx.1
      subst this
      norm_num
    · ring
  rw [h2, h3, intervalIntegral.integral_zero]
  have hd : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt
      (fun θ : ℝ => 1 / 2 * θ ^ 2 - 1 / 6 * θ ^ 3 - 3 / 8 * θ)
      (1 / 2 * x - 1 / 2 * x ^ 2 + (1 / 2 * x - 3 / 8)) x := by
    intro x _
    have := (((hasDerivAt_pow 2 x).const_mul (1 / 2)).sub
      ((hasDerivAt_pow 3 x).const_mul (1 / 6))).sub ((hasDerivAt_id x).const_mul (3 / 8))
    refine this.congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- The tariff of Example 2.1: the price `q/2 + √q/2` of the quantity `q`. -/
noncomputable def nonlinearSqrtTariff (q : ℝ) : ℝ := 1 / 2 * q + 1 / 2 * √q

/-- **Equation (2.38)** (Börgers, p. 26): for `q > 0` the type that buys `q` is `√q + 1/2`. -/
theorem equation_2_38 {q θ : ℝ} (hq : 0 < q) :
    nonlinearSqrtMechanism.q θ = q ↔ θ = √q + 1 / 2 := by
  have hs := Real.sqrt_pos.2 hq
  constructor
  · intro h
    have h1 := nonlinearSqrt_utility θ
    rw [h] at h1
    rcases max_choice (θ - 1 / 2) 0 with h2 | h2 <;> rw [h2] at h1 <;> linarith
  · rintro rfl
    rw [nonlinearSqrt_high (by linarith), add_sub_cancel_right, Real.sq_sqrt hq.le]

/-- **Equation (2.39)** (Börgers, p. 26): the optimal transfers are the tariff
`t(q) = q/2 + √q/2`, evaluated at the quantity bought. -/
theorem equation_2_39 (θ : ℝ) :
    nonlinearSqrtMechanism.t θ = nonlinearSqrtTariff (nonlinearSqrtMechanism.q θ) := by
  rw [nonlinearSqrtTariff, nonlinearSqrt_utility]
  simp only [nonlinearSqrtMechanism]
  split_ifs with h
  · rw [max_eq_right (by linarith)]
    ring
  · push Not at h
    rw [max_eq_left (by linarith)]
    ring

/-- **The optimal nonlinear pricing scheme** (Börgers, p. 26). The quantities bought are exactly
those in `[0, 1/4]`, and when the buyer may choose any quantity in `[0, 1/4]` at the tariff
`q/2 + √q/2`, the unique best choice of type `θ` is the quantity `q(θ)` of the optimal mechanism. -/
theorem claim_2_3_tariff :
    nonlinearSqrtMechanism.q '' Set.Icc 0 1 = Set.Icc 0 (1 / 4) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) (1 / 4), q ≠ nonlinearSqrtMechanism.q θ →
      θ * √q - nonlinearSqrtTariff q < θ * √(nonlinearSqrtMechanism.q θ) -
        nonlinearSqrtTariff (nonlinearSqrtMechanism.q θ) := by
  constructor
  · ext q
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨nonlinearSqrtMechanism.q_nonneg θ hθ, ?_⟩
      simp only [nonlinearSqrtMechanism]
      split_ifs with h
      · norm_num
      · nlinarith [hθ.2]
    · intro hq
      rcases hq.1.eq_or_lt with rfl | h
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, (equation_2_35 0).2 (by norm_num)⟩
      · refine ⟨√q + 1 / 2, ⟨by positivity, ?_⟩, (equation_2_38 h).2 rfl⟩
        have : √q ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [hq.2]⟩
        linarith
  · intro θ _ q hq hne
    have hs := Real.sq_sqrt hq.1
    have hs0 := Real.sqrt_nonneg q
    have hq' := nonlinearSqrt_utility θ
    have hs1 : √(nonlinearSqrtMechanism.q θ) ^ 2 = nonlinearSqrtMechanism.q θ :=
      Real.sq_sqrt (by simp only [nonlinearSqrtMechanism]; split_ifs <;> positivity)
    have hne' : √q ≠ max (θ - 1 / 2) 0 := by
      intro h
      rw [← hq'] at h
      rw [h] at hs
      exact hne (hs.symm.trans hs1)
    have e1 : θ * √q - nonlinearSqrtTariff q = (θ - 1 / 2) * √q - √q ^ 2 / 2 := by
      rw [nonlinearSqrtTariff, hs]
      ring
    have e2 : θ * √(nonlinearSqrtMechanism.q θ) - nonlinearSqrtTariff (nonlinearSqrtMechanism.q θ) =
        (θ - 1 / 2) * √(nonlinearSqrtMechanism.q θ) - √(nonlinearSqrtMechanism.q θ) ^ 2 / 2 := by
      rw [nonlinearSqrtTariff, hs1]
      ring
    rw [e1, e2, hq']
    rcases le_total (θ - 1 / 2) 0 with h | h
    · rw [max_eq_right h] at hne' ⊢
      have h1 : 0 < √q := lt_of_le_of_ne hs0 (Ne.symm hne')
      have h2 := mul_nonpos_of_nonpos_of_nonneg h hs0
      have h3 := pow_pos h1 2
      linarith
    · rw [max_eq_left h] at hne' ⊢
      have h1 := sq_pos_of_ne_zero (sub_ne_zero.2 hne')
      linarith

/-- **Equation (2.40), quantity discount** (Börgers, p. 26): for `q > 0` the price per unit is
`1/2 + 1/(2√q)`, and it is strictly decreasing in `q`. -/
theorem equation_2_40 :
    (∀ q, 0 < q → nonlinearSqrtTariff q / q = 1 / 2 + 1 / (2 * √q)) ∧
      StrictAntiOn (fun q => nonlinearSqrtTariff q / q) (Set.Ioi 0) := by
  have h : ∀ q, 0 < q → nonlinearSqrtTariff q / q = 1 / 2 + 1 / (2 * √q) := by
    intro q hq
    have h1 := Real.sqrt_pos.2 hq
    have h2 := Real.sq_sqrt hq.le
    rw [nonlinearSqrtTariff]
    field_simp
    linear_combination h2
  refine ⟨h, fun x hx y hy hxy => ?_⟩
  simp only
  rw [h x hx, h y hy]
  have h1 := Real.sqrt_pos.2 hx
  have h2 := Real.sqrt_lt_sqrt (le_of_lt hx) hxy
  have := one_div_lt_one_div_of_lt (by linarith : 0 < 2 * √x) (by linarith : 2 * √x < 2 * √y)
  linarith

end Borgers.Screening
