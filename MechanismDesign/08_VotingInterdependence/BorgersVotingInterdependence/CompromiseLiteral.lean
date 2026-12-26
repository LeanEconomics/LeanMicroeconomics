/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.CompromiseModel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# An incentive-compatible mechanism that is certain to compromise exactly when it is efficient

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 8.4 (p. 152).

The book describes the first best as "choice of the compromise with probability 1 if and only if
`θ₁ + θ₂ ≥ 1`". Read literally this only says that the probability is below 1 when
`θ₁ + θ₂ < 1`; the first best also requires that it is 0 there (`claim_8_4_efficient`). The
difference matters. With uniformly distributed types the mechanism `softMechanism`,

`qb = min (θ₁ + θ₂) 1`, `qa = max (1 - θ₁ - θ₂) 0 * (1 + θ₁ - θ₂) / 2`,
`qc = max (1 - θ₁ - θ₂) 0 * (1 + θ₂ - θ₁) / 2`,

is Bayesian incentive-compatible (`softMechanism_isBIC`) and picks the compromise with probability
1 if and only if `θ₁ + θ₂ ≥ 1` (`claim_8_4_impossibility_printed_false`). The correct impossibility
result is `claim_8_4_impossibility`.
-/

namespace Borgers.VotingInterdependence

open MeasureTheory

/-- A mechanism that compromises with probability `min (θ₁ + θ₂) 1`. -/
noncomputable def softMechanism : CompromiseMechanism where
  qa := fun x y => max (1 - x - y) 0 * (1 + x - y) / 2
  qb := fun x y => min (x + y) 1
  qc := fun x y => max (1 - x - y) 0 * (1 + y - x) / 2
  measurable_qa := by unfold Function.uncurry; fun_prop
  measurable_qb := by unfold Function.uncurry; fun_prop
  measurable_qc := by unfold Function.uncurry; fun_prop
  qa_nonneg := fun x hx y hy =>
    div_nonneg (mul_nonneg (le_max_right _ _) (by linarith [hx.1, hy.2])) zero_le_two
  qb_nonneg := fun x hx y hy => le_min (add_nonneg hx.1 hy.1) zero_le_one
  qc_nonneg := fun x hx y hy =>
    div_nonneg (mul_nonneg (le_max_right _ _) (by linarith [hx.2, hy.1])) zero_le_two
  sum_one := fun x _ y _ => by
    rcases le_total (x + y) 1 with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring

theorem uniformTypes_law : uniformTypes.law = volume.restrict (Set.Icc 0 1) := by
  simp [CompromiseTypes.law, uniformTypes]

/-- The interim expected utility in `softMechanism` with uniformly distributed types. -/
theorem softMechanism_utility {θ r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    utilityOne uniformTypes softMechanism θ r =
      (1 - r) ^ 2 * (1 + 2 * r) / 6 + θ * (1 - (1 - r) ^ 2 / 2) := by
  let g : ℝ → ℝ := fun s => max (1 - r - s) 0 * (1 + r - s) / 2 + θ * min (r + s) 1
  have hg : Continuous g := by fun_prop
  have h0 : utilityOne uniformTypes softMechanism θ r = ∫ s in (0 : ℝ)..1, g s := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, utilityOne,
      uniformTypes_law]
    rfl
  -- below `1 - r` the compromise is uncertain
  have h1 : ∫ s in (0 : ℝ)..(1 - r), g s =
      (1 - r) ^ 2 * (1 + 2 * r) / 6 + θ * (r * (1 - r) + (1 - r) ^ 2 / 2) := by
    have e : ∫ s in (0 : ℝ)..(1 - r), g s =
        ∫ s in (0 : ℝ)..(1 - r), ((1 - r - s) * (1 + r - s) / 2 + θ * (r + s)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith [hr.2])] at hs
      simp only [g]
      rw [max_eq_left (by linarith [hs.2]), min_eq_left (by linarith [hs.2])]
    have hd : ∀ s ∈ Set.uIcc 0 (1 - r), HasDerivAt
        (fun s => ((1 - r ^ 2) * s - s ^ 2 + s ^ 3 / 3) / 2 + θ * (r * s + s ^ 2 / 2))
        ((1 - r - s) * (1 + r - s) / 2 + θ * (r + s)) s := by
      intro s _
      have d0 : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id' s
      have d1 := d0.const_mul (1 - r ^ 2)
      have d2 := hasDerivAt_pow 2 s
      have d3 := (hasDerivAt_pow 3 s).div_const 3
      have d4 := (d0.const_mul r).add ((hasDerivAt_pow 2 s).div_const 2)
      refine ((((d1.sub d2).add d3).div_const 2).add (d4.const_mul θ)).congr_deriv ?_
      norm_num
      ring
    have hc : Continuous fun s : ℝ => (1 - r - s) * (1 + r - s) / 2 + θ * (r + s) := by fun_prop
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    ring
  -- above `1 - r` it is certain
  have h2 : ∫ s in (1 - r)..1, g s = θ * r := by
    have e : ∫ s in (1 - r)..1, g s = ∫ _ in (1 - r)..1, θ := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith [hr.1])] at hs
      simp only [g]
      rw [max_eq_right (by linarith [hs.1]), min_eq_right (by linarith [hs.1])]
      ring
    rw [e, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h0, ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (1 - r))
    (hg.intervalIntegrable (1 - r) 1), h1, h2]
  ring

theorem softMechanism_swap : softMechanism.swap = softMechanism := by
  have h : ∀ x y : ℝ, 1 - y - x = 1 - x - y := fun x y => by ring
  simp only [CompromiseMechanism.swap, softMechanism, h, add_comm]

/-- With uniformly distributed types `softMechanism` is Bayesian incentive-compatible: a type `θ`
that reports `r` loses `(θ - r)² (3 - θ - 2 r) / 6`. -/
theorem softMechanism_isBIC : IsBIC uniformTypes softMechanism := by
  have key : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      utilityOne uniformTypes softMechanism θ r ≤ utilityOne uniformTypes softMechanism θ θ := by
    intro θ hθ r hr
    rw [softMechanism_utility hr, softMechanism_utility hθ]
    have h1 : 0 ≤ (θ - r) ^ 2 * (3 - θ - 2 * r) :=
      mul_nonneg (sq_nonneg _) (by linarith [hθ.2, hr.2])
    linear_combination h1 / 6
  refine ⟨key, fun θ hθ r hr => ?_⟩
  rw [← utilityOne_swap, ← utilityOne_swap, softMechanism_swap]
  exact key θ hθ r hr

/-- **The literal reading of the impossibility claim is false** (Börgers, p. 152). With uniformly
distributed types there is a Bayesian incentive-compatible mechanism that picks the compromise with
probability 1 if and only if `θ₁ + θ₂ ≥ 1`. (It is not the first best: if `θ₁ + θ₂ < 1`, it still
compromises with positive probability.) -/
theorem claim_8_4_impossibility_printed_false :
    ∃ (F : CompromiseTypes) (M : CompromiseMechanism), IsBIC F M ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, M.qb x y = 1 ↔ 1 ≤ x + y := by
  refine ⟨uniformTypes, softMechanism, softMechanism_isBIC, fun x _ y _ => ?_⟩
  exact min_eq_right_iff

end Borgers.VotingInterdependence
