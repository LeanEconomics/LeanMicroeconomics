/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.SquareRootSavings
import DynamicChoice.BinaryExpectations

/-!
# Arbitrary contingent savings plans on the return tree

Kreps I, Chapter 7, pp. 150–151, and Appendix 6, pp. 521–523. A plan assigns wealth
and consumption after every finite return history, subject only to nonnegative saving
and the literal law of motion. Binary expectation represents the independent fair return
draws. The value bound covers every such contingent plan, not only stationary plans.
-/

namespace Kreps.DynamicChoice

open scoped BigOperators

/-- The two literal gross returns: 1.05 and 1.12. -/
noncomputable def savingsReturn (b : Bool) : ℝ := if b then 28 / 25 else 21 / 20

/-- A feasible pure contingent consumption plan and its history-dependent account balances. -/
structure ContingentSavingsPlan where
  wealth : List Bool → ℝ
  consumption : List Bool → ℝ
  wealth_nonneg : ∀ h, 0 ≤ wealth h
  consumption_nonneg : ∀ h, 0 ≤ consumption h
  consumption_le : ∀ h, consumption h ≤ wealth h
  next_wealth : ∀ b h, wealth (b :: h) = savingsReturn b * (wealth h - consumption h)

/-- Expected lifetime utility, summing the exact finite-date fair-return expectations. -/
noncomputable def contingentSavingsValue (P : ContingentSavingsPlan) (h : List Bool) : ℝ :=
  ∑' n, (9 / 10 : ℝ) ^ n * binaryExpectation n (fun k => Real.sqrt (P.consumption k)) h

/-- The candidate value bounds every one-period deviation under the literal laws of motion. -/
theorem contingentSavings_bellman_bound (P : ContingentSavingsPlan) (h : List Bool) :
    Real.sqrt (P.consumption h) + (9 / 10) *
      ((sqrtSavingsLimit * Real.sqrt (P.wealth (false :: h)) +
        sqrtSavingsLimit * Real.sqrt (P.wealth (true :: h))) / 2) ≤
      sqrtSavingsLimit * Real.sqrt (P.wealth h) := by
  rw [P.next_wealth, P.next_wealth]
  simp only [savingsReturn, Bool.false_eq_true, ite_false, ite_true]
  convert sqrtSavings_bellman_bound (P.consumption_nonneg h) (P.consumption_le h) using 1
  ring

/-- Every feasible contingent plan has summable expected discounted utility. -/
theorem contingentSavings_summable (P : ContingentSavingsPlan) (h : List Bool) :
    Summable (fun n => (9 / 10 : ℝ) ^ n *
      binaryExpectation n (fun k => Real.sqrt (P.consumption k)) h) :=
  binary_rewards_summable (by norm_num) _
    (fun k => sqrtSavingsLimit * Real.sqrt (P.wealth k))
    (fun _ => Real.sqrt_nonneg _)
    (fun _ => mul_nonneg sqrtSavingsLimit_characterization.1.le (Real.sqrt_nonneg _))
    (contingentSavings_bellman_bound P) h

/-- The exact limiting Bellman value bounds every feasible history-dependent plan. -/
theorem contingentSavings_value_bound (P : ContingentSavingsPlan) (h : List Bool) :
    contingentSavingsValue P h ≤ sqrtSavingsLimit * Real.sqrt (P.wealth h) :=
  binary_total_reward_le (by norm_num) _ (fun k => sqrtSavingsLimit * Real.sqrt (P.wealth k))
    (fun _ => Real.sqrt_nonneg _)
    (fun _ => mul_nonneg sqrtSavingsLimit_characterization.1.le (Real.sqrt_nonneg _))
    (contingentSavings_bellman_bound P) h

/-- Account balances generated recursively by the fixed-fraction savings policy. -/
noncomputable def fixedFractionWealth (initial : ℝ) : List Bool → ℝ
  | [] => initial
  | b :: h => savingsReturn b * ((1 - sqrtSavingsFraction) * fixedFractionWealth initial h)

/-- The fixed-fraction balances remain nonnegative after every possible return history. -/
theorem fixedFractionWealth_nonneg {initial : ℝ} (hi : 0 ≤ initial) (h : List Bool) :
    0 ≤ fixedFractionWealth initial h := by
  induction h with
  | nil => exact hi
  | cons b h ih =>
      have hr : 0 ≤ savingsReturn b := by cases b <;> norm_num [savingsReturn]
      exact mul_nonneg hr (mul_nonneg (sub_nonneg.mpr sqrtSavingsFraction_bounds.2.le) ih)

/-- The fixed-fraction policy is feasible from every nonnegative initial wealth. -/
noncomputable def fixedFractionPlan (initial : ℝ) (hi : 0 ≤ initial) : ContingentSavingsPlan where
  wealth := fixedFractionWealth initial
  consumption := fun h => sqrtSavingsFraction * fixedFractionWealth initial h
  wealth_nonneg := fixedFractionWealth_nonneg hi
  consumption_nonneg := fun h =>
    mul_nonneg sqrtSavingsFraction_bounds.1.le (fixedFractionWealth_nonneg hi h)
  consumption_le := fun h => by
    have hm := mul_le_mul_of_nonneg_right sqrtSavingsFraction_bounds.2.le
      (fixedFractionWealth_nonneg hi h)
    simpa only [one_mul] using hm
  next_wealth := fun b h => by simp only [fixedFractionWealth]; ring

/-- Expected growth of square-root wealth under the fixed-fraction policy. -/
noncomputable def sqrtSavingsGrowth : ℝ := (10 / 9) * sqrtReturnCoefficient ^ 2

/-- The average next square-root balance is a fixed multiple of its current value. -/
theorem fixedFractionWealth_mean (initial : ℝ) (h : List Bool) :
    (Real.sqrt (fixedFractionWealth initial (false :: h)) +
      Real.sqrt (fixedFractionWealth initial (true :: h))) / 2 =
        sqrtSavingsGrowth * Real.sqrt (fixedFractionWealth initial h) := by
  have hs : Real.sqrt (1 - sqrtSavingsFraction) = sqrtReturnCoefficient := by
    rw [sqrtSavingsFraction, sub_sub_cancel, Real.sqrt_sq sqrtReturnCoefficient_bounds.1.le]
  simp only [fixedFractionWealth, savingsReturn, Bool.false_eq_true, ite_false, ite_true]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 21 / 20),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 28 / 25),
    Real.sqrt_mul (sub_nonneg.mpr sqrtSavingsFraction_bounds.2.le), hs]
  unfold sqrtSavingsGrowth sqrtReturnCoefficient
  ring

/-- Finite expected square-root balances have the exact geometric form under the policy. -/
theorem fixedFractionWealth_expectation (initial : ℝ) (n : ℕ) (h : List Bool) :
    binaryExpectation n (fun k => Real.sqrt (fixedFractionWealth initial k)) h =
      sqrtSavingsGrowth ^ n * Real.sqrt (fixedFractionWealth initial h) := by
  induction n generalizing h with
  | zero => simp [binaryExpectation]
  | succ n ih =>
      simp only [binaryExpectation, ih]
      calc
        _ = sqrtSavingsGrowth ^ n *
            ((Real.sqrt (fixedFractionWealth initial (false :: h)) +
              Real.sqrt (fixedFractionWealth initial (true :: h))) / 2) := by ring
        _ = _ := by rw [fixedFractionWealth_mean, pow_succ]; ring

/-- The finite expected consumption rewards reduce to a summable geometric series. -/
theorem fixedFraction_reward_expectation (initial : ℝ) (hi : 0 ≤ initial)
    (n : ℕ) (h : List Bool) :
    (9 / 10 : ℝ) ^ n * binaryExpectation n
      (fun k => Real.sqrt ((fixedFractionPlan initial hi).consumption k)) h =
        (sqrtReturnCoefficient ^ 2) ^ n *
          (Real.sqrt sqrtSavingsFraction * Real.sqrt (fixedFractionWealth initial h)) := by
  have he : (fun k => Real.sqrt ((fixedFractionPlan initial hi).consumption k)) =
      fun k => Real.sqrt sqrtSavingsFraction * Real.sqrt (fixedFractionWealth initial k) := by
    funext k
    exact Real.sqrt_mul sqrtSavingsFraction_bounds.1.le _
  rw [he, binaryExpectation_mul, fixedFractionWealth_expectation]
  have hg : (9 / 10 : ℝ) * sqrtSavingsGrowth = sqrtReturnCoefficient ^ 2 := by
    unfold sqrtSavingsGrowth
    ring
  rw [← hg, mul_pow]
  ring

/-- The limiting value coefficient equals the reciprocal square root of the consumption share. -/
theorem sqrtSavingsLimit_reciprocal :
    Real.sqrt sqrtSavingsFraction / sqrtSavingsFraction = sqrtSavingsLimit := by
  have hc := sqrtSavingsLimit_characterization
  have hf := sqrtSavingsFraction_bounds.1
  have hs := Real.sq_sqrt hf.le
  have hn := Real.sqrt_nonneg sqrtSavingsFraction
  apply (div_eq_iff hf.ne').mpr
  nlinarith [sq_nonneg (Real.sqrt sqrtSavingsFraction - sqrtSavingsLimit * sqrtSavingsFraction)]

/-- The constructed fixed-fraction strategy attains the exact infinite-horizon value. -/
theorem fixedFractionPlan_value (initial : ℝ) (hi : 0 ≤ initial) (h : List Bool) :
    contingentSavingsValue (fixedFractionPlan initial hi) h =
      sqrtSavingsLimit * Real.sqrt (fixedFractionWealth initial h) := by
  have hk := sqrtReturnCoefficient_bounds
  have hq : sqrtReturnCoefficient ^ 2 < 1 := by nlinarith
  unfold contingentSavingsValue
  simp_rw [fixedFraction_reward_expectation]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (sq_nonneg sqrtReturnCoefficient) hq]
  change (1 - sqrtReturnCoefficient ^ 2)⁻¹ *
    (Real.sqrt sqrtSavingsFraction * Real.sqrt (fixedFractionWealth initial h)) = _
  rw [show (1 - sqrtReturnCoefficient ^ 2) = sqrtSavingsFraction from rfl]
  rw [show sqrtSavingsFraction⁻¹ *
      (Real.sqrt sqrtSavingsFraction * Real.sqrt (fixedFractionWealth initial h)) =
      (Real.sqrt sqrtSavingsFraction / sqrtSavingsFraction) *
        Real.sqrt (fixedFractionWealth initial h) by ring, sqrtSavingsLimit_reciprocal]

/-- **Example 2**: the literal fixed fraction is optimal against all feasible contingent plans. -/
theorem example_2_contingent_optimal (P : ContingentSavingsPlan) :
    contingentSavingsValue P [] ≤
      contingentSavingsValue (fixedFractionPlan (P.wealth []) (P.wealth_nonneg [])) [] := by
  rw [fixedFractionPlan_value]
  exact contingentSavings_value_bound P []

/-- The same optimal continuation comparison holds after every return history. -/
theorem example_2_conditional_optimal (P : ContingentSavingsPlan) (h : List Bool) :
    contingentSavingsValue P h ≤
      contingentSavingsValue (fixedFractionPlan (P.wealth h) (P.wealth_nonneg h)) [] := by
  rw [fixedFractionPlan_value]
  exact contingentSavings_value_bound P h

/-- Initial consumption from the book's wealth 1000 has the certified printed approximation. -/
theorem example_2_initial_consumption :
    (121378685 / 1000000 : ℝ) < (fixedFractionPlan 1000 (by norm_num)).consumption [] ∧
      (fixedFractionPlan 1000 (by norm_num)).consumption [] < 121378695 / 1000000 := by
  have hf := sqrtSavingsFraction_decimal_bounds
  change (121378685 / 1000000 : ℝ) < sqrtSavingsFraction * 1000 ∧
    sqrtSavingsFraction * 1000 < 121378695 / 1000000
  constructor <;> linarith

end Kreps.DynamicChoice
