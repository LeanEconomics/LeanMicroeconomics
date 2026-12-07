/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.SquareRootAllocation

/-!
# Hyperbolic discounting with square-root utility

Kreps I, Problem 7.2, pp. 163–164. The commitment weights are exactly 1, 0.5 and
0.4. At date one, the relative weights become 1 and 0.5. Global optimization of
both problems is obtained from the square-root allocation theorem.
-/

namespace Kreps.DynamicChoice

/-- Time-zero discount weights in the printed example. -/
noncomputable def initialDiscountWeights : Fin 3 → ℝ := ![1, 1 / 2, 2 / 5]

/-- The exact commitment consumption plan. -/
noncomputable def commitmentConsumption : Fin 3 → ℝ := ![10000 / 141, 2500 / 141, 1600 / 141]

/-- The square-root scale associated with commitment. -/
noncomputable def commitmentScale : ℝ := 100 / Real.sqrt 141

/-- The commitment scale is strictly positive. -/
theorem commitmentScale_pos : 0 < commitmentScale := by
  unfold commitmentScale
  positivity

/-- The closed-form plan is the square-root optimizer for the printed weights. -/
theorem commitmentConsumption_eq_allocation :
    commitmentConsumption = sqrtAllocation initialDiscountWeights commitmentScale := by
  funext i
  have hr : (Real.sqrt 141) ^ 2 = 141 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 141 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases i <;> norm_num [commitmentConsumption, sqrtAllocation, initialDiscountWeights,
    commitmentScale] <;> field_simp <;> nlinarith

/-- The exact commitment plan exhausts the 100-dollar budget. -/
theorem commitmentConsumption_budget : (∑ i, commitmentConsumption i) = 100 := by
  norm_num [commitmentConsumption, Fin.sum_univ_succ]

/-- **Problem 7.2(a)**. The commitment plan is the unique global optimizer. -/
theorem problem_7_2a (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) (hb : (∑ i, x i) ≤ 100) :
    sqrtAllocationUtility initialDiscountWeights x ≤
      sqrtAllocationUtility initialDiscountWeights commitmentConsumption ∧
      (x ≠ commitmentConsumption → sqrtAllocationUtility initialDiscountWeights x <
        sqrtAllocationUtility initialDiscountWeights commitmentConsumption) := by
  have hw : ∀ i, 0 ≤ initialDiscountWeights i := by
    intro i
    fin_cases i <;> norm_num [initialDiscountWeights]
  have hb' : (∑ i, x i) ≤ ∑ i, sqrtAllocation initialDiscountWeights commitmentScale i := by
    rw [← commitmentConsumption_eq_allocation, commitmentConsumption_budget]
    exact hb
  rw [commitmentConsumption_eq_allocation]
  exact ⟨sqrtAllocation_optimal _ hw commitmentScale_pos _ hx hb',
    fun h => sqrtAllocation_strict_optimal _ hw commitmentScale_pos _ hx hb' h⟩

/-- The date-one utility weights after the change in intertemporal tastes. -/
noncomputable def laterDiscountWeights : Fin 2 → ℝ := ![1, 1 / 2]

/-- Optimal date-one division of savings between dates one and two. -/
noncomputable def laterConsumption (s : ℝ) : Fin 2 → ℝ := ![4 * s / 5, s / 5]

/-- The future self spends all remaining wealth. -/
theorem laterConsumption_budget (s : ℝ) : (∑ i, laterConsumption s i) = s := by
  simp [laterConsumption, Fin.sum_univ_succ]
  ring

/-- The future self's exact solution at every strictly positive savings level. -/
theorem laterConsumption_optimal {s : ℝ} (hs : 0 < s) (x : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hb : (∑ i, x i) ≤ s) :
    sqrtAllocationUtility laterDiscountWeights x ≤
      sqrtAllocationUtility laterDiscountWeights (laterConsumption s) ∧
      (x ≠ laterConsumption s → sqrtAllocationUtility laterDiscountWeights x <
        sqrtAllocationUtility laterDiscountWeights (laterConsumption s)) := by
  let k := 2 * Real.sqrt (s / 5)
  have hk : 0 < k := by dsimp [k]; positivity
  have hw : ∀ i, 0 ≤ laterDiscountWeights i := by
    intro i
    fin_cases i <;> norm_num [laterDiscountWeights]
  have he : laterConsumption s = sqrtAllocation laterDiscountWeights k := by
    funext i
    have hr := Real.sq_sqrt (show 0 ≤ s / 5 by positivity)
    fin_cases i
    · change 4 * s / 5 = (2 * Real.sqrt (s / 5) * 1) ^ 2
      nlinarith
    · change s / 5 = (2 * Real.sqrt (s / 5) * (1 / 2)) ^ 2
      nlinarith
  have hb' : (∑ i, x i) ≤ ∑ i, sqrtAllocation laterDiscountWeights k i := by
    rw [← he, laterConsumption_budget]
    exact hb
  rw [he]
  exact ⟨sqrtAllocation_optimal _ hw hk _ hx hb',
    fun h => sqrtAllocation_strict_optimal _ hw hk _ hx hb' h⟩

/-- The exact realized plan when the decision maker naively anticipates her initial tastes. -/
noncomputable def naiveConsumption : Fin 3 → ℝ := ![10000 / 141, 3280 / 141, 820 / 141]

/-- **Problem 7.2(b)**. The initial choice follows commitment, and later savings are reallocated. -/
theorem problem_7_2b :
    naiveConsumption 0 = commitmentConsumption 0 ∧
      (fun i : Fin 2 => naiveConsumption i.succ) =
        laterConsumption (100 - commitmentConsumption 0) ∧
      (∑ i, naiveConsumption i) = 100 ∧ naiveConsumption ≠ commitmentConsumption := by
  refine ⟨by norm_num [naiveConsumption, commitmentConsumption], ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [naiveConsumption, commitmentConsumption, laterConsumption]
  · norm_num [naiveConsumption, Fin.sum_univ_succ]
  · intro h
    have he := congrFun h 1
    norm_num [naiveConsumption, commitmentConsumption] at he

/-- The effective time-zero weight on savings when later behavior is anticipated. -/
noncomputable def sophisticatedSavingsWeight : ℝ := 7 / (5 * Real.sqrt 5)

/-- Anticipating the later self yields a two-good square-root problem. -/
noncomputable def sophisticatedWeights : Fin 2 → ℝ := ![1, sophisticatedSavingsWeight]

/-- Time-zero consumption and savings under sophisticated behavior. -/
noncomputable def sophisticatedInitialPlan : Fin 2 → ℝ := ![6250 / 87, 2450 / 87]

/-- The resulting exact three-date consumption plan. -/
noncomputable def sophisticatedConsumption : Fin 3 → ℝ := ![6250 / 87, 1960 / 87, 490 / 87]

/-- The squared effective weight is exactly 49/125. -/
theorem sophisticatedSavingsWeight_sq : sophisticatedSavingsWeight ^ 2 = 49 / 125 := by
  have hr : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold sophisticatedSavingsWeight
  field_simp
  nlinarith

/-- The reduced plan is exactly the square-root allocation for the effective weights. -/
theorem sophisticatedInitialPlan_eq_allocation :
    sophisticatedInitialPlan = sqrtAllocation sophisticatedWeights (Real.sqrt (6250 / 87)) := by
  funext i
  have hr : (Real.sqrt (6250 / 87)) ^ 2 = 6250 / 87 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · change 6250 / 87 = (Real.sqrt (6250 / 87) * 1) ^ 2
    simpa using hr.symm
  · change 2450 / 87 = (Real.sqrt (6250 / 87) * sophisticatedSavingsWeight) ^ 2
    rw [mul_pow, hr, sophisticatedSavingsWeight_sq]
    norm_num

/-- The reduced plan uses exactly the initial 100 dollars. -/
theorem sophisticatedInitialPlan_budget : (∑ i, sophisticatedInitialPlan i) = 100 := by
  norm_num [sophisticatedInitialPlan, Fin.sum_univ_succ]

/-- Substituting the later self's optimal allocation gives the reduced time-zero objective. -/
theorem sophisticated_utility_reduction (c s : ℝ) :
    sqrtAllocationUtility initialDiscountWeights ![c, 4 * s / 5, s / 5] =
      sqrtAllocationUtility sophisticatedWeights ![c, s] := by
  have hn : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  norm_num [sqrtAllocationUtility, initialDiscountWeights, sophisticatedWeights,
    sophisticatedSavingsWeight, Fin.sum_univ_succ, Real.sqrt_div, Real.sqrt_mul (by norm_num :
      (0 : ℝ) ≤ 4)]
  field_simp
  ring

/-- The sophisticated date-zero plan is the unique optimizer of the anticipated objective. -/
theorem sophisticatedInitialPlan_optimal (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hb : (∑ i, x i) ≤ 100) :
    sqrtAllocationUtility sophisticatedWeights x ≤
      sqrtAllocationUtility sophisticatedWeights sophisticatedInitialPlan ∧
      (x ≠ sophisticatedInitialPlan → sqrtAllocationUtility sophisticatedWeights x <
        sqrtAllocationUtility sophisticatedWeights sophisticatedInitialPlan) := by
  have hw : ∀ i, 0 ≤ sophisticatedWeights i := by
    intro i
    fin_cases i
    · norm_num [sophisticatedWeights]
    · dsimp [sophisticatedWeights, sophisticatedSavingsWeight]
      positivity
  have hk : 0 < Real.sqrt (6250 / 87) := Real.sqrt_pos.mpr (by norm_num)
  have hb' : (∑ i, x i) ≤
      ∑ i, sqrtAllocation sophisticatedWeights (Real.sqrt (6250 / 87)) i := by
    rw [← sophisticatedInitialPlan_eq_allocation, sophisticatedInitialPlan_budget]
    exact hb
  rw [sophisticatedInitialPlan_eq_allocation]
  exact ⟨sqrtAllocation_optimal _ hw hk _ hx hb',
    fun h => sqrtAllocation_strict_optimal _ hw hk _ hx hb' h⟩

/-- The eventual consumption plan follows the optimal later allocation of anticipated savings. -/
theorem sophisticated_plan_consistency :
    sophisticatedConsumption 0 = sophisticatedInitialPlan 0 ∧
      (fun i : Fin 2 => sophisticatedConsumption i.succ) =
        laterConsumption (sophisticatedInitialPlan 1) ∧
      (∑ i, sophisticatedConsumption i) = 100 := by
  refine ⟨by norm_num [sophisticatedConsumption, sophisticatedInitialPlan], ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [sophisticatedConsumption, sophisticatedInitialPlan, laterConsumption]
  · norm_num [sophisticatedConsumption, Fin.sum_univ_succ]

/-- **Problem 7.2(c)**. Anticipating changing tastes gives the optimal sophisticated plan. -/
theorem problem_7_2c (c s : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) (hb : c + s ≤ 100) :
    sqrtAllocationUtility initialDiscountWeights ![c, 4 * s / 5, s / 5] ≤
      sqrtAllocationUtility initialDiscountWeights sophisticatedConsumption := by
  have hx : ∀ i, 0 ≤ (![c, s] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> assumption
  have hbudget : (∑ i, (![c, s] : Fin 2 → ℝ) i) ≤ 100 := by
    simpa [Fin.sum_univ_succ] using hb
  have h := (sophisticatedInitialPlan_optimal ![c, s] hx hbudget).1
  rw [sophisticated_utility_reduction c s]
  have he : sophisticatedConsumption =
      ![6250 / 87, 4 * (2450 / 87) / 5, (2450 / 87) / 5] := by
    funext i
    fin_cases i <;> norm_num [sophisticatedConsumption]
  rw [he, sophisticated_utility_reduction]
  exact h

end Kreps.DynamicChoice
