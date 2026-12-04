/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.ButtonMachine

/-!
# The literal policy-iteration calculations

Kreps I, Appendix 6, pp. 515–516. Exact fractions certify the printed two-decimal
values and one-step deviations from always X. The improving policy first uses
X only after AX, then switches to always Y. Values are proved on the full infinite
horizon, not merely postulated as solutions to the finite linear system.
-/

namespace Kreps.DynamicChoice.ButtonMachine

open BinaryControl MeasureTheory
open scoped ENNReal

/-- The exact value of always X in the original signal-dependent machine at discount .98. -/
noncomputable def initialXValue (s : Bool) : ℝ := if s then 105500 / 461 else 100000 / 461

/-- Value of using X after AX and Y after each of AY, BX and BY. -/
noncomputable def mixedValue (s : Bool) : ℝ := if s then 18650 / 53 else 350

/-- The intermediate policy uses X precisely in the high-probability state. -/
def mixedPolicy : Policy := fun h => !(high true h)

/-- The exact constant-X values solve both predictive-state equations. -/
theorem initialX_equation (s : Bool) :
    oneStep (49 / 50) true s false initialXValue = initialXValue s := by
  cases s <;> norm_num [oneStep, probability, payment, nextHigh, initialXValue]

/-- The initial policy's exact values are attained over the infinite horizon. -/
theorem initialX_total (h : List (Bool × Bool)) :
    total (49 / 50) true (fun _ => false) h = initialXValue (high true h) := by
  apply total_eq_certificate (by norm_num) (by norm_num) true initialXValue
    (fun s => ?_) (M := 230) (fun s => ?_) false initialX_equation h
  all_goals cases s <;> norm_num [initialXValue]

/-- The source's 228.85 and 216.92 are correct roundings of the exact initial-policy values. -/
theorem initialX_printed_rounding :
    (228845 / 1000 : ℝ) ≤ initialXValue true ∧ initialXValue true < 228855 / 1000 ∧
    (216915 / 1000 : ℝ) ≤ initialXValue false ∧ initialXValue false < 216925 / 1000 := by
  norm_num [initialXValue]

/-- Deviating to Y is worse after AX, but strictly better after each of AY, BX and BY. -/
theorem initialX_deviations :
    oneStep (49 / 50) true true true initialXValue = (207525 / 922 : ℝ) ∧
    oneStep (49 / 50) true false true initialXValue = (101227 / 461 : ℝ) ∧
    oneStep (49 / 50) true true true initialXValue < initialXValue true ∧
    initialXValue false < oneStep (49 / 50) true false true initialXValue := by
  norm_num [oneStep, probability, payment, nextHigh, initialXValue]

/-- The intermediate policy solves its exact Bellman equations. -/
theorem mixed_equation (s : Bool) :
    oneStep (49 / 50) true s (!s) mixedValue = mixedValue s := by
  cases s <;> norm_num [oneStep, probability, payment, nextHigh, mixedValue]

/-- Its exact infinite value is attained after every observed history. -/
theorem mixed_total (h : List (Bool × Bool)) :
    total (49 / 50) true mixedPolicy h = mixedValue (high true h) := by
  have hn k : 0 ≤ mixedValue (high true k) := by
    cases high true k <;> norm_num [mixedValue]
  have hm k : mixedValue (high true k) ≤ 360 := by
    cases high true k <;> norm_num [mixedValue]
  apply BinaryControl.total_eq _ _ (fun k => (probability (high true k)).property)
    (by norm_num) (by norm_num) _ _ (reward_nonneg true mixedPolicy) hn hm _ h
  intro k
  rw [history_bellman]
  exact mixed_equation _

/-- The second policy improvement changes AX to Y and leaves the other states unchanged. -/
theorem mixed_deviations :
    mixedValue true < oneStep (49 / 50) true true true mixedValue ∧
    oneStep (49 / 50) true false false mixedValue < mixedValue false := by
  norm_num [oneStep, probability, payment, nextHigh, mixedValue]

/-- Both policy-improvement steps increase infinite values in their prescribed states. -/
theorem policy_iteration_values (s : Bool) :
    initialXValue s < mixedValue s ∧ mixedValue s ≤ valueY (49 / 50) s := by
  cases s <;> norm_num [initialXValue, mixedValue, valueY]

variable [MeasurableSpace (List (Bool × Bool))]
  [MeasurableSingletonClass (List (Bool × Bool))]

/-- Policy iteration's value comparison holds for actual expected infinite random payments. -/
theorem policy_iteration_expected (h : List (Bool × Bool)) :
    expectedPayoff (49 / 50) true (fun _ => false) h <
      expectedPayoff (49 / 50) true mixedPolicy h ∧
    expectedPayoff (49 / 50) true mixedPolicy h ≤
      expectedPayoff (49 / 50) true (fun _ => true) h := by
  simp only [expectedPayoff_eq (by norm_num : (0 : ℝ) ≤ 49 / 50)
    (by norm_num : (49 / 50 : ℝ) < 1), initialX_total, mixed_total,
    alwaysY_total (by norm_num : (0 : ℝ) ≤ 49 / 50) (by norm_num : (49 / 50 : ℝ) < 1)]
  have he := policy_iteration_values (high true h)
  constructor
  · apply (ENNReal.ofReal_lt_ofReal_iff (by cases high true h <;> norm_num [mixedValue])).mpr
    exact he.1
  · exact ENNReal.ofReal_le_ofReal he.2

end Kreps.DynamicChoice.ButtonMachine
